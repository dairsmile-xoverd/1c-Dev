const http = require('node:http');
const fs = require('node:fs');
const path = require('node:path');

const root = path.join(__dirname, 'public');
function loadEnv() {
  const file = path.join(__dirname, '.env');
  if (!fs.existsSync(file)) return;
  for (const line of fs.readFileSync(file, 'utf8').split(/\r?\n/)) {
    const match = line.match(/^\s*([A-Z_]+)\s*=\s*(.*?)\s*$/);
    if (match && !process.env[match[1]]) process.env[match[1]] = match[2].replace(/^['"]|['"]$/g, '');
  }
}
loadEnv();

const types = { '.html': 'text/html; charset=utf-8', '.css': 'text/css; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.svg': 'image/svg+xml', '.txt': 'text/plain; charset=utf-8' };
const leadCooldownMs = 30 * 60 * 1000;
const lastLeadByIp = new Map();

function send(res, status, body, type = 'application/json; charset=utf-8', headers = {}) {
  res.writeHead(status, { 'Content-Type': type, 'X-Content-Type-Options': 'nosniff', ...headers });
  res.end(Buffer.isBuffer(body) || typeof body === 'string' ? body : JSON.stringify(body));
}

function clientIp(req) {
  // Use the socket address; do not trust a client supplied X-Forwarded-For header.
  return (req.socket.remoteAddress || 'unknown').replace(/^::ffff:/, '');
}

const maxRequestBytes = 42 * 1024 * 1024;
const maxPhotoBytes = 8 * 1024 * 1024;
const maxPhotos = 5;

function requestError(statusCode, message) {
  const error = new Error(message);
  error.statusCode = statusCode;
  return error;
}

function readRequestBody(req) {
  return new Promise((resolve, reject) => {
    const chunks = [];
    let size = 0;
    let tooLarge = false;
    req.on('data', chunk => {
      size += chunk.length;
      if (size > maxRequestBytes) {
        tooLarge = true;
        chunks.length = 0;
      } else if (!tooLarge) {
        chunks.push(chunk);
      }
    });
    req.on('end', () => tooLarge
      ? reject(requestError(413, 'Общий размер фотографий не должен превышать 40 МБ.'))
      : resolve(Buffer.concat(chunks)));
    req.on('error', reject);
  });
}

function parseMultipart(body, contentType) {
  const boundaryMatch = contentType.match(/boundary=(?:"([^"]+)"|([^;]+))/i);
  const boundary = boundaryMatch && (boundaryMatch[1] || boundaryMatch[2]).trim();
  if (!boundary) throw requestError(400, 'Не удалось прочитать прикреплённые файлы.');

  const marker = Buffer.from(`--${boundary}`);
  const separator = Buffer.from(`\r\n--${boundary}`);
  const fields = {};
  const photos = [];
  let cursor = body.indexOf(marker);
  if (cursor < 0) throw requestError(400, 'Не удалось прочитать данные формы.');

  while (cursor >= 0) {
    cursor += marker.length;
    if (body.subarray(cursor, cursor + 2).toString() === '--') break;
    if (body.subarray(cursor, cursor + 2).toString() === '\r\n') cursor += 2;
    const headerEnd = body.indexOf(Buffer.from('\r\n\r\n'), cursor);
    if (headerEnd < 0) throw requestError(400, 'Некорректный формат прикреплённого файла.');

    const headers = body.subarray(cursor, headerEnd).toString('latin1');
    const disposition = headers.match(/content-disposition:\s*form-data;([^\r\n]+)/i);
    const nameMatch = disposition && disposition[1].match(/(?:^|;)\s*name="([^"]*)"/i);
    const filenameMatch = disposition && disposition[1].match(/(?:^|;)\s*filename="([^"]*)"/i);
    const dataStart = headerEnd + 4;
    const next = body.indexOf(separator, dataStart);
    if (next < 0) throw requestError(400, 'Некорректный формат прикреплённого файла.');
    const part = body.subarray(dataStart, next);
    const fieldName = nameMatch && nameMatch[1];

    if (fieldName && filenameMatch && filenameMatch[1]) {
      if (fieldName !== 'photos') throw requestError(400, 'Можно прикреплять только изображения.');
      const typeMatch = headers.match(/content-type:\s*([^\r\n]+)/i);
      photos.push({ data: part, declaredType: typeMatch ? typeMatch[1].trim().toLowerCase() : '' });
      if (photos.length > maxPhotos) throw requestError(400, 'Можно прикрепить не более 5 изображений.');
    } else if (fieldName) {
      fields[fieldName] = part.toString('utf8');
    }
    cursor = next + 2;
  }
  return { fields, photos };
}

function detectImageType(data) {
  if (data.length >= 3 && data[0] === 0xff && data[1] === 0xd8 && data[2] === 0xff) return 'image/jpeg';
  if (data.length >= 8 && data.subarray(0, 8).equals(Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]))) return 'image/png';
  if (data.length >= 12 && data.toString('ascii', 0, 4) === 'RIFF' && data.toString('ascii', 8, 12) === 'WEBP') return 'image/webp';
  return '';
}

const crc32Table = Array.from({ length: 256 }, (_, value) => {
  let crc = value;
  for (let bit = 0; bit < 8; bit++) crc = crc & 1 ? 0xedb88320 ^ (crc >>> 1) : crc >>> 1;
  return crc >>> 0;
});

function crc32(data) {
  let crc = 0xffffffff;
  for (const byte of data) crc = crc32Table[(crc ^ byte) & 0xff] ^ (crc >>> 8);
  return (crc ^ 0xffffffff) >>> 0;
}

function zipArchive(entries) {
  const now = new Date();
  const dosTime = (now.getHours() << 11) | (now.getMinutes() << 5) | Math.floor(now.getSeconds() / 2);
  const dosDate = ((Math.max(1980, now.getFullYear()) - 1980) << 9) | ((now.getMonth() + 1) << 5) | now.getDate();
  const localParts = [];
  const centralParts = [];
  let localOffset = 0;

  for (const entry of entries) {
    const name = Buffer.from(entry.name, 'utf8');
    const data = Buffer.isBuffer(entry.data) ? entry.data : Buffer.from(entry.data, 'utf8');
    const checksum = crc32(data);
    const localHeader = Buffer.alloc(30);
    localHeader.writeUInt32LE(0x04034b50, 0);
    localHeader.writeUInt16LE(20, 4);
    localHeader.writeUInt16LE(0x0800, 6);
    localHeader.writeUInt16LE(0, 8);
    localHeader.writeUInt16LE(dosTime, 10);
    localHeader.writeUInt16LE(dosDate, 12);
    localHeader.writeUInt32LE(checksum, 14);
    localHeader.writeUInt32LE(data.length, 18);
    localHeader.writeUInt32LE(data.length, 22);
    localHeader.writeUInt16LE(name.length, 26);
    localHeader.writeUInt16LE(0, 28);
    localParts.push(localHeader, name, data);

    const centralHeader = Buffer.alloc(46);
    centralHeader.writeUInt32LE(0x02014b50, 0);
    centralHeader.writeUInt16LE(20, 4);
    centralHeader.writeUInt16LE(20, 6);
    centralHeader.writeUInt16LE(0x0800, 8);
    centralHeader.writeUInt16LE(0, 10);
    centralHeader.writeUInt16LE(dosTime, 12);
    centralHeader.writeUInt16LE(dosDate, 14);
    centralHeader.writeUInt32LE(checksum, 16);
    centralHeader.writeUInt32LE(data.length, 20);
    centralHeader.writeUInt32LE(data.length, 24);
    centralHeader.writeUInt16LE(name.length, 28);
    centralHeader.writeUInt16LE(0, 30);
    centralHeader.writeUInt16LE(0, 32);
    centralHeader.writeUInt16LE(0, 34);
    centralHeader.writeUInt16LE(0, 36);
    centralHeader.writeUInt32LE(0, 38);
    centralHeader.writeUInt32LE(localOffset, 42);
    centralParts.push(centralHeader, name);
    localOffset += localHeader.length + name.length + data.length;
  }

  const centralDirectory = Buffer.concat(centralParts);
  const endRecord = Buffer.alloc(22);
  endRecord.writeUInt32LE(0x06054b50, 0);
  endRecord.writeUInt16LE(0, 4);
  endRecord.writeUInt16LE(0, 6);
  endRecord.writeUInt16LE(entries.length, 8);
  endRecord.writeUInt16LE(entries.length, 10);
  endRecord.writeUInt32LE(centralDirectory.length, 12);
  endRecord.writeUInt32LE(localOffset, 16);
  endRecord.writeUInt16LE(0, 20);
  return Buffer.concat([...localParts, centralDirectory, endRecord]);
}

async function telegramRequest(method, payload) {
  const telegram = await fetch(`https://api.telegram.org/bot${process.env.TELEGRAM_BOT_TOKEN}/${method}`, payload);
  const result = await telegram.json();
  if (!telegram.ok || !result.ok) {
    const error = new Error(result.description || `HTTP ${telegram.status}`);
    error.telegramCode = result.error_code || telegram.status;
    throw error;
  }
}

async function handleLead(req, res) {
  try {
    const contentType = req.headers['content-type'] || '';
    const body = await readRequestBody(req);
    let data;
    let photos = [];
    if (/^multipart\/form-data/i.test(contentType)) {
      ({ fields: data, photos } = parseMultipart(body, contentType));
    } else if (/^application\/json/i.test(contentType)) {
      data = JSON.parse(body.toString('utf8'));
    } else {
      throw requestError(415, 'Неподдерживаемый формат заявки.');
    }

    // The hidden field is intended to be empty. Bots that fill every field are discarded quietly.
    if (String(data.company || '').trim()) return send(res, 200, { ok: true });

    const name = String(data.name || '').trim().slice(0, 100);
    const phoneRaw = String(data.phone || '').trim().slice(0, 50);
    const phoneDigits = phoneRaw.replace(/\D/g, '');
    const task = String(data.task || '').trim().slice(0, 4000);
    const contactMethod = String(data.contact_method || '').trim();
    const contactMethodLabels = { phone: 'звонок', whatsapp: 'WhatsApp', telegram: 'Telegram', max: 'MAX' };
    const messengerContact = contactMethod === 'telegram'
      ? String(data.messenger_contact || '').trim().slice(0, 200)
      : '';
    const hasDirectMessengerContact = Boolean(messengerContact);
    if (!name || !task || !contactMethod || (!phoneRaw && !hasDirectMessengerContact)) {
      return send(res, 400, { error: 'Укажите имя и описание задачи, выберите способ связи и оставьте телефон или контакт в Telegram.' });
    }
    if (!Object.hasOwn(contactMethodLabels, contactMethod)) {
      return send(res, 400, { error: 'Выберите способ обратной связи из списка.' });
    }
    if (phoneRaw && (phoneDigits.length !== 11 || !['7', '8'].includes(phoneDigits[0]))) {
      return send(res, 400, { error: 'Введите российский номер: 11 цифр, начиная с 7 или 8.' });
    }

    for (const photo of photos) {
      if (!photo.data.length) throw requestError(400, 'Выберите изображение для прикрепления.');
      if (photo.data.length > maxPhotoBytes) throw requestError(400, 'Размер одного изображения не должен превышать 8 МБ.');
      photo.type = detectImageType(photo.data);
      if (!photo.type) throw requestError(400, 'Поддерживаются только изображения JPG, PNG и WebP.');
    }

    const ip = clientIp(req);
    const now = Date.now();
    const lastSent = lastLeadByIp.get(ip);
    if (lastSent && now - lastSent < leadCooldownMs) {
      const retryAfter = Math.ceil((leadCooldownMs - (now - lastSent)) / 1000);
      return send(res, 429, { error: 'С этого устройства заявка уже отправлена. Попробуйте через 30 минут.' }, 'application/json; charset=utf-8', { 'Retry-After': String(retryAfter) });
    }
    if (!process.env.TELEGRAM_BOT_TOKEN || !process.env.TELEGRAM_CHAT_ID) {
      return send(res, 503, { error: 'Приём заявок временно не настроен. Попробуйте позже или свяжитесь напрямую.' });
    }

    const message = `Новая заявка с сайта\n\nИмя: ${name}\nТелефон: ${phoneRaw || 'не указан'}\nСпособ связи: ${contactMethodLabels[contactMethod]}${messengerContact ? `\nКонтакт в мессенджере: ${messengerContact}` : ''}\n\nЗадача:\n${task}`;
    if (photos.length) {
      const entries = [{ name: 'Заявка.txt', data: message }];
      for (const [index, photo] of photos.entries()) {
        const extension = photo.type === 'image/jpeg' ? 'jpg' : photo.type === 'image/png' ? 'png' : 'webp';
        entries.push({ name: `Фотографии/${String(index + 1).padStart(2, '0')}.${extension}`, data: photo.data });
      }
      const archive = zipArchive(entries);
      const form = new FormData();
      form.append('chat_id', process.env.TELEGRAM_CHAT_ID);
      form.append('caption', `Заявка от ${name} · ${phoneRaw}. Заявка и фотографии в архиве.`);
      form.append('document', new Blob([archive], { type: 'application/zip' }), 'lead-with-photos.zip');
      await telegramRequest('sendDocument', { method: 'POST', body: form });
    } else {
      await telegramRequest('sendMessage', {
        method: 'POST', headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ chat_id: process.env.TELEGRAM_CHAT_ID, text: message })
      });
    }

    lastLeadByIp.set(ip, now);
    if (lastLeadByIp.size > 10000) {
      for (const [key, time] of lastLeadByIp) if (now - time > leadCooldownMs) lastLeadByIp.delete(key);
    }
    return send(res, 200, { ok: true });
  } catch (error) {
    if (error.statusCode) return send(res, error.statusCode, { error: error.message });
    const detail = error.telegramCode ? `Telegram API ${error.telegramCode}: ${error.message}` : error.message;
    console.error(`[${new Date().toISOString()}] Lead delivery failed: ${detail}`);
    return send(res, 500, { error: 'Не удалось отправить заявку. Попробуйте позже или свяжитесь напрямую.' });
  }
}

const server = http.createServer((req, res) => {
  const pathname = new URL(req.url, 'http://localhost').pathname;
  if (req.method === 'POST' && pathname === '/api/lead') return handleLead(req, res);

  const siteUrl = (process.env.SITE_URL || '').replace(/\/$/, '');
  if (req.method === 'GET' && pathname === '/robots.txt') {
    const body = siteUrl
      ? `User-agent: *\nAllow: /\nDisallow: /api/\nSitemap: ${siteUrl}/sitemap.xml\n`
      : 'User-agent: *\nDisallow: /\n';
    return send(res, 200, body, types['.txt']);
  }
  if (req.method === 'GET' && pathname === '/sitemap.xml') {
    if (!siteUrl) return send(res, 503, 'Set SITE_URL in .env to publish the sitemap.', 'text/plain; charset=utf-8');
    const body = `<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9"><url><loc>${siteUrl}/</loc><changefreq>monthly</changefreq><priority>1.0</priority></url></urlset>`;
    return send(res, 200, body, 'application/xml; charset=utf-8');
  }

  const requested = pathname === '/' ? 'index.html' : decodeURIComponent(pathname).replace(/^\/+/, '');
  const file = path.resolve(root, requested);
  if (!file.startsWith(root + path.sep)) return send(res, 403, 'Forbidden', 'text/plain; charset=utf-8');
  fs.readFile(file, (err, content) => err
    ? send(res, 404, 'Not found', 'text/plain; charset=utf-8')
    : send(res, 200, content, types[path.extname(file)] || 'application/octet-stream'));
});

server.listen(Number(process.env.PORT) || 3000, () => console.log(`Landing page: http://localhost:${Number(process.env.PORT) || 3000}`));

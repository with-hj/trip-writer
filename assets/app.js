/* ============================================================
   트립 라이터 · app.js
   - 사진 EXIF(GPS) 파싱: 순수 JS, 외부 라이브러리 없음
   - 역지오코딩: OpenStreetMap Nominatim (무료)
   - 글 생성: 데모 모드(무키) / Gemini·OpenAI API 모드
   ============================================================ */

(() => {
  "use strict";

  /* ---------- utils ---------- */

  const $ = (sel, root = document) => root.querySelector(sel);
  const $$ = (sel, root = document) => Array.from(root.querySelectorAll(sel));
  const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

  const toastEl = $("#toast");
  let toastTimer = 0;
  function toast(message) {
    toastEl.textContent = message;
    toastEl.classList.add("is-on");
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => toastEl.classList.remove("is-on"), 2600);
  }

  function formatNow() {
    const d = new Date();
    const p = (n) => String(n).padStart(2, "0");
    return `${p(d.getMonth() + 1)}.${p(d.getDate())} ${p(d.getHours())}:${p(d.getMinutes())}`;
  }

  function countChars(text) {
    return text.replace(/\s/g, "").length;
  }

  function safeText(value) {
    return String(value == null ? "" : value).trim();
  }

  /* ---------- settings (localStorage) ---------- */

  const LS_PROVIDER = "tw_provider";
  const LS_KEY = (p) => `tw_key_${p}`;
  const LS_GEO_CACHE = "tw_geo_cache_v1";

  const settings = {
    provider: localStorage.getItem(LS_PROVIDER) === "openai" ? "openai" : "gemini",
    key(provider = settings.provider) {
      return localStorage.getItem(LS_KEY(provider)) || "";
    },
    hasKey() {
      return Boolean(settings.key());
    },
    save(provider, keyValue) {
      settings.provider = provider;
      localStorage.setItem(LS_PROVIDER, provider);
      if (keyValue) localStorage.setItem(LS_KEY(provider), keyValue);
    },
    clear(provider = settings.provider) {
      localStorage.removeItem(LS_KEY(provider));
    },
  };

  const state = {
    photos: [],          // {id, name, file, url, lat, lon}
    locations: [],       // {key, lat, lon, count, label, area, status}
    mode: "demo",
    style: "checkin",
    placeAddress: "",
    placeHours: "",      // 장소 검색·AI·구글맵 링크로 채운 영업시간
    placeNote: "",       // 같은 경로로 채운 한 줄 특징
    blocks: null,
    tags: null,
    prompt: "",
    postText: "",
    searched: false,     // 이번 생성에서 구글 검색 그라운딩을 썼는지
    placeAutoFilled: false,
  };

  /* ============================================================
     1. EXIF / GPS — pure JS parser (JPEG APP1)
     ============================================================ */

  function parseExifGps(buffer) {
    try {
      const view = new DataView(buffer);
      if (view.byteLength < 16) return null;
      if (view.getUint16(0) !== 0xffd8) return null; // SOI

      // find APP1 with "Exif\0\0"
      let offset = 2;
      let tiffStart = -1;
      while (offset + 4 <= view.byteLength) {
        const marker = view.getUint16(offset);
        if ((marker & 0xff00) !== 0xff00) break;
        if (marker === 0xffda || marker === 0xffd9) break;
        const size = view.getUint16(offset + 2);
        if (size < 2) break;
        if (
          marker === 0xffe1 &&
          offset + 10 <= view.byteLength &&
          view.getUint32(offset + 4) === 0x45786966 && // "Exif"
          view.getUint16(offset + 8) === 0x0000
        ) {
          tiffStart = offset + 10;
          break;
        }
        offset += 2 + size;
      }
      if (tiffStart < 0 || tiffStart + 8 > view.byteLength) return null;

      const little = view.getUint16(tiffStart) === 0x4949;
      const u16 = (p) => view.getUint16(p, little);
      const u32 = (p) => view.getUint32(p, little);

      if (u16(tiffStart + 2) !== 0x002a) return null;
      const ifd0Offset = tiffStart + u32(tiffStart + 4);
      if (ifd0Offset + 2 > view.byteLength) return null;

      const readTags = (ifd) => {
        if (ifd + 2 > view.byteLength) return null;
        const count = u16(ifd);
        if (count < 1 || count > 400) return null;
        const map = {};
        for (let i = 0; i < count; i++) {
          const entry = ifd + 2 + i * 12;
          if (entry + 12 > view.byteLength) break;
          const tag = u16(entry);
          map[tag] = {
            type: u16(entry + 2),
            count: u32(entry + 4),
            valueOffset: entry + 8,
          };
        }
        return map;
      };

      const ifd0 = readTags(ifd0Offset);
      if (!ifd0) return null;
      const gpsPointer = ifd0[0x8825];
      if (!gpsPointer) return null;

      const gpsIfd = readTags(tiffStart + u32(gpsPointer.valueOffset));
      if (!gpsIfd) return null;

      const ascii = (entry) => {
        if (!entry) return "";
        const start =
          entry.count > 4 ? tiffStart + u32(entry.valueOffset) : entry.valueOffset;
        if (start < 0 || start + entry.count > view.byteLength) return "";
        let out = "";
        for (let i = 0; i < entry.count; i++) {
          const code = view.getUint8(start + i);
          if (code === 0) break;
          out += String.fromCharCode(code);
        }
        return out.trim();
      };

      const rational = (entry, index) => {
        if (!entry) return 0;
        const base = tiffStart + u32(entry.valueOffset) + index * 8;
        if (base + 8 > view.byteLength) return 0;
        const num = u32(base);
        const den = u32(base + 4);
        return den ? num / den : 0;
      };

      const dmsToDeg = (entry) => {
        if (!entry) return null;
        const d = rational(entry, 0);
        const m = rational(entry, 1);
        const s = rational(entry, 2);
        const value = d + m / 60 + s / 3600;
        return Number.isFinite(value) ? value : null;
      };

      const latRef = ascii(gpsIfd[0x0001]) || "N";
      const lat = dmsToDeg(gpsIfd[0x0002]);
      const lonRef = ascii(gpsIfd[0x0003]) || "E";
      const lon = dmsToDeg(gpsIfd[0x0004]);
      if (lat == null || lon == null) return null;

      const signedLat = /^S/i.test(latRef) ? -lat : lat;
      const signedLon = /^W/i.test(lonRef) ? -lon : lon;
      if (Math.abs(signedLat) > 90 || Math.abs(signedLon) > 180) return null;
      if (signedLat === 0 && signedLon === 0) return null;

      return { lat: signedLat, lon: signedLon };
    } catch (error) {
      return null;
    }
  }

  async function readPhotoGps(file) {
    try {
      const head = await file.slice(0, 1024 * 1024).arrayBuffer();
      return parseExifGps(head);
    } catch (error) {
      return null;
    }
  }

  /* ---------- AI용 사진 축소 (긴 변 768px · JPEG 0.72) ---------- */

  const MAX_AI_PHOTOS = 20;
  const AI_PHOTO_MAX_SIDE = 768;
  const AI_PHOTO_QUALITY = 0.72;

  function loadImageElement(url) {
    return new Promise((resolve, reject) => {
      const img = new Image();
      img.onload = () => resolve(img);
      img.onerror = () => reject(new Error("사진을 읽지 못했어요"));
      img.src = url;
    });
  }

  async function resizePhotoForAi(photo) {
    if (!photo || !photo.file) return null;
    const url = URL.createObjectURL(photo.file);
    try {
      const img = await loadImageElement(url);
      const width = img.naturalWidth || img.width;
      const height = img.naturalHeight || img.height;
      if (!width || !height) return null;
      const scale = Math.min(1, AI_PHOTO_MAX_SIDE / Math.max(width, height));
      const w = Math.max(1, Math.round(width * scale));
      const h = Math.max(1, Math.round(height * scale));
      const canvas = document.createElement("canvas");
      canvas.width = w;
      canvas.height = h;
      const ctx = canvas.getContext("2d");
      if (!ctx) return null;
      // 투명 PNG도 검게 나오지 않게 흰 바탕을 깔아요.
      ctx.fillStyle = "#ffffff";
      ctx.fillRect(0, 0, w, h);
      ctx.drawImage(img, 0, 0, w, h);
      const dataUrl = canvas.toDataURL("image/jpeg", AI_PHOTO_QUALITY);
      return dataUrl.split(",")[1] || null;
    } catch (error) {
      return null;
    } finally {
      URL.revokeObjectURL(url);
    }
  }

  async function photosForAi(limit = MAX_AI_PHOTOS) {
    const photos = state.photos.slice(0, limit);
    const out = [];
    for (let i = 0; i < photos.length; i++) {
      const data = await resizePhotoForAi(photos[i]);
      if (data) out.push({ index: i + 1, data, name: photos[i].name || "" });
    }
    return out;
  }

  /* ============================================================
     2. Photo intake
     ============================================================ */

  const photoInput = $("#photoInput");
  const dropzone = $("#dropzone");
  const thumbsEl = $("#thumbs");

  async function addFiles(fileList) {
    const files = Array.from(fileList).filter((file) =>
      (file.type || "").startsWith("image/")
    );
    if (!files.length) {
      toast("이미지 파일만 올릴 수 있어요");
      return;
    }

    const before = state.photos.length;
    for (const file of files) {
      const gps = await readPhotoGps(file);
      state.photos.push({
        id: `${Date.now()}-${Math.random().toString(16).slice(2)}`,
        name: file.name,
        file,
        url: URL.createObjectURL(file),
        lat: gps ? gps.lat : null,
        lon: gps ? gps.lon : null,
      });
    }

    renderThumbs();
    rebuildLocations();
    const withGps = state.photos.filter((p) => p.lat != null).length;
    if (state.photos.length > before) {
      toast(
        withGps
          ? `사진 ${files.length}장을 올렸어요 · 위치 정보 ${withGps}장 확인`
          : `사진 ${files.length}장을 올렸어요 · 위치 정보는 없어요`
      );
    }
  }

  function renderThumbs() {
    thumbsEl.innerHTML = "";
    thumbsEl.hidden = state.photos.length === 0;

    state.photos.forEach((photo) => {
      const cell = document.createElement("div");
      cell.className = "thumb";

      const img = document.createElement("img");
      img.src = photo.url;
      img.alt = photo.name || "여행 사진";
      img.loading = "lazy";
      img.addEventListener("error", () => {
        img.style.display = "none";
        const broken = document.createElement("span");
        broken.style.cssText =
          "position:absolute;inset:0;display:grid;place-items:center;padding:8px;font-size:10px;color:#8b8880;text-align:center;word-break:break-all";
        broken.textContent = "미리보기 불가";
        cell.appendChild(broken);
      });
      cell.appendChild(img);

      if (photo.lat != null) {
        const pin = document.createElement("span");
        pin.className = "thumb-pin";
        pin.textContent = "📍 위치";
        pin.title = `${photo.lat.toFixed(4)}, ${photo.lon.toFixed(4)}`;
        cell.appendChild(pin);
      }

      const remove = document.createElement("button");
      remove.type = "button";
      remove.className = "thumb-x";
      remove.setAttribute("aria-label", "사진 삭제");
      remove.textContent = "✕";
      remove.addEventListener("click", () => {
        URL.revokeObjectURL(photo.url);
        state.photos = state.photos.filter((p) => p.id !== photo.id);
        renderThumbs();
        rebuildLocations();
      });
      cell.appendChild(remove);

      thumbsEl.appendChild(cell);
    });
  }

  photoInput.addEventListener("change", (event) => {
    addFiles(event.target.files);
    photoInput.value = "";
  });

  ["dragenter", "dragover"].forEach((type) => {
    dropzone.addEventListener(type, (event) => {
      event.preventDefault();
      dropzone.classList.add("is-drag");
    });
  });
  ["dragleave", "drop"].forEach((type) => {
    dropzone.addEventListener(type, (event) => {
      event.preventDefault();
      dropzone.classList.remove("is-drag");
    });
  });
  dropzone.addEventListener("drop", (event) => {
    if (event.dataTransfer && event.dataTransfer.files) {
      addFiles(event.dataTransfer.files);
    }
  });
  dropzone.addEventListener("keydown", (event) => {
    if (event.key === "Enter" || event.key === " ") {
      event.preventDefault();
      photoInput.click();
    }
  });

  /* ============================================================
     3. Locations + Nominatim reverse geocoding
     ============================================================ */

  const locBlock = $("#locBlock");
  const locListEl = $("#locList");
  const locCountEl = $("#locCount");
  const locHint = $("#locHint");
  const placeInput = $("#place");

  let geoCache = {};
  try {
    geoCache = JSON.parse(localStorage.getItem(LS_GEO_CACHE) || "{}") || {};
  } catch (error) {
    geoCache = {};
  }

  function saveGeoCache() {
    try {
      localStorage.setItem(LS_GEO_CACHE, JSON.stringify(geoCache));
    } catch (error) {
      /* storage full — ignore */
    }
  }

  function rebuildLocations() {
    const previous = new Map(state.locations.map((loc) => [loc.key, loc]));
    const groups = new Map();

    state.photos.forEach((photo) => {
      if (photo.lat == null) return;
      const key = `${photo.lat.toFixed(3)},${photo.lon.toFixed(3)}`;
      if (!groups.has(key)) {
        groups.set(key, { key, lat: 0, lon: 0, count: 0 });
      }
      const group = groups.get(key);
      group.lat += photo.lat;
      group.lon += photo.lon;
      group.count += 1;
    });

    state.locations = Array.from(groups.values()).map((group) => {
      const lat = group.lat / group.count;
      const lon = group.lon / group.count;
      const old = previous.get(group.key);
      const cached = geoCache[group.key];
      let label = old ? old.label : cached ? cached.label : "";
      let area = old ? old.area : cached ? cached.area : "";
      let status = old ? old.status : cached ? "done" : "idle";
      if (status === "loading") status = "idle";
      return { key: group.key, lat, lon, count: group.count, label, area, status };
    });

    renderLocations();
    processGeoQueue();
  }

  function renderLocations() {
    const hasPhotos = state.photos.length > 0;
    const hasCoords = state.locations.length > 0;

    locBlock.hidden = !hasPhotos;
    locListEl.innerHTML = "";

    if (!hasPhotos) return;

    locCountEl.textContent = hasCoords
      ? `${state.locations.length}곳`
      : "위치 정보 없음";

    locHint.hidden = hasCoords;

    if (!hasCoords) {
      locHint.textContent =
        "이 사진들에는 GPS 정보가 없어요. 스크린샷이나 편집한 사진은 위치가 지워지기도 합니다. 장소를 직접 입력해 주세요.";
      return;
    }

    state.locations.slice(0, 4).forEach((loc) => {
      const row = document.createElement("div");
      row.className = "loc";

      const body = document.createElement("div");
      body.className = "loc-body";

      const name = document.createElement("div");
      name.className = "loc-name";
      name.textContent =
        loc.status === "loading"
          ? "장소 이름을 찾는 중…"
          : loc.label || "위치 이름을 찾지 못했어요";

      const meta = document.createElement("div");
      meta.className = "loc-meta";
      const coordText = `${loc.lat.toFixed(4)}, ${loc.lon.toFixed(4)}`;
      meta.textContent =
        loc.area ? `${loc.area} · ${coordText}` : `${coordText} · 사진 ${loc.count}장`;

      body.append(name, meta);

      const apply = document.createElement("button");
      apply.type = "button";
      apply.className = "loc-apply";
      const isApplied =
        loc.label && placeInput.value.trim() === loc.label.trim();
      if (isApplied) apply.classList.add("is-on");
      apply.textContent = isApplied ? "적용됨" : "적용";
      apply.disabled = !loc.label || loc.status === "loading";
      apply.addEventListener("click", () => {
        placeInput.value = loc.label;
        state.placeAutoFilled = true;
        state.placeAddress = cleanAreaText(loc.area, loc.label);
        showPlaceAddress();
        renderLocations();
        toast("장소를 채웠어요. 필요하면 다듬어 주세요.");
      });

      row.append(body, apply);
      locListEl.appendChild(row);
    });
  }

  /* 주소에서 큰 위치(시·구·국가)만 남깁니다.
     Nominatim·AI가 'Vfruit 냐짱' 같은 주변 상호나 '~ 근처'를 섞어 주면
     초안 본문에 엉뚱한 가게 이름이 들어가므로, 채우는 단계에서 잘라냅니다. */
  const AREA_BUSINESS_WORDS = /(카페|cafe|coffee|마트|mart|식당|restaurant|상점|shop|store|과일|fruit|편의점|약국|pharmacy)/i;

  function cleanAreaText(raw, place = "") {
    const source = safeText(raw).replace(/\([^)]*\)/g, " ");
    if (!source) return "";
    const placeFold = foldText(place);
    const parts = source
      .split(/[,，/|·]+|\s+-\s+/)
      .map((part) => part.replace(/\s+/g, " ").trim())
      .filter(Boolean)
      .filter(
        (part) =>
          !/(근처|옆|앞|뒤|건너편|인접|인근|맞은편|near|next to|opposite)/i.test(part)
      )
      .filter((part) => !AREA_BUSINESS_WORDS.test(part))
      .filter((part) => {
        if (!placeFold) return true;
        const folded = foldText(part);
        // 장소명은 이미 '장소' 칸에 있으니 주소에서는 뺍니다.
        return folded !== placeFold && !folded.includes(placeFold);
      });
    // 시·구·국가처럼 뒤쪽의 큰 단위만 남기고, 앞쪽 주소 조각은 과감히 버립니다.
    return parts.slice(-3).join(", ");
  }

  async function reverseGeocode(lat, lon) {
    // 1) OpenStreetMap Nominatim (POI/building 단위)
    try {
      const url =
        "https://nominatim.openstreetmap.org/reverse?format=jsonv2" +
        `&lat=${lat.toFixed(6)}&lon=${lon.toFixed(6)}` +
        "&zoom=18&addressdetails=1&accept-language=ko";
      const response = await fetch(url, { headers: { Accept: "application/json" } });
      if (response.ok) {
        const data = await response.json();
        const address = data.address || {};
        const isRoadLike = ["highway", "place", "boundary"].includes(data.category);
        const primary =
          address.tourism ||
          address.attraction ||
          address.leisure ||
          address.amenity ||
          address.shop ||
          address.building ||
          address.house_name ||
          (!isRoadLike ? data.name : "") ||
          address.neighbourhood ||
          address.suburb ||
          address.city ||
          address.town ||
          address.village ||
          "";
        const city =
          address.city ||
          address.town ||
          address.village ||
          address.municipality ||
          address.county ||
          "";
        // 상호·건물명(primary)은 장소 이름으로만 쓰고, 주소는 행정구역만 모읍니다.
        const areaParts = Array.from(
          new Set(
            [
              address.suburb ||
                address.neighbourhood ||
                address.quarter ||
                address.city_district,
              city,
              address.state || address.province,
              address.country,
            ].filter(Boolean)
          )
        );
        const label = [primary, city && city !== primary ? city : ""]
          .filter(Boolean)
          .join(" ");
        if (label) return { label, area: cleanAreaText(areaParts.join(", "), label) };
      }
    } catch (error) {
      /* fall through */
    }

    // 2) BigDataCloud — Nominatim 실패 시 보조
    try {
      const url =
        "https://api.bigdatacloud.net/data/reverse-geocode-client" +
        `?latitude=${lat.toFixed(6)}&longitude=${lon.toFixed(6)}&localityLanguage=ko`;
      const response = await fetch(url);
      if (response.ok) {
        const data = await response.json();
        const label = data.locality || data.city || data.principalSubdivision || "";
        const area = cleanAreaText(
          [data.city, data.principalSubdivision, data.countryName].filter(Boolean).join(", "),
          label
        );
        if (label) return { label, area };
      }
    } catch (error) {
      /* ignore */
    }

    return null;
  }

  let geoRunning = false;
  async function processGeoQueue() {
    if (geoRunning) return;
    geoRunning = true;
    try {
      for (const loc of state.locations) {
        if (loc.status !== "idle") continue;

        const cached = geoCache[loc.key];
        if (cached) {
          loc.label = cached.label;
          loc.area = cached.area;
          loc.status = "done";
          renderLocations();
          continue;
        }

        loc.status = "loading";
        renderLocations();

        await sleep(1100);
        const found = await reverseGeocode(loc.lat, loc.lon);
        if (found) {
          loc.label = found.label;
          loc.area = found.area;
          loc.status = "done";
          geoCache[loc.key] = { label: found.label, area: found.area };
          saveGeoCache();
        } else {
          loc.status = "error";
        }

        renderLocations();

        if (
          loc.status === "done" &&
          loc.label &&
          !state.placeAutoFilled &&
          !placeInput.value.trim()
        ) {
          placeInput.value = loc.label;
          state.placeAutoFilled = true;
          renderLocations();
        }
      }
    } finally {
      geoRunning = false;
    }
    // 사진이 처리 중에 더 들어온 경우 이어서 진행
    if (state.locations.some((loc) => loc.status === "idle")) {
      setTimeout(processGeoQueue, 0);
    }
  }

  placeInput.addEventListener("input", () => {
    placeInput.classList.remove("is-invalid");
    state.placeAutoFilled = Boolean(placeInput.value.trim());
    if (state.placeAddress || state.placeHours || state.placeNote) {
      state.placeAddress = "";
      state.placeHours = "";
      state.placeNote = "";
      showPlaceAddress();
    }
  });

  /* ---------- 장소 검색 (OpenStreetMap Nominatim + Photon · 무료, 라이브러리 없음) ---------- */

  const placeSearchBtn = $("#placeSearchBtn");
  const placeResults = $("#placeResults");
  const placeHelp = $("#placeHelp");
  const placeSearchIcon = $("#placeSearchIcon");
  let placeSearchSeq = 0;

  // 주요 해외 도시 한국어 → 영문 (오픈맵 DB에는 대부분 현지어·영문 이름으로 들어 있어요)
  const CITY_EN = {
    "나트랑": "Nha Trang", "냐짱": "Nha Trang", "냐쨩": "Nha Trang",
    "다낭": "Da Nang", "푸꾸옥": "Phu Quoc", "하노이": "Hanoi",
    "호치민": "Ho Chi Minh", "호찌민": "Ho Chi Minh", "사이공": "Ho Chi Minh",
    "호이안": "Hoi An", "후에": "Hue", "달랏": "Da Lat", "무이네": "Mui Ne",
    "방콕": "Bangkok", "푸켓": "Phuket", "치앙마이": "Chiang Mai", "파타야": "Pattaya",
    "코사무이": "Koh Samui", "사무이": "Koh Samui", "끄라비": "Krabi",
    "발리": "Bali", "자카르타": "Jakarta", "싱가포르": "Singapore", "쿠알라룸푸르": "Kuala Lumpur",
    "도쿄": "Tokyo", "동경": "Tokyo", "오사카": "Osaka", "교토": "Kyoto", "삿포로": "Sapporo",
    "후쿠오카": "Fukuoka", "오키나와": "Okinawa", "나고야": "Nagoya", "요코하마": "Yokohama",
    "나가사키": "Nagasaki", "오카야마": "Okayama", "고베": "Kobe", "니세코": "Niseko",
    "타이베이": "Taipei", "가오슝": "Kaohsiung", "타이중": "Taichung", "홍콩": "Hong Kong", "마카오": "Macau",
    "파리": "Paris", "런던": "London", "로마": "Rome", "바르셀로나": "Barcelona", "마드리드": "Madrid",
    "베네치아": "Venice", "베니스": "Venice", "밀라노": "Milan", "프라하": "Prague", "비엔나": "Vienna",
    "암스테르담": "Amsterdam", "취리히": "Zurich", "인터라켄": "Interlaken", "뮌헨": "Munich",
    "베를린": "Berlin", "리스본": "Lisbon", "이스탄불": "Istanbul", "아테네": "Athens", "산토리니": "Santorini",
    "뉴욕": "New York", "로스앤젤레스": "Los Angeles", "샌프란시스코": "San Francisco",
    "라스베가스": "Las Vegas", "라스베이거스": "Las Vegas", "시카고": "Chicago",
    "하와이": "Hawaii", "호놀룰루": "Honolulu", "괌": "Guam", "사이판": "Saipan",
    "시드니": "Sydney", "멜버른": "Melbourne", "오클랜드": "Auckland",
    "두바이": "Dubai", "아부다비": "Abu Dhabi", "카이로": "Cairo",
    "세부": "Cebu", "보라카이": "Boracay", "보홀": "Bohol", "마닐라": "Manila", "엘니도": "El Nido",
    "시엠립": "Siem Reap", "앙코르": "Angkor", "프놈펜": "Phnom Penh", "비엔티안": "Vientiane",
    "루앙프라방": "Luang Prabang", "양곤": "Yangon",
    "상하이": "Shanghai", "베이징": "Beijing", "칭다오": "Qingdao", "청도": "Qingdao", "시안": "Xian",
    "울란바토르": "Ulaanbaatar", "시애틀": "Seattle", "보스턴": "Boston", "밴쿠버": "Vancouver",
    "토론토": "Toronto", "몰디브": "Maldives",
  };

  const CITY_KEYS = Object.keys(CITY_EN).sort((a, b) => b.length - a.length);

  // 한국어로 부르는 해외 체인·브랜드 이름도 영문으로 바꿔 같이 찾습니다.
  const BRAND_EN = {
    "노보텔": "Novotel", "이비스": "ibis", "소피텔": "Sofitel", "풀만": "Pullman",
    "메리어트": "Marriott", "셰라톤": "Sheraton", "쉐라톤": "Sheraton", "힐튼": "Hilton",
    "하얏트": "Hyatt", "인터컨티넨탈": "InterContinental", "르메르디앙": "Le Meridien",
    "리츠칼튼": "Ritz-Carlton", "포시즌스": "Four Seasons", "만다린": "Mandarin",
    "반얀트리": "Banyan Tree", "식스센스": "Six Senses", "아만": "Aman",
    "빈펄": "Vinpearl", "무엉탄": "Muong Thanh", "하바나": "Havana",
    "라임스파": "Lime Spa", "스타벅스": "Starbucks", "맥도날드": "McDonald's",
    "하이랜드커피": "Highlands Coffee", "콩카페": "Cong Caphe",
  };
  const BRAND_KEYS = Object.keys(BRAND_EN).sort((a, b) => b.length - a.length);

  // 이름만으로는 어느 업체인지 가릴 수 없는 흔한 낱말은 브랜드 낱말로 치지 않습니다.
  const GENERIC_PLACE_WORDS = new Set([
    "spa", "hotel", "resort", "massage", "restaurant", "cafe", "coffee", "beach", "bar",
    "마사지", "스파", "호텔", "리조트", "숙소", "맛집", "카페", "해변",
  ]);

  function detectCityName(query) {
    const text = safeText(query);
    for (const ko of CITY_KEYS) {
      if (text.includes(ko)) return { ko, en: CITY_EN[ko] };
    }
    return null;
  }

  function toEnglishQuery(query) {
    let result = safeText(query);
    let changed = false;
    CITY_KEYS.forEach((ko) => {
      if (result.includes(ko)) {
        result = result.split(ko).join(` ${CITY_EN[ko]} `);
        changed = true;
      }
    });
    BRAND_KEYS.forEach((ko) => {
      if (result.includes(ko)) {
        result = result.split(ko).join(` ${BRAND_EN[ko]} `);
        changed = true;
      }
    });
    result = result.replace(/\s+/g, " ").trim();
    return changed && result !== safeText(query) ? result : "";
  }

  function contentTokens(query, city) {
    let rest = safeText(query);
    if (city) rest = rest.split(city.ko).join(" ");
    return rest
      .split(/[\s,·ㆍ/|]+/)
      .map((token) => token.trim())
      .filter((token) => token.length >= 2 && !GENERIC_PLACE_WORDS.has(token.toLowerCase()));
  }

  function placeItemFromNominatim(item) {
    return {
      name: safeText(item.name) || safeText(item.display_name).split(",")[0],
      display_name: safeText(item.display_name),
      address: item.address || {},
      lat: Number(item.lat),
      lon: Number(item.lon),
      type: item.addresstype || item.type || "",
      category: item.category || "",
    };
  }

  function placeItemFromPhoton(feature) {
    const props = (feature && feature.properties) || {};
    const coords = (feature && feature.geometry && feature.geometry.coordinates) || [];
    const street = [props.housenumber, props.street].filter(Boolean).join(" ");
    const display = [props.name, street, props.district, props.city || props.county, props.state, props.country]
      .filter(Boolean)
      .filter((part, index, list) => list.indexOf(part) === index)
      .join(", ");
    return {
      name: safeText(props.name) || safeText(props.street) || safeText(props.city) || "이름 없는 장소",
      display_name: display,
      address: {
        city: props.city,
        town: props.town,
        district: props.district,
        state: props.state,
        country: props.country,
      },
      lat: Number(coords[1]),
      lon: Number(coords[0]),
      type: props.type || "",
      category: props.osm_value || "",
    };
  }

  async function nominatimSearch(query) {
    const url =
      "https://nominatim.openstreetmap.org/search?format=jsonv2&addressdetails=1" +
      `&limit=6&accept-language=ko&q=${encodeURIComponent(query)}`;
    const response = await fetch(url, { headers: { Accept: "application/json" } });
    if (!response.ok) throw new Error(`HTTP ${response.status}`);
    const data = await response.json();
    return (Array.isArray(data) ? data : []).map(placeItemFromNominatim);
  }

  async function photonSearch(query) {
    const url = `https://photon.komoot.io/api/?limit=8&q=${encodeURIComponent(query)}`;
    const response = await fetch(url, { headers: { Accept: "application/json" } });
    if (!response.ok) throw new Error(`HTTP ${response.status}`);
    const data = await response.json();
    const features = data && Array.isArray(data.features) ? data.features : [];
    return features
      .map(placeItemFromPhoton)
      .filter((item) => Number.isFinite(item.lat) && Number.isFinite(item.lon));
  }

  function uniquePlaces(items) {
    const seen = new Set();
    return items.filter((item) => {
      const name = safeText(item.name).toLowerCase();
      const display = safeText(item.display_name).toLowerCase();
      // 같은 곳이 두 API에서 이름만 조금 다르게 오는 경우가 많아 주소+좌표로 함께 걸러냅니다.
      const byText = display || name;
      const byPoint = `${name}|${Math.round(item.lat * 1000)}|${Math.round(item.lon * 1000)}`;
      if (seen.has(byText) || seen.has(byPoint)) return false;
      seen.add(byText);
      seen.add(byPoint);
      return true;
    });
  }

  function foldText(value) {
    // 베트남어 등 발음기호가 붙은 지명도 같은 이름으로 비교합니다. (Đà Nẵng = Da Nang)
    return safeText(value)
      .normalize("NFD")
      .replace(/[\u0300-\u036f]/g, "")
      .replace(/đ/gi, "d")
      .toLowerCase();
  }

  function placeScore(item, tokens, city) {
    const haystack = foldText(`${item.name} ${item.display_name}`);
    let score = 0;
    tokens.forEach((token) => {
      if (haystack.includes(foldText(token))) score += 3;
    });
    if (city) {
      // 같은 이름의 다른 도시 업체(예: 인도 'Lime spa')를 우리 도시 결과로 보여 주지 않습니다.
      const inCity = haystack.includes(foldText(city.en)) || haystack.includes(foldText(city.ko));
      score += inCity ? 1 : -4;
    }
    return score;
  }

  function isAdminPlace(item) {
    return /city|town|administrative|municipality|county|state|historic|boundary/i.test(
      `${item.type} ${item.category} ${item.display_name}`
    );
  }

  async function findPlaces(query) {
    const city = detectCityName(query);
    const tokens = contentTokens(query, city);
    const english = toEnglishQuery(query);
    const englishTokens = english
      ? contentTokens(english, null).filter(
          (token) => !city || !city.en.toLowerCase().split(/\s+/).includes(token.toLowerCase())
        )
      : [];
    const scoreTokens = [...tokens, ...englishTokens];

    const first = await Promise.allSettled([nominatimSearch(query), photonSearch(query)]);
    let anyOk = first.some((result) => result.status === "fulfilled");
    let items = uniquePlaces(
      first.filter((result) => result.status === "fulfilled").flatMap((result) => result.value)
    );

    // 도시 이름만 넣은 경우: 그 도시(행정구역) 위주로 보여 줍니다.
    if (!tokens.length) {
      if (english) {
        const second = await Promise.allSettled([nominatimSearch(english), photonSearch(english)]);
        anyOk = anyOk || second.some((result) => result.status === "fulfilled");
        items = uniquePlaces([
          ...items,
          ...second.filter((result) => result.status === "fulfilled").flatMap((result) => result.value),
        ]);
      }
      const wanted = foldText((city && city.en) || query);
      const cityItems = items
        .filter((item) => {
          const haystack = foldText(item.display_name);
          if (haystack.includes(wanted)) return true;
          if (!city) return false;
          // 같은 이름의 국내 업체(예: 안산 '나트랑' 팬션)보다 현지 도시를 먼저 보여 줍니다.
          return haystack.includes(foldText(city.ko)) && !/대한민국|south korea|korea/i.test(item.display_name);
        })
        .sort((a, b) => Number(isAdminPlace(b)) - Number(isAdminPlace(a)))
        .slice(0, 4);
      return { items: cityItems, cityPlace: null, city, failed: !anyOk };
    }

    const required = 3;
    let matched = items
      .map((item) => ({ item, score: placeScore(item, scoreTokens, city) }))
      .filter((entry) => entry.score >= required)
      .sort((a, b) => b.score - a.score)
      .map((entry) => entry.item);

    // 원본 쿼리로 못 찾으면, 도시·브랜드 이름을 영문으로 바꿔 한 번 더 (예: 라임스파 나트랑 → Lime Spa Nha Trang)
    if (!matched.length && english) {
      const second = await Promise.allSettled([nominatimSearch(english), photonSearch(english)]);
      anyOk = anyOk || second.some((result) => result.status === "fulfilled");
      items = uniquePlaces([
        ...items,
        ...second.filter((result) => result.status === "fulfilled").flatMap((result) => result.value),
      ]);
      matched = items
        .map((item) => ({ item, score: placeScore(item, scoreTokens, city) }))
        .filter((entry) => entry.score >= required)
        .sort((a, b) => b.score - a.score)
        .map((entry) => entry.item);
    }

    // 브랜드가 오픈맵에 없으면, 도시만이라도 채울 수 있게 도시 후보를 찾아 둡니다.
    let cityPlace = null;
    if (!matched.length && city) {
      const cityResults = await nominatimSearch(city.en).catch(() => []);
      cityPlace =
        cityResults.find((item) => isAdminPlace(item)) || cityResults.find((item) => item.name) || null;
    }

    return { items: matched.slice(0, 4), cityPlace, city, failed: !anyOk };
  }

  function searchMapsUrl(query) {
    return `https://www.google.com/maps/search/?api=1&query=${encodeURIComponent(query)}`;
  }

  function showPlaceAddress() {
    if (!placeHelp) return;
    const lines = [];
    if (state.placeAddress) lines.push(`주소 · ${state.placeAddress}`);
    if (state.placeHours) lines.push(`영업시간 · ${state.placeHours}`);
    if (state.placeNote) lines.push(`특징 · ${state.placeNote}`);
    placeHelp.hidden = !lines.length;
    placeHelp.textContent = lines.join("\n");
  }

  function shortPlaceLabel(item) {
    const address = item.address || {};
    const name = item.name || safeText(item.display_name).split(",")[0];
    const city =
      address.city || address.town || address.village || address.county || address.state || "";
    const label = [name, city && city !== name ? city : ""].filter(Boolean).join(" ");
    return label || safeText(item.display_name).split(",")[0];
  }

  function fillPlace(name, address, extra = {}) {
    placeInput.value = name;
    state.placeAddress = cleanAreaText(address, name);
    state.placeHours = safeText(extra.hours);
    state.placeNote = safeText(extra.note);
    state.placeAutoFilled = true;
    placeInput.classList.remove("is-invalid");
    showPlaceAddress();
    placeResults.hidden = true;
    placeResults.innerHTML = "";
    toast("장소와 주소를 채웠어요");
  }

  /* ---------- 구글맵 링크·AI로 장소 확정하기 (v4) ---------- */

  function decodeMapName(value) {
    let text = safeText(value).replace(/\+/g, " ");
    try {
      text = decodeURIComponent(text);
    } catch (error) {
      /* 잘못된 인코딩은 그대로 씁니다 */
    }
    return text.replace(/\s+/g, " ").trim();
  }

  function parseMapLink(raw) {
    const value = safeText(raw);
    if (!value) return null;
    const urlMatch = value.match(/https?:\/\/[^\s"'<>]+/i);
    const source = urlMatch ? urlMatch[0] : value;

    let name = "";
    const placeMatch =
      source.match(/\/maps\/place\/([^/@?]+)/i) || source.match(/\/place\/([^/@?]+)/i);
    if (placeMatch) name = decodeMapName(placeMatch[1]);
    if (!name) {
      const qMatch = source.match(/[?&](?:q|query)=([^&]+)/i);
      if (qMatch) name = decodeMapName(qMatch[1]);
    }

    // 좌표만 들어 있는 링크(?query=12.2,109.1)는 이름으로 쓰지 않습니다.
    if (/^-?\d+(?:\.\d+)?\s*,\s*-?\d+(?:\.\d+)?$/.test(name)) name = "";

    // 장소 핀(!3d/!4d) 좌표를 우선 쓰고, 없으면 지도 중심(@lat,lng) 좌표를 씁니다.
    let lat = null;
    let lon = null;
    const pin = source.match(/!3d(-?\d+(?:\.\d+)?)!4d(-?\d+(?:\.\d+)?)/);
    const at = source.match(/@(-?\d+(?:\.\d+)?),(-?\d+(?:\.\d+)?)/);
    const param = source.match(
      /[?&](?:query|ll|center|q)=(-?\d+(?:\.\d+)?),(-?\d+(?:\.\d+)?)/
    );
    const point = pin || at || param;
    if (point) {
      const nextLat = Number(point[1]);
      const nextLon = Number(point[2]);
      if (Math.abs(nextLat) <= 90 && Math.abs(nextLon) <= 180) {
        lat = nextLat;
        lon = nextLon;
      }
    }

    const short = /maps\.app\.goo\.gl|goo\.gl\/maps/i.test(source);
    if (!name && lat == null && !short) return null;
    return { name, lat, lon, short, url: source };
  }

  async function applyMapLink(raw, button) {
    if (button) button.disabled = true;
    try {
      const parsed = parseMapLink(raw);
      if (!parsed) return { ok: false, reason: "not-link" };

      let name = parsed.name;
      let address = "";
      if (parsed.lat != null && parsed.lon != null) {
        // 좌표가 있으면 Nominatim 역지오코딩으로 주소까지 채웁니다.
        const found = await reverseGeocode(parsed.lat, parsed.lon);
        if (found) {
          address = found.area || "";
          if (!name) name = found.label;
        }
      }
      if (!name) name = safeText(placeInput.value);
      if (!name) {
        return { ok: false, reason: parsed.short ? "short-unknown" : "no-name" };
      }

      fillPlace(name, address);
      if (parsed.short && parsed.lat == null) {
        toast("단축 링크라 주소는 읽지 못했어요. 이름만 채웠어요");
      } else if (address) {
        toast("구글맵 링크에서 장소와 주소를 채웠어요");
      } else {
        toast("구글맵 링크에서 장소를 채웠어요");
      }
      return { ok: true, address };
    } catch (error) {
      return { ok: false, reason: "error" };
    } finally {
      if (button) button.disabled = false;
    }
  }

  function placeAiPrompt(query) {
    return [
      `여행 블로그에 쓸 장소를 찾고 있어: "${query}"`,
      "정확한 영문 또는 현지 상호명, 실제 도로명 주소, 영업시간, 핵심 특징 한 줄을 확인해 줘.",
      "아래 형식의 JSON 배열만 출력해. 설명, 인사말, 코드블록 표시는 쓰지 마.",
      '[{"name":"영문 또는 현지 상호명","address":"도시·구·거리를 포함한 실제 주소","hours":"영업시간, 모르면 빈 문자열","note":"한국어 한 줄 특징, 모르면 빈 문자열"}]',
      "최대 3개. 같은 장소를 이름만 바꿔 중복해서 넣지 마. 확실하지 않은 값은 빈 문자열로 둬.",
    ].join("\n");
  }

  async function geminiSearchRequest(model, prompt, key, tool) {
    const requestBody = {
      contents: [{ role: "user", parts: [{ text: prompt }] }],
      generationConfig: geminiGenerationConfig(model),
    };
    if (tool) requestBody.tools = [{ [tool]: {} }];

    const response = await fetch(geminiEndpoint(model, key), {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(requestBody),
    });
    const data = await response.json().catch(() => ({}));
    if (!response.ok) {
      const message = (data.error && data.error.message) || `HTTP ${response.status}`;
      const error = new Error(`${message} (HTTP ${response.status})`);
      error.status = response.status;
      error.reason = (data.error && data.error.status) || "";
      throw error;
    }
    if (data.promptFeedback && data.promptFeedback.blockReason) {
      throw new Error(`요청이 안전 정책으로 차단됐어요. (${data.promptFeedback.blockReason})`);
    }
    const candidate = (data.candidates || [])[0];
    const parts = (candidate && candidate.content && candidate.content.parts) || [];
    return parts
      .filter((part) => !part.thought)
      .map((part) => part.text || "")
      .join("")
      .trim();
  }

  async function geminiPlaceLookup(prompt, key) {
    const cached = safeText(localStorage.getItem(LS_GEMINI_MODEL));
    const models = [];
    if (cached) models.push(cached);
    GEMINI_MODEL_CHAIN.forEach((model) => {
      if (!models.includes(model)) models.push(model);
    });

    // 모델이 google_search 툴을 400으로 거부하면 다른 이름, 마지막에는 툴 없이 시도합니다.
    const tools = ["google_search", "google_search_retrieval", ""];
    let attempts = 0;
    let lastError = null;

    for (const model of models) {
      for (const tool of tools) {
        if (attempts >= 6) break;
        attempts += 1;
        try {
          const text = await geminiSearchRequest(model, prompt, key, tool);
          if (text) {
            if (model !== cached) localStorage.setItem(LS_GEMINI_MODEL, model);
            return text;
          }
          lastError = new Error("AI 응답이 비어 있어요.");
        } catch (error) {
          lastError = error;
          if (isGeminiKeyError(error)) throw error;
          if (isGeminiQuotaError(error)) throw error; // 한도 초과는 툴·모델을 바꿔도 같습니다
          if (error.status === 400) continue; // 툴 미지원 → 다음 툴 이름/모델
          break; // 모델 없음·서버 오류 → 다음 모델
        }
      }
      if (attempts >= 6) break;
    }
    throw lastError || new Error("AI 장소 찾기에 실패했어요.");
  }

  function parseAiPlaces(text) {
    let body = safeText(text);
    const fenced = body.match(/```(?:json)?([\s\S]*?)```/i);
    if (fenced) body = fenced[1];
    const start = body.indexOf("[");
    const end = body.lastIndexOf("]");
    if (start >= 0 && end > start) body = body.slice(start, end + 1);

    let data = null;
    try {
      data = JSON.parse(body);
    } catch (error) {
      return [];
    }
    if (!Array.isArray(data)) return [];

    const list = [];
    data.forEach((row) => {
      if (!row || typeof row !== "object") return;
      const name = safeText(row.name || row.place || row.title);
      if (!name) return;
      if (list.some((item) => item.name.toLowerCase() === name.toLowerCase())) return;
      list.push({
        name,
        address: safeText(row.address || row.location),
        hours: safeText(row.hours || row.opening_hours || row.openingHours),
        note: safeText(row.note || row.feature || row.description),
      });
    });
    return list.slice(0, 3);
  }

  function renderAiPlaceCards(box, items) {
    box.innerHTML = "";

    const head = document.createElement("b");
    head.className = "place-ai-head";
    head.textContent = "AI가 웹에서 찾은 장소";

    const hint = document.createElement("span");
    hint.className = "place-ai-hint";
    hint.textContent = "누르면 장소·주소·영업시간이 입력란과 본문에 채워져요";
    box.append(head, hint);

    items.forEach((item) => {
      const button = document.createElement("button");
      button.type = "button";
      button.className = "place-result place-result-ai";

      const name = document.createElement("b");
      name.textContent = item.name;
      button.appendChild(name);

      if (item.address) {
        const address = document.createElement("span");
        address.textContent = item.address;
        button.appendChild(address);
      }

      const extra = [item.hours && `영업시간 ${item.hours}`, item.note]
        .filter(Boolean)
        .join(" · ");
      if (extra) {
        const meta = document.createElement("span");
        meta.className = "place-result-meta";
        meta.textContent = extra;
        button.appendChild(meta);
      }

      button.addEventListener("click", () => {
        fillPlace(item.name, item.address, { hours: item.hours, note: item.note });
        toast(`‘${item.name}’ 정보를 채웠어요`);
      });
      box.appendChild(button);
    });

    const foot = document.createElement("span");
    foot.className = "place-ai-hint";
    foot.textContent = "AI가 찾은 정보예요. 예약 전에 구글맵에서 영업시간을 한 번 더 확인해 주세요.";
    box.appendChild(foot);
  }

  async function startAiPlaceLookup(query, box, seq) {
    const key = settings.key("gemini");
    if (!key) {
      box.remove();
      return;
    }
    try {
      const text = await geminiPlaceLookup(placeAiPrompt(query), key);
      if (seq != null && seq !== placeSearchSeq) return;
      const items = parseAiPlaces(text);
      if (!items.length) {
        box.remove();
        return;
      }
      renderAiPlaceCards(box, items);
    } catch (error) {
      if (seq != null && seq !== placeSearchSeq) return;
      box.innerHTML =
        '<p class="place-ai-status">AI 장소 찾기를 쓰지 못했어요. 아래에서 이름 그대로 확정하거나 구글맵 링크를 붙여넣어 주세요.</p>';
    }
  }

  function renderPlaceResults(result, query, seq) {
    if (!placeResults) return;
    placeResults.innerHTML = "";
    placeResults.hidden = false;
    const items = (result && result.items) || [];

    if (items.length) {
      items.slice(0, 4).forEach((item) => {
        const button = document.createElement("button");
        button.type = "button";
        button.className = "place-result";

        const name = document.createElement("b");
        name.textContent = shortPlaceLabel(item);

        const address = document.createElement("span");
        address.textContent = safeText(item.display_name);

        button.append(name, address);
        button.addEventListener("click", () => fillPlace(name.textContent, safeText(item.display_name)));
        placeResults.appendChild(button);
      });
      return;
    }

    if (result && result.failed) {
      const failed = document.createElement("p");
      failed.className = "place-result-empty";
      failed.textContent =
        "검색에 실패했어요. 잠시 후 다시 시도하거나 장소를 직접 입력해 주세요. 입력한 장소 그대로 초안을 만들 수 있어요.";
      placeResults.appendChild(failed);
      return;
    }

    // 오픈맵에 없는 업체: 오류처럼 보이지 않게 안내하고, 앱 안에서 확정할 수단을 함께 줍니다.
    const canUseAi = settings.provider === "gemini" && settings.hasKey();
    let aiBox = null;
    if (canUseAi) {
      aiBox = document.createElement("div");
      aiBox.className = "place-ai-box";
      aiBox.innerHTML =
        '<p class="place-ai-status">AI에게 장소 정보를 물어보는 중…</p>';
      placeResults.appendChild(aiBox);
    }

    const card = document.createElement("div");
    card.className = "place-empty-card";

    const title = document.createElement("b");
    title.textContent = "지도 DB에 등록되지 않은 업체예요.";

    const body = document.createElement("p");
    body.textContent = `그대로 두셔도 ‘${query}’ 기준으로 글을 써 줘요. 이름 그대로 확정하거나, 구글맵에서 확인한 링크를 붙여넣으면 주소까지 채워 드려요.`;

    card.append(title, body);

    const actions = document.createElement("div");
    actions.className = "place-actions";

    const confirmBtn = document.createElement("button");
    confirmBtn.type = "button";
    confirmBtn.className = "place-confirm-btn";
    confirmBtn.textContent = "이 이름 그대로 확정하기";
    confirmBtn.addEventListener("click", () => {
      fillPlace(query, "");
      toast("장소 이름을 그대로 확정했어요");
    });
    actions.appendChild(confirmBtn);

    const link = document.createElement("a");
    link.className = "place-map-link";
    link.href = searchMapsUrl(query);
    link.target = "_blank";
    link.rel = "noopener";
    link.textContent = "구글맵에서 확인하기";
    actions.appendChild(link);

    card.appendChild(actions);

    const mapRow = document.createElement("div");
    mapRow.className = "place-map-row";

    const mapInput = document.createElement("input");
    mapInput.type = "text";
    mapInput.className = "place-map-input";
    mapInput.placeholder = "구글맵 링크 붙여넣기 (선택)";
    mapInput.autocomplete = "off";
    mapInput.spellcheck = false;

    const mapBtn = document.createElement("button");
    mapBtn.type = "button";
    mapBtn.className = "place-map-apply";
    mapBtn.textContent = "채우기";

    const mapError = document.createElement("p");
    mapError.className = "place-map-error";
    mapError.hidden = true;

    async function runMapLink() {
      const typed = safeText(mapInput.value);
      mapError.hidden = true;
      if (!typed) {
        mapError.textContent = "구글맵 링크나 장소 이름을 붙여넣어 주세요.";
        mapError.hidden = false;
        return;
      }
      const result = await applyMapLink(typed, mapBtn);
      if (!result.ok) {
        if (result.reason === "short-unknown") {
          mapError.textContent =
            "단축 링크에서는 장소를 읽지 못했어요. 장소 이름을 적고 ‘이 이름 그대로 확정하기’를 눌러 주세요.";
        } else if (result.reason === "not-link") {
          mapError.textContent =
            "구글맵 링크가 아니에요. 이름만 적었다면 왼쪽 ‘이 이름 그대로 확정하기’를 눌러 주세요.";
        } else {
          mapError.textContent =
            "링크에서 장소를 읽지 못했어요. 구글맵에서 장소를 연 뒤 주소창의 전체 링크를 붙여넣어 주세요.";
        }
        mapError.hidden = false;
      }
    }

    mapBtn.addEventListener("click", runMapLink);
    mapInput.addEventListener("keydown", (event) => {
      if (event.key === "Enter") {
        event.preventDefault();
        event.stopPropagation();
        runMapLink();
      }
    });

    mapRow.append(mapInput, mapBtn);
    card.append(mapRow, mapError);

    if (result && result.city && result.cityPlace) {
      const cityBtn = document.createElement("button");
      cityBtn.type = "button";
      cityBtn.className = "place-city-btn";
      cityBtn.textContent = `${result.city.ko}(도시)로 채우기`;
      cityBtn.addEventListener("click", () =>
        fillPlace(result.city.ko, safeText(result.cityPlace.display_name))
      );
      card.appendChild(cityBtn);
    }

    placeResults.appendChild(card);

    if (aiBox) startAiPlaceLookup(query, aiBox, seq);
  }

  async function searchPlaces() {
    const typed = placeInput.value.trim();
    const fromPhoto = (state.locations.find((loc) => loc.label) || {}).label || "";
    const query = typed || fromPhoto;

    if (!query) {
      toast("장소 이름을 먼저 입력해 주세요");
      placeInput.focus();
      return;
    }

    const seq = ++placeSearchSeq;
    placeSearchBtn.disabled = true;
    placeSearchBtn.classList.add("is-loading");
    if (placeSearchIcon) placeSearchIcon.style.display = "none";
    placeResults.hidden = false;
    placeResults.innerHTML = '<p class="place-result-empty">장소를 찾는 중…</p>';

    try {
      const result = await findPlaces(query);
      if (seq !== placeSearchSeq) return;
      renderPlaceResults(result, query, seq);
    } catch (error) {
      if (seq !== placeSearchSeq) return;
      placeResults.hidden = false;
      placeResults.innerHTML =
        '<p class="place-result-empty">검색에 실패했어요. 잠시 후 다시 시도하거나 장소를 직접 입력해 주세요.</p>';
    } finally {
      if (seq === placeSearchSeq) {
        placeSearchBtn.disabled = false;
        placeSearchBtn.classList.remove("is-loading");
        if (placeSearchIcon) placeSearchIcon.style.display = "";
      }
    }
  }

  if (placeSearchBtn) {
    placeSearchBtn.addEventListener("click", searchPlaces);
  }

  placeInput.addEventListener("keydown", (event) => {
    if (event.key === "Enter") {
      event.preventDefault();
      event.stopPropagation();
      searchPlaces();
    }
  });

  document.addEventListener("click", (event) => {
    if (!placeResults || placeResults.hidden) return;
    if (
      placeResults.contains(event.target) ||
      event.target === placeInput ||
      event.target === placeSearchBtn
    ) {
      return;
    }
    placeResults.hidden = true;
  });

  /* ============================================================
     4. Form
     ============================================================ */

  /* ---------- 방문 시기: 연도·월 휠 선택 (iOS는 탭하면 하단 휠 피커) ---------- */

  const visitYearEl = $("#visitYear");
  const visitMonthEl = $("#visitMonth");

  function currentVisitValue() {
    const now = new Date();
    return `${now.getFullYear()}년 ${now.getMonth() + 1}월`;
  }

  function buildVisitOptions() {
    if (!visitYearEl || !visitMonthEl) return;
    const thisYear = new Date().getFullYear();
    const years = [];
    // 올해 기준 -4년 ~ +1년 (2026년에는 2022년~2027년)
    for (let year = thisYear - 4; year <= thisYear + 1; year += 1) years.push(year);
    visitYearEl.innerHTML = years
      .map((year) => `<option value="${year}">${year}년</option>`)
      .join("");
    if (!visitMonthEl.options.length) {
      const months = [];
      for (let month = 1; month <= 12; month += 1) months.push(`${month}월`);
      ["봄", "여름", "가을", "겨울"].forEach((season) => months.push(season));
      visitMonthEl.innerHTML = months
        .map((month) => `<option value="${month}">${month}</option>`)
        .join("");
    }
    setVisitValue(currentVisitValue());
  }

  function sortVisitYears() {
    if (!visitYearEl) return;
    const values = Array.from(visitYearEl.options)
      .map((option) => Number(option.value))
      .sort((a, b) => a - b);
    values.forEach((year) => {
      const option = Array.from(visitYearEl.options).find(
        (item) => Number(item.value) === year
      );
      if (option) visitYearEl.appendChild(option);
    });
  }

  function setVisitValue(text) {
    const value = safeText(text);
    if (!visitYearEl || !visitMonthEl) return;

    const yearMatch = value.match(/(\d{4})\s*년/);
    if (yearMatch) {
      const year = String(Number(yearMatch[1]));
      const exists = Array.from(visitYearEl.options).some(
        (option) => option.value === year
      );
      if (!exists) {
        // 선택 범위 밖 연도(초기화·예시 값 등)도 휠에서 고를 수 있게 추가합니다.
        const option = document.createElement("option");
        option.value = year;
        option.textContent = `${year}년`;
        visitYearEl.appendChild(option);
        sortVisitYears();
      }
      visitYearEl.value = year;
    }

    const seasonMatch = value.match(/봄|여름|가을|겨울/);
    const monthMatch = value.match(/(\d{1,2})\s*월/);
    if (seasonMatch) {
      visitMonthEl.value = seasonMatch[0];
    } else if (monthMatch) {
      visitMonthEl.value = `${Number(monthMatch[1])}월`;
    }
  }

  function getVisitValue() {
    const year = visitYearEl ? visitYearEl.value : "";
    const month = visitMonthEl ? visitMonthEl.value : "";
    return [year && `${year}년`, month].filter(Boolean).join(" ");
  }

  const companySelect = $("#company");
  const notesInput = $("#notes");
  const platformChips = $$("#platformChips input");

  platformChips.forEach((chip) => {
    const label = chip.closest(".chip");
    label.classList.toggle("is-checked", chip.checked);
    chip.addEventListener("change", () =>
      label.classList.toggle("is-checked", chip.checked)
    );
  });

  $$(".style-card").forEach((card) => {
    card.addEventListener("click", () => {
      $$(".style-card").forEach((other) => {
        other.classList.remove("is-on");
        other.setAttribute("aria-checked", "false");
      });
      card.classList.add("is-on");
      card.setAttribute("aria-checked", "true");
      state.style = card.dataset.style;
    });
  });

  function getPlatforms() {
    return platformChips.filter((chip) => chip.checked).map((chip) => chip.value);
  }

  $("#tripForm").addEventListener("keydown", (event) => {
    if (event.key === "Enter" && event.target.tagName !== "TEXTAREA") {
      event.preventDefault();
      generateBtn.click();
    }
  });

  function readForm() {
    const place = safeText(placeInput.value);
    return {
      place,
      placeAddress: cleanAreaText(state.placeAddress, place),
      placeHours: state.placeHours,
      placeNote: state.placeNote,
      visit: getVisitValue(),
      company: companySelect.value,
      style: state.style,
      platforms: getPlatforms(),
      notes: safeText(notesInput.value),
      coords: state.locations.map((loc) => ({
        lat: loc.lat,
        lon: loc.lon,
        label: loc.label,
      })),
    };
  }

  $("#fillSample").addEventListener("click", () => {
    placeInput.value = "나트랑 라임스파";
    setVisitValue("2026년 12월");
    companySelect.value = "부부";
    state.placeAddress = "";
    state.placeHours = "";
    state.placeNote = "";
    showPlaceAddress();
    notesInput.value = [
      "여행 마지막 날 공항 샌딩 서비스 때문에 예약함",
      "90분 이상 코스 2인 이상 예약 시 공항 픽업 또는 샌딩 1회 무료",
      "예약 할인 20% + 구글 리뷰 20% 총 40% 할인",
      "롯데마트 골드코스트에서 스파까지 무료 픽업, 짐 보관·샤워 가능, 저울 있어서 짐 무게 잴 수 있음",
      "택시 기사님이 50분 거리를 30분 만에 주파",
      "마사지는 시원한데 직원이 중간에 타월 빨래하러 자리 비움",
    ].join("\n");
    platformChips.forEach((chip) => {
      chip.checked = chip.value === "마이리얼트립" || chip.value === "클룩";
      chip.closest(".chip").classList.toggle("is-checked", chip.checked);
    });
    $$(".style-card").forEach((card) => {
      const on = card.dataset.style === "checkin";
      card.classList.toggle("is-on", on);
      card.setAttribute("aria-checked", String(on));
    });
    state.style = "checkin";
    state.placeAutoFilled = true;
    placeInput.classList.remove("is-invalid");
    toast("나트랑 예시로 채웠어요. 바로 초안을 만들어 보세요.");
  });

  /* ============================================================
     5. Demo draft generator
     - 여행 메모를 그대로 복붙하지 않고, 목적·할인·시설·이동·아쉬운 점으로
       나눠 본문 문장 안에 1인칭 경험담으로 녹입니다.
     - 스타일 A(체크인제이 정보+감성형) / 스타일 B(가성비 꿀팁형)는
       제목·도입부·소제목·구성·말투를 완전히 다르게 만듭니다.
     ============================================================ */

  const COMPANION = {
    부부: { with: "남편과 둘이서", short: "부부", tag: "부부여행" },
    커플: { with: "둘이서", short: "커플", tag: "커플여행" },
    가족: { with: "가족과 함께", short: "가족", tag: "가족여행" },
    친구: { with: "친구와 함께", short: "친구", tag: "친구여행" },
    혼자: { with: "혼자서", short: "혼자", tag: "혼자여행" },
  };

  function seasonOf(visit) {
    const text = safeText(visit);
    const seasonWord = (text.match(/봄|여름|가을|겨울/) || [""])[0];
    const monthMatch = text.match(/(\d{1,2})\s*월/);
    if (!monthMatch) return { season: seasonWord, month: "" };
    const month = Number(monthMatch[1]);
    const map = {
      12: "겨울", 1: "겨울", 2: "겨울",
      3: "봄", 4: "봄", 5: "봄",
      6: "여름", 7: "여름", 8: "여름",
      9: "가을", 10: "가을", 11: "가을",
    };
    return { season: map[month] || seasonWord, month: `${month}월` };
  }

  function buildDemoTags(input) {
    const compact = input.place.replace(/\s+/g, "");
    const tokens = input.place.split(/\s+/).filter(Boolean);
    const city = tokens.length > 1 ? tokens[0].replace(/\s+/g, "") : "";
    const { month, season } = seasonOf(input.visit);
    const tags = [];
    const add = (tag) => {
      const value = safeText(tag);
      if (value && !tags.includes(value)) tags.push(value);
    };

    add(compact);
    add(`${compact}여행`);
    add(`${compact}후기`);
    [ "가격", "예약방법", "예약", "가는법", "코스", "할인", "꿀팁", "위치" ].forEach((word) =>
      add(compact + word)
    );

    if (city) {
      add(city);
      ["여행", "자유여행", "숙소", "맛집", "액티비티", "날씨", "환전", "여행준비물"].forEach(
        (word) => add(city + word)
      );
    }

    add(COMPANION[input.company].tag);
    if (input.company === "부부") add("신혼여행");
    if (month) add(`${month}여행`);
    if (season) add(`${season}여행`);
    const longMinTag = input.notes.match(/(\d{1,3})\s*분\s*(?:이상|코스)/);
    if (longMinTag) add(`${longMinTag[1]}분코스`);
    if (input.style === "value") {
      add("가성비여행");
      add("가성비숙소");
    }
    if (/마사지|스파/.test(input.notes)) {
      add("마사지");
      add("스파");
      add(`${city || tokens[0]}마사지`);
    }
    if (/할인/.test(input.notes)) add("할인꿀팁");
    if (/공항|샌딩|픽업/.test(input.notes)) add("공항픽업");

    [
      "해외여행", "여행후기", "여행기록", "여행일정", "여행꿀팁",
      "여행준비물", "여행사진", "여행스냅", "주말여행", "휴양지추천",
      "해외여행준비", "여행코스", "자유여행", "여행에세이",
    ].forEach(add);

    if (tags.length < 30) {
      ["여행지추천", "숙소추천", "맛집추천", "액티비티추천", "여행정보", "여행팁"].forEach(add);
    }

    return tags.slice(0, 30);
  }

  /* ---------- 메모 해석 ---------- */

  const NOTE_SPACING = [
    [/마지막\s*날/g, "마지막 날"],
    [/공항\s*샌딩/g, "공항 샌딩"],
    [/무료\s*픽업/g, "무료 픽업"],
    [/짐\s*보관/g, "짐 보관"],
    [/예약\s*할인/g, "예약 할인"],
    [/구글\s*리뷰/g, "구글 리뷰"],
    [/서비스\s*때문에/g, "서비스 때문에"],
    [/가눙/g, "가능"],
    [/(\d{1,2})인\s*이상/g, "$1인 이상"],
    [/\s*\+\s*/g, " + "],
  ];

  const NOTE_ENDINGS = [
    [/있음$/, "있어요"],
    [/없음$/, "없어요"],
    [/됨$/, "됐어요"],
    [/임$/, "예요"],
    [/함$/, "했어요"],
    [/했다$/, "했어요"],
    [/한다$/, "해요"],
    [/했고$/, "했어요"],
    [/받고$/, "받았어요"],
    [/하고$/, "했어요"],
    [/되고$/, "됐어요"],
    [/있고$/, "있었어요"],
    [/없고$/, "없었어요"],
    [/가능$/, "가능했어요"],
    [/어서$/, "었어요"],
    [/아서$/, "았어요"],
  ];

  function tidyNoteText(raw) {
    let text = String(raw == null ? "" : raw).replace(/\r/g, "");
    NOTE_SPACING.forEach(([re, to]) => {
      text = text.replace(re, to);
    });
    return text.replace(/[ \t]{2,}/g, " ").trim();
  }

  function splitNoteClauses(raw) {
    return tidyNoteText(raw)
      .split(/\n+/)
      .flatMap((line) => line.replace(/^[\s\-•·*]+/, "").split(/(?<=[.?!])\s+/))
      .map((line) => line.replace(/^[\s\-•·*]+/, "").trim())
      .filter((line) => line.replace(/[\s.,·]/g, "").length > 1);
  }

  function polishNoteClause(raw) {
    let text = tidyNoteText(raw)
      .replace(/[.。!]+$/, "")
      .replace(/[,，]\s*$/, "")
      .trim();
    text = text.replace(/\s*-\s*/g, " ").replace(/\s{2,}/g, " ");
    for (const [re, to] of NOTE_ENDINGS) {
      re.lastIndex = 0;
      if (re.test(text)) return text.replace(re, to);
    }
    if (/(요|다|까|죠|네요|는데|지만)$/.test(text)) return text;
    return `${text}했어요`;
  }

  function analyzeNotes(raw) {
    const text = tidyNoteText(raw || "");
    const clauses = splitNoteClauses(text);
    const pickNum = (re) => {
      const found = text.match(re);
      return found ? Number(found[1]) : null;
    };

    const percents = (text.match(/(\d{1,3})\s*%/g) || [])
      .map((token) => Number(token.replace(/[^\d]/g, "")))
      .filter((value) => value > 0 && value <= 100);
    const reservePct = pickNum(/(?:예약\s*할인|예약)\s*(?:시|하면)?\s*(\d{1,3})\s*%/);
    const reviewPct = pickNum(/(?:구글\s*)?리뷰\s*(\d{1,3})\s*%/);
    const totalPct =
      pickNum(/(?:총|합계|도합)\s*(\d{1,3})\s*%/) ||
      (reservePct && reviewPct ? reservePct + reviewPct : null) ||
      (percents.length ? Math.max(...percents) : null);

    const longMin = pickNum(/(\d{1,3})\s*분\s*이상/);
    const partyMin = pickNum(/(\d{1,2})\s*인\s*이상/);
    const hasFree = /무료/.test(text);
    const airportFree = hasFree && /공항/.test(text) && /(픽업|샌딩)/.test(text);
    const cityPickup = /무료\s*픽업/.test(text);
    const citySpot = (text.match(/(롯데마트\s*골드코스트|골드코스트|롯데마트)/) || [])[1] || "";
    const luggage = /짐\s*보관|짐\s*맡|짐을\s*맡/.test(text);
    const shower = /샤워/.test(text);
    const scale = /저울/.test(text);
    const lastDay = /마지막\s*날/.test(text);
    const taxi = /택시|그랩|기사님|기사|드라이버/.test(text);
    const warm = /시원|좋았|만족|친절|깔끔|편했/.test(text);
    const oldCar = /오래된/.test(text);
    const massageGood = /시원|좋았|만족/.test(text);
    const kindStaff = /친절|편했/.test(text);

    const minutes = (text.match(/(\d{1,3})\s*분/g) || []).map((token) => Number(token.replace(/[^\d]/g, "")));
    const rideTimes = minutes.filter((value) => value !== longMin);
    const rideFrom = rideTimes.length >= 2 ? rideTimes[0] : null;
    const rideTo = rideTimes.length >= 2 ? rideTimes[1] : null;

    const purposeClause =
      clauses.find(
        (clause) =>
          /예약|위해|때문|들르|방문/.test(clause) &&
          /마지막|공항|샌딩|가기|전에/.test(clause)
      ) ||
      clauses.find((clause) => /예약\s*(함|했|하)/.test(clause)) ||
      "";

    const downClauses = clauses.filter(
      (clause) =>
        /(타월|빨래)/.test(clause) ||
        (/(아쉬|불편|실망|별로|그닥|단점|대기|느리|비움|자리\s*비|끊기)/.test(clause) &&
          !/무료|할인/.test(clause))
    );

    const money = Array.from(
      new Set(
        (text.match(/\d[\d,]*\s*(?:동|원|달러|엔|바트)/g) || []).map((token) =>
          token.replace(/\s+/g, "")
        )
      )
    ).slice(0, 4);

    const facilities = [];
    if (cityPickup) facilities.push(citySpot ? `${citySpot}에서 무료 픽업` : "무료 픽업");
    if (luggage) facilities.push("짐 보관");
    if (shower) facilities.push("샤워");
    if (scale) facilities.push("저울");

    let discountSentence = "";
    if (reservePct && reviewPct && totalPct) {
      discountSentence = `예약 할인 ${reservePct}%에 구글 리뷰 ${reviewPct}%까지 더해 총 ${totalPct}%를 할인받았어요.`;
    } else if (totalPct) {
      discountSentence = `예약하면서 총 ${totalPct}% 할인을 받았어요.`;
    }

    let discountChip = "";
    if (reservePct && reviewPct && totalPct) {
      discountChip = `예약 ${reservePct}% + 구글 리뷰 ${reviewPct}% = 총 ${totalPct}%`;
    } else if (totalPct) {
      discountChip = `총 ${totalPct}% 할인`;
    }

    const conditionPhrase =
      longMin && partyMin
        ? `${longMin}분 이상 코스로 ${partyMin}인 이상 예약하면`
        : longMin
        ? `${longMin}분 이상 코스로 예약하면`
        : partyMin
        ? `${partyMin}인 이상 예약하면`
        : "예약하면";

    let airportSentence = "";
    if (airportFree) {
      airportSentence = `${conditionPhrase} 공항 픽업이나 샌딩을 1회 무료로 해줘요.`;
    }

    let facilitySentence = "";
    if (facilities.length) {
      const pickupPart = cityPickup
        ? `${citySpot ? `${citySpot}에서 ` : "시내에서 "}스파까지 무료 픽업이 되고, `
        : "";
      const rest = [luggage ? "짐 보관" : "", shower ? "샤워" : "", scale ? "저울" : ""].filter(Boolean);
      facilitySentence = rest.length
        ? `${pickupPart}${rest.join("·")}까지 쓸 수 있었어요.`
        : `${pickupPart}픽업과 짐 정리가 한 번에 됐어요.`;
      if (scale) {
        facilitySentence += " 저울이 있어서 공항 가기 전에 짐 무게를 재볼 수 있었던 것도 편했어요.";
      }
    }

    let rideSentence = "";
    if (taxi && rideFrom && rideTo) {
      rideSentence = `${oldCar ? "차는 조금 오래된 편이었는데, " : ""}택시 기사님이 ${rideFrom}분 걸리는 거리를 ${rideTo}분 만에 데려다줬어요.`;
    }

    let downsideSentence = "";
    if (downClauses.length) {
      if (/타월|빨래/.test(downClauses[0])) {
        downsideSentence =
          "중간에 직원분이 타월을 빨래하러 가면서 자리를 비우셨어요. 그때마다 흐름이 살짝 끊겨서 아쉬웠습니다.";
      } else {
        downsideSentence = polishNoteClause(downClauses[0]);
      }
    }

    return {
      text,
      clauses,
      money,
      percents,
      reservePct,
      reviewPct,
      totalPct,
      longMin,
      partyMin,
      airportFree,
      cityPickup,
      citySpot,
      luggage,
      shower,
      scale,
      facilities,
      lastDay,
      taxi,
      warm,
      massageGood,
      kindStaff,
      oldCar,
      rideFrom,
      rideTo,
      purposeClause,
      discountSentence,
      discountChip,
      conditionPhrase,
      airportSentence,
      facilitySentence,
      rideSentence,
      downsideSentence,
    };
  }

  function purposeSentence(a) {
    if (a.lastDay && a.airportFree) {
      return "여행 마지막 날, 공항 샌딩까지 한 번에 해결하려고 예약했어요.";
    }
    if (a.lastDay) {
      return "여행 마지막 날, 남는 시간을 마무리 코스로 쓰려고 들렀어요.";
    }
    if (a.purposeClause) {
      return polishNoteClause(a.purposeClause);
    }
    return "";
  }

  function placeLine(input, place) {
    return input.placeAddress
      ? `위치 · ${input.placeAddress}`
      : `위치 · 지도 앱에서 ‘${place}’ 검색`;
  }

  function companionLabel(input) {
    if (input.company === "혼자") return "1인";
    if (input.company === "가족") return "가족";
    return "2인";
  }

  /* ---------- v3: 검색 키워드 제목 · 절차형 구성 ---------- */

  function courseText(a) {
    return a.longMin ? `${a.longMin}분 코스` : "기본 코스";
  }

  function conditionText(a) {
    return (
      [a.longMin ? `${a.longMin}분 이상` : "", a.partyMin ? `${a.partyMin}인 이상` : ""]
        .filter(Boolean)
        .join(" ") || "예약 조건"
    );
  }

  function benefitLine(a) {
    const parts = [];
    if (a.airportFree) {
      parts.push(`${conditionText(a)} 예약 시 공항 픽업이나 샌딩 1회 무료`);
    }
    if (a.reservePct && a.reviewPct && a.totalPct) {
      parts.push(`예약 ${a.reservePct}%에 구글 리뷰 ${a.reviewPct}%를 더해 총 ${a.totalPct}% 할인`);
    } else if (a.totalPct) {
      parts.push(`예약하면 총 ${a.totalPct}% 할인`);
    }
    if (a.luggage || a.shower || a.scale) {
      parts.push(`${facilityText(a)}까지 무료`);
    }
    if (!parts.length) {
      parts.push("예약 전에 조건만 확인하면 그대로 따라갈 수 있는 곳");
    }
    return parts.join(", ");
  }

  function facilityText(a) {
    return [a.luggage ? "짐 보관" : "", a.shower ? "샤워" : "", a.scale ? "저울" : ""]
      .filter(Boolean)
      .join("·");
  }

  function checkinTitle(place, a, companion) {
    const head = [place, "가격", "예약방법"];
    if (a.longMin) head.push(`${a.longMin}분 코스`);
    const tail = [];
    if (a.airportFree) tail.push("공항 무료 샌딩");
    tail.push(a.lastDay ? `${companion.short} 여행 마지막 날 후기` : `${companion.short} 여행 후기`);
    return `${head.join(" ")} | ${tail.join(" ")}`;
  }

  function valueTitle(place, a) {
    const head = [place, "가격", "예약방법"];
    if (a.airportFree) head.push("공항 무료샌딩");
    if (a.totalPct) head.push(`${a.totalPct}% 할인`);
    head.push("후기");
    return head.join(" ");
  }

  function priceItems(a, totalLabel) {
    const items = [];
    items.push(
      a.money.length ? `이용 금액 · ${a.money.join(", ")}` : "정가 · [최신 가격 확인 필요]"
    );
    items.push(
      a.reservePct
        ? `예약 할인 · ${a.reservePct}%`
        : "예약 할인 · 예약 화면에서 조건 확인"
    );
    items.push(
      a.reviewPct
        ? `구글 리뷰 할인 · ${a.reviewPct}%`
        : "리뷰 할인 · 현장에서 조건 확인"
    );
    items.push(
      a.totalPct ? `적용 결과 · 총 ${a.totalPct}% 할인` : `적용 결과 · [최신 가격 확인 필요]`
    );
    if (a.airportFree) {
      items.push(`공항 픽업·샌딩 · 1회 무료 (${conditionText(a)})`);
    }
    const facility = facilityText(a);
    if (facility) items.push(`${facility} · 무료`);
    items.push(`${totalLabel} · 약 [금액 확인]`);
    return items;
  }

  function circledNumber(value) {
    return ["①", "②", "③", "④", "⑤", "⑥", "⑦", "⑧"][value - 1] || `${value})`;
  }

  function staySteps(a) {
    const steps = [];
    steps.push("접수 · 예약 이름과 예약 내역 보여 주기");
    if (a.luggage) steps.push("짐 보관 · 캐리어와 가방 맡기기");
    if (a.shower) steps.push("샤워 · 여분 옷으로 갈아입기");
    steps.push(`마사지 · ${courseText(a)} 받기`);
    if (a.scale) steps.push("저울 · 캐리어 무게 재기");
    steps.push(a.airportFree ? "샌딩 · 공항으로 출발" : "정리 · 짐 찾고 이동");
    return steps;
  }

  function buildCheckinBlocks(input) {
    const place = input.place;
    const companion = COMPANION[input.company] || COMPANION["커플"];
    const visitText = input.visit || "이번 여행";
    const platforms = input.platforms.length ? input.platforms : ["마이리얼트립"];
    const a = analyzeNotes(input.notes);
    const totalLabel = `${companionLabel(input)} 합계`;
    const facility = facilityText(a);
    const blocks = [];
    const push = (block) => blocks.push(block);
    let sectionNumber = 0;
    const section = (title) => push({ type: "h2", text: `${++sectionNumber}. ${title}` });

    push({ type: "title", text: checkinTitle(place, a, companion) });
    push({ type: "meta", text: `${place} · ${visitText} · ${companion.short}` });

    push({
      type: "p",
      text: `${place}는 ${visitText}, ${companion.with} 다녀온 곳이에요. 가격과 예약방법, 가는 방법, 현장 이용 순서까지 처음 가는 분이 이 글만 보고 그대로 따라갈 수 있게 정리했습니다.`,
    });
    push({ type: "p", text: `한 줄로 먼저 정리하면 ${benefitLine(a)}예요.` });
    push({
      type: "p",
      text: a.massageGood
        ? `여행 마지막 날, 공항으로 가는 시간이 애매해서 예약했는데 마사지가 끝나고 몸이 가벼운 채로 짐을 찾아 나오는 길이 참 좋았어요.`
        : `짐을 들고 다니지 않아도 되고, 마지막 날 남는 시간을 편하게 쓸 수 있었던 게 좋았습니다.`,
    });

    push({ type: "h2", text: `📍 ${place} 한눈에 보는 기본 정보` });
    const basic = [
      placeLine(input, place),
      input.placeHours ? `이용시간 · ${input.placeHours}` : "",
      `예약 · ${platforms.join(" / ")} 사전 예약`,
      `코스 · ${courseText(a)}${
        a.partyMin ? ` / ${a.partyMin}인 이상 예약 시 혜택` : ""
      }`,
      a.totalPct
        ? `가격 · ${a.money.length ? a.money.join(", ") : "[최신 가격 확인 필요]"} (총 ${a.totalPct}% 할인 적용)`
        : `가격 · ${a.money.length ? a.money.join(", ") : "[최신 가격 확인 필요]"}`,
      a.airportFree ? `공항 혜택 · ${conditionText(a)} 예약 시 픽업 또는 샌딩 1회 무료` : "",
      facility ? `편의 · ${facility.replace(/·/g, " / ")} 무료` : "",
      input.placeNote ? `특징 · ${input.placeNote}` : "",
      "준비물 · 수건, 여분 옷, 소액 현금",
    ].filter(Boolean);
    push({ type: "quote", text: basic.join("\n") });

    section(`${place} 가격과 할인 예약방법`);
    push({
      type: "p",
      text: `예약은 ${platforms.join(", ")}에서 했어요. 날짜를 고르고 ${courseText(a)}로 인원을 맞춘 다음 결제하면 끝입니다.${
        a.partyMin ? ` 인원은 ${a.partyMin}인 이상으로 잡아야 혜택이 붙습니다.` : ""
      }`,
    });
    push({
      type: "p",
      text:
        a.reservePct && a.reviewPct
          ? `할인은 두 번 들어갑니다. 예약할 때 ${a.reservePct}%가 빠지고, 현장에서 구글 리뷰를 남기면 ${a.reviewPct}%를 더 받아요. 그래서 총 ${a.totalPct}%가 됐습니다.`
          : a.totalPct
          ? `예약하면서 총 ${a.totalPct}% 할인을 받았어요.`
          : `예약 화면에 뜨는 할인 조건은 시즌마다 달라서, 결제 직전에 한 번 더 확인하는 게 좋아요.`,
    });
    push({
      type: "p",
      text: a.airportFree
        ? `공항 픽업이나 샌딩을 무료로 받으려면 ${conditionText(a)} 조건을 채워야 합니다. 저는 ${
            a.longMin ? `${a.longMin}분 코스 ` : ""
          }${a.partyMin ? `${a.partyMin}인 ` : ""}예약으로 조건을 맞췄어요.`
        : `무료 혜택 조건은 예약 전에 한 번 더 확인하세요. 같은 상품도 날짜에 따라 구성이 달라집니다.`,
    });
    push({
      type: "p",
      text: "예약 화면을 캡처해 두면 현장 접수할 때 확인이 빠릅니다.",
    });

    section("가는방법 — 무료 픽업과 공항 샌딩");
    push({
      type: "p",
      text: a.cityPickup
        ? `시내에서는 ${a.citySpot || "시내"}에서 무료 픽업이 되고, 숙소에서 바로 움직일 때는 택시가 편합니다.${
            a.airportFree ? " 마지막 날은 공항 샌딩까지 함께 붙여요." : ""
          }`
        : `택시나 호텔 픽업을 이용하면 편합니다. 픽업 가능 여부는 예약할 때 확인하세요.`,
    });
    push({
      type: "p",
      text:
        a.rideFrom && a.rideTo
          ? `저는 택시로 이동했는데 ${a.rideFrom}분 거리를 ${a.rideTo}분 만에 도착했어요.${
              a.oldCar ? " 차는 조금 오래된 편이었습니다." : ""
            }`
          : `이동 시간은 교통 상황에 따라 달라지니 비행기 시간은 넉넉하게 잡으세요.`,
    });
    push({
      type: "p",
      text: a.airportFree
        ? "마지막 날 공항 샌딩은 예약할 때 미리 요청해야 해요. 그날 데스크에서 차량 시간을 다시 확인하면 됩니다."
        : "마지막 날 이동은 체크아웃 시간과 함께 미리 정해 두면 편합니다.",
    });
    const goItems = [];
    if (a.cityPickup) goItems.push(`시내 픽업 · ${a.citySpot || "시내"}에서 무료`);
    if (a.rideFrom && a.rideTo) goItems.push(`택시 · ${a.rideFrom}분 거리를 ${a.rideTo}분에`);
    if (a.airportFree) goItems.push(`공항 샌딩 · 예약 시 요청, ${conditionText(a)} 조건`);
    if (!goItems.length) goItems.push("숙소 출발 · 비행기 시간보다 3시간 여유");
    push({ type: "list", items: goItems });

    section(`${courseText(a)} 가격과 혜택`);
    push({
      type: "p",
      text: `${courseText(a)} 기준으로 실제로 쓴 비용과 혜택만 적었어요. 금액은 시즌과 환율에 따라 달라서 예약 화면에서 확인하는 게 정확합니다.`,
    });
    push({ type: "list", items: priceItems(a, totalLabel) });

    section("현장 이용 순서 — 짐 보관부터 샌딩까지");
    push({
      type: "p",
      text: "도착하면 이름을 말하고 예약 내역을 보여 주세요. 그다음은 이 순서로 움직이면 됩니다.",
    });
    push({
      type: "list",
      items: staySteps(a).map((step, index) => `${circledNumber(index + 1)} ${step}`),
    });
    push({
      type: "p",
      text: a.scale
        ? "저울이 있어서 공항 가기 전에 캐리어 무게를 재볼 수 있었어요. 초과가 걱정될 때 꽤 유용합니다."
        : "정리하는 시간까지 넉넉하게 잡아 두면 마지막 날 일정이 밀리지 않습니다.",
    });

    section(`${companion.short} 여행에서 좋았던 순간`);
    push({
      type: "p",
      text: a.massageGood
        ? `${a.longMin ? `${a.longMin}분이 짧게 느껴질 만큼 ` : ""}마사지가 시원했어요.`
        : `현장에서 안내를 받으면 순서대로 이용할 수 있어요.`,
    });
    const goodItems = [];
    if (a.luggage) goodItems.push("짐을 맡아 주셔서 마지막 날에도 손이 가벼웠어요");
    if (a.rideTo) goodItems.push(`이동이 ${a.rideTo}분 만에 끝나서 시간이 넉넉했어요`);
    if (a.cityPickup) goodItems.push("시내에서 픽업을 받아 이동이 편했어요");
    if (a.kindStaff) goodItems.push("직원분들이 친절해서 처음 가도 편했어요");
    if (!goodItems.length) {
      goodItems.push(
        "예약한 시간에 맞춰 바로 들어갈 수 있었어요",
        "안내가 차분해서 처음 가도 어렵지 않았어요",
        "마지막 날 동선에 넣기 좋았어요"
      );
    }
    push({ type: "list", items: goodItems.slice(0, 4) });
    push({
      type: "p",
      text: "돌아와서 사진을 다시 보니 그날의 공기와 소리가 같이 떠오르더라고요. 다음에 온다면 같은 시간대에 조금 더 천천히 머물러 보고 싶습니다.",
    });

    section("사진 남기기 좋은 자리");
    push({
      type: "p",
      text: "마사지 중에는 사진을 찍기 어려우니, 끝나고 나오는 길에 한 장 남겨 두는 걸 추천해요. 짐을 맡긴 뒤라 손도 가벼워서 사진을 남기기 편합니다.",
    });

    section("실제로 아쉬웠던 점");
    push({
      type: "p",
      text: a.downsideSentence
        ? `${a.massageGood ? "마사지는 시원했지만, " : ""}${a.downsideSentence}`
        : "사람이 몰리는 시간대에는 대기가 길어질 수 있어요. 오전 첫 타임이나 미리 예약하는 쪽이 마음 편합니다.",
    });
    push({
      type: "p",
      text: "그래도 전체 일정에서 크게 불편했던 부분은 없었습니다.",
    });

    section("이런 분께 추천해요");
    const recos = [];
    if (a.lastDay) recos.push("여행 마지막 날, 공항 가기 전 시간이 남는 분");
    if (a.luggage || a.shower) recos.push("체크아웃 후 짐 보관과 샤워를 함께 해결하고 싶은 분");
    recos.push(`${companion.short} 여행에서 조용히 쉬고 싶은 분`);
    recos.push("가격과 예약 조건을 미리 알고 가고 싶은 분");
    push({ type: "list", items: recos.slice(0, 4) });

    push({ type: "h2", text: "❓ 자주 묻는 질문" });
    if (a.airportFree) {
      push({
        type: "p",
        text: `Q. 공항 샌딩은 어떻게 무료로 받나요?\nA. ${conditionText(a)} 예약하면 공항 픽업이나 샌딩을 1회 무료로 받을 수 있어요. 저는 마지막 날 이 조건으로 예약했습니다.`,
      });
    } else {
      push({
        type: "p",
        text: `Q. 예약은 어디서 하나요?\nA. ${platforms.join(", ")}에서 날짜와 코스를 고르면 됩니다. 같은 상품도 날짜에 따라 가격이 달라서 두 곳은 비교해 보세요.`,
      });
    }
    push({
      type: "p",
      text: "Q. 예약 없이 가도 되나요?\nA. 예약 손님 우선이라 미리 예약하는 편이 안전해요. 무료 픽업과 샌딩도 예약 기준입니다.",
    });
    push({
      type: "p",
      text: a.luggage
        ? `Q. 짐은 어디에 맡기나요?\nA. ${a.citySpot || "시내"}에서 픽업할 때 함께 맡길 수 있었어요. 샤워도 가능해서 공항 가기 전에 정리하기 좋았습니다.`
        : "Q. 짐은 어디에 맡기나요?\nA. 짐 보관 가능 여부는 예약 전에 한 번 확인해 두세요.",
    });
    push({
      type: "p",
      text: `Q. 얼마나 머물면 좋을까요?\nA. ${
        a.longMin
          ? `${courseText(a)}에 씻고 정리하는 시간까지 더해 두 시간 반 정도를 잡으면 여유롭습니다.`
          : "마사지 시간에 씻고 정리하는 시간까지 더해 여유 있게 잡으세요."
      }`,
    });

    push({ type: "h2", text: "🔗 예약 링크" });
    push({
      type: "p",
      text: "예약할 때는 아래 플랫폼에서 날짜별 가격을 비교해 보세요. 같은 상품도 날짜에 따라 차이가 꽤 납니다.",
    });
    push({ type: "list", items: platforms.map((platform) => `${platform} · [제휴 링크 붙여넣기]`) });
    push({ type: "p", text: "이 글은 제휴 링크를 포함하고 있으며, 예약 시 일정액의 수수료를 받을 수 있습니다." });
    push({ type: "divider" });
    push({ type: "copy", text: "글·사진 © 체크인제이" });

    return blocks;
  }

  function buildValueBlocks(input) {
    const place = input.place;
    const companion = COMPANION[input.company] || COMPANION["커플"];
    const visitText = input.visit || "이번 여행";
    const platforms = input.platforms.length ? input.platforms : ["마이리얼트립"];
    const a = analyzeNotes(input.notes);
    const totalLabel = `${companionLabel(input)} 합계`;
    const facility = facilityText(a);
    const blocks = [];
    const push = (block) => blocks.push(block);
    let sectionNumber = 0;
    const section = (title) => push({ type: "h2", text: `${++sectionNumber}. ${title}` });

    push({ type: "title", text: valueTitle(place, a) });
    push({ type: "meta", text: `${place} · ${visitText} · ${companion.short}` });

    push({
      type: "p",
      text: `결론부터 말하면 ${place}는 ${benefitLine(a)}예요.${
        a.lastDay ? " 여행 마지막 날 동선에 넣으면 공항 이동까지 한 번에 정리됩니다." : ""
      }`,
    });
    push({
      type: "p",
      text: `${a.lastDay ? "여행 마지막 날" : visitText}, ${companion.with} 다녀왔고 예약부터 공항 이동까지 실제 순서대로 적었습니다. 처음 가는 분은 그대로 따라 하면 됩니다.`,
    });

    const summaryLines = [];
    if (input.placeAddress) summaryLines.push(`위치 · ${input.placeAddress}`);
    if (input.placeHours) summaryLines.push(`이용시간 · ${input.placeHours}`);
    summaryLines.push(`코스 · ${a.longMin ? `${a.longMin}분` : "기본"}${a.partyMin ? ` / ${a.partyMin}인 이상` : ""}`);
    if (a.discountChip) summaryLines.push(`할인 · ${a.discountChip}`);
    if (a.airportFree) summaryLines.push(`공항 · ${conditionText(a)} 예약 시 픽업·샌딩 1회 무료`);
    if (a.cityPickup) summaryLines.push(`시내 픽업 · ${a.citySpot || "시내"}에서 무료`);
    if (facility) summaryLines.push(`편의 · ${facility.replace(/·/g, " / ")} 무료`);
    if (a.rideFrom && a.rideTo) {
      summaryLines.push(`이동 · ${a.rideFrom}분 거리를 ${a.rideTo}분에`);
    }
    summaryLines.push(
      `아쉬운 점 · ${
        a.downsideSentence ? "마사지 중 직원이 자리를 비움" : "몰리는 시간대 대기"
      }`
    );
    push({ type: "h2", text: "한눈에 보는 요약" });
    push({ type: "quote", text: summaryLines.map((line) => `· ${line}`).join("\n") });

    section(`${place} 가격과 할인 예약방법`);
    push({
      type: "p",
      text: `예약은 ${platforms.join(", ")}에서 합니다. 날짜를 고르고 ${courseText(a)}로 인원을 맞춘 뒤 결제하면 끝이에요.${
        a.partyMin ? ` 인원은 ${a.partyMin}인 이상이어야 혜택이 붙습니다.` : ""
      }`,
    });
    push({
      type: "p",
      text:
        a.reservePct && a.reviewPct
          ? `할인은 두 단계입니다. 예약할 때 ${a.reservePct}%, 현장에서 구글 리뷰를 남기면 ${a.reviewPct}%가 더 빠져서 총 ${a.totalPct}%가 됩니다.`
          : a.totalPct
          ? `예약 단계에서 총 ${a.totalPct}% 할인을 받았어요.`
          : `할인율은 시즌마다 달라집니다. 결제 직전에 예약 화면에서 확인하세요.`,
    });
    push({
      type: "p",
      text: `가격은 시즌과 환율에 따라 다르니, 제가 확인한 항목만 정리했습니다. 모르는 금액은 [최신 가격 확인 필요]로 두었어요.`,
    });
    push({ type: "list", items: priceItems(a, totalLabel) });

    section("가는방법 및 무료 픽업·샌딩 이용법");
    push({
      type: "p",
      text: a.cityPickup
        ? `시내에서는 ${a.citySpot || "시내"}에서 무료 픽업이 됩니다. 짐이 있으면 차에 함께 실어 두고 그대로 스파로 가면 돼요.`
        : `시내 픽업이 되는지 예약 전에 확인하세요. 안 되면 택시가 가장 간단합니다.`,
    });
    push({
      type: "p",
      text:
        a.rideFrom && a.rideTo
          ? `택시로는 ${a.rideFrom}분 거리를 ${a.rideTo}분 만에 도착했어요.${
              a.oldCar ? " 차는 조금 오래된 편이었습니다." : ""
            }`
          : `이동 시간은 교통 상황에 따라 달라지니 비행기 시간은 넉넉하게 잡으세요.`,
    });
    const goCheck = [];
    if (a.airportFree) goCheck.push("□ 예약할 때 공항 픽업 또는 샌딩 요청하기");
    goCheck.push(`□ ${conditionText(a)} 조건 맞추기`);
    if (a.cityPickup) goCheck.push(`□ 시내 픽업 지점 확인 (${a.citySpot || "숙소 근처"})`);
    goCheck.push("□ 비행기 시간보다 2시간 이상 여유 두기");
    push({ type: "list", items: goCheck });

    section(`${courseText(a)} 가격과 혜택`);
    push({
      type: "p",
      text: `${courseText(a)} 기준으로 실제로 쓴 혜택만 적었습니다. 아래 항목 중 빠진 게 있으면 예약 화면에서 조건을 다시 보세요.`,
    });
    const benefitItems = [`코스 · ${courseText(a)}`];
    if (a.airportFree) benefitItems.push(`공항 픽업·샌딩 · 1회 무료 (${conditionText(a)})`);
    if (facility) benefitItems.push(`${facility.replace(/·/g, " / ")} · 무료`);
    if (a.discountChip) benefitItems.push(`할인 · ${a.discountChip}`);
    benefitItems.push(`결제 · ${a.money.length ? a.money.join(", ") : "[금액 확인]"}`);
    push({ type: "list", items: benefitItems });

    section("현장 이용 순서 체크리스트");
    push({
      type: "p",
      text: "도착하면 이 순서대로 움직이면 됩니다. 접수할 때 예약 화면을 보여 주세요.",
    });
    push({
      type: "list",
      items: staySteps(a).map((step) => `□ ${step}`),
    });
    push({
      type: "p",
      text: a.scale
        ? "저울이 있어서 공항 가기 전에 캐리어 무게를 잴 수 있었어요. 초과 수수료가 걱정되면 마지막에 꼭 재보세요."
        : "정리 시간까지 20분 정도 여유를 두면 마지막 날 일정이 밀리지 않습니다.",
    });

    section("실제로 아쉬웠던 점");
    push({
      type: "p",
      text: a.downsideSentence
        ? `${a.massageGood ? "마사지 자체는 시원했어요. 다만 " : ""}${a.downsideSentence} ${
            a.longMin ? `${a.longMin}분 내내 집중된 관리를 기대한다면 참고하세요.` : ""
          }`
        : "사람이 몰리는 시간대에는 대기가 길어질 수 있어요. 오전 첫 타임이나 예약 시간을 앞당기는 쪽이 마음 편합니다.",
    });

    section("가성비 총정리");
    push({
      type: "p",
      text: `${companion.short} 기준으로 실제 들어간 항목만 정리했습니다. 정확한 금액은 예약 화면에서 날짜별로 비교해 보세요.`,
    });
    const costItems = [];
    if (a.discountChip) costItems.push(`할인 · ${a.discountChip}`);
    costItems.push(
      a.money.length ? `이용 금액 · ${a.money.join(", ")}` : "이용 금액 · [최신 가격 확인 필요]"
    );
    if (a.airportFree) {
      costItems.push(`공항 픽업/샌딩 · 1회 무료 (${conditionText(a)})`);
    }
    if (facility) costItems.push(`${facility} · 무료`);
    costItems.push(`${totalLabel} · 약 [금액 확인]`);
    push({ type: "list", items: costItems });
    push({
      type: "p",
      text: "무료 혜택은 예약 조건을 채워야 적용되니, 결제 전에 조건과 인원을 한 번 더 확인하세요.",
    });

    push({ type: "h2", text: "❓ 자주 묻는 질문" });
    if (a.longMin || a.partyMin) {
      push({
        type: "p",
        text: `Q. ${a.longMin ? `${a.longMin}분 미만이면 ` : "조건이 안 되면 "}공항 샌딩은 못 받나요?\nA. 무료 조건이 ${
          a.longMin ? `${a.longMin}분 이상 ` : ""
        }${a.partyMin ? `${a.partyMin}인 예약` : "예약"}이라, 짧은 코스는 예약 전에 별도로 확인해야 해요.`,
      });
    } else {
      push({
        type: "p",
        text: "Q. 예약은 미리 해야 하나요?\nA. 현장 예약도 되지만 원하는 시간이 막힐 수 있어요. 하루 전에는 예약하는 편이 안전합니다.",
      });
    }
    if (a.discountChip) {
      push({
        type: "p",
        text: `Q. 할인은 중복으로 받을 수 있나요?\nA. 예약 할인과 구글 리뷰 할인을 합쳐 ${
          a.totalPct ? `총 ${a.totalPct}%를 ` : ""
        }받았어요. 시점에 따라 조건이 다를 수 있으니 예약 화면에서 확인하세요.`,
      });
    }
    push({
      type: "p",
      text: `Q. 짐은 어디에 맡기나요?\nA. ${
        a.luggage
          ? `${a.citySpot || "시내"}에서 픽업할 때 함께 맡길 수 있어요. 샤워도 가능합니다.`
          : "짐 보관 가능 여부는 예약 전에 확인해 두세요."
      }`,
    });
    push({
      type: "p",
      text: `Q. 공항까지 얼마나 걸리나요?\nA. ${
        a.rideFrom && a.rideTo
          ? `${a.rideFrom}분 거리를 ${a.rideTo}분 만에 도착했어요. 교통 상황에 따라 달라질 수 있습니다.`
          : "이동 시간은 교통 상황에 따라 달라지니 비행기 시간은 넉넉하게 잡으세요."
      }`,
    });

    push({ type: "h2", text: "🔗 예약 링크" });
    push({
      type: "p",
      text: "같은 상품도 날짜에 따라 가격이 꽤 다릅니다. 아래 플랫폼에서 비교해 보세요.",
    });
    push({ type: "list", items: platforms.map((platform) => `${platform} · [제휴 링크 붙여넣기]`) });
    push({ type: "p", text: "이 글은 제휴 링크를 포함하고 있으며, 예약 시 일정액의 수수료를 받을 수 있습니다." });
    push({ type: "divider" });
    push({ type: "copy", text: "글·사진 © 체크인제이" });

    return blocks;
  }

  function buildDemoBlocks(input) {
    return input.style === "value" ? buildValueBlocks(input) : buildCheckinBlocks(input);
  }

  /* ============================================================
     6. AI prompt + API call
     ============================================================ */

  function memoNumberTokens(text) {
    const source = safeText(text);
    if (!source) return [];
    const found =
      source.match(/\d{1,3}(?:,\d{3})*\s*(?:%|퍼센트|분|시간|인|명|동|원|달러|엔|바트|회|개)/g) || [];
    const tokens = [];
    found.forEach((token) => {
      const value = token.replace(/\s+/g, "");
      if (!tokens.includes(value)) tokens.push(value);
    });
    return tokens.slice(0, 20);
  }

  function buildPrompt(input, options = {}) {
    const isValue = input.style === "value";
    const photoCount = Math.max(0, Number(options.photoCount) || 0);
    const place = safeText(input.place) || "이 장소";
    const company = safeText(input.company) || "동행";
    const address = cleanAreaText(input.placeAddress, place);
    const coordsText = input.coords.length
      ? input.coords
          .map(
            (coord) =>
              `${coord.label || "이름 미확인"} (${coord.lat.toFixed(4)}, ${coord.lon.toFixed(4)})`
          )
          .join(" / ")
      : "없음 (사진 GPS 미확인)";

    const seoGuide = [
      "[네이버 SEO·GEO 기본기 — 두 스타일 공통 필수]",
      "- 제목: 검색자가 네이버 검색창에 실제로 입력할 키워드 조합을 제목 앞부분에 둡니다. '장소 + 가격 + 예약방법 + 가는방법(픽업·샌딩) + 구체적 숫자·혜택 + 후기' 순서로 붙입니다. 예) `나트랑 라임스파 가격 예약방법 공항 무료샌딩 40% 할인 후기`, `나트랑 라임스파 가격 예약방법 90분 코스 | 공항 무료 샌딩 부부 여행 후기`. '다녀왔어요', '좋았던 것들' 같은 감성·주관 제목은 금지합니다.",
      "- 도입부: 첫 2~3문장 안에 메인 키워드(장소명)와 핵심 결론·혜택을 넣습니다(두괄식). 예) '나트랑 라임스파는 90분 코스로 2인 이상 예약하면 공항 샌딩이 1회 무료인 곳이에요.' 첫 문장에 장소명이 반드시 들어가야 합니다.",
      "- 소제목: 번호 + 검색 키워드형(필요하면 질문형). `## 1. " +
        place +
        " 가격과 할인 예약방법`, `## 2. 가는방법 및 무료 픽업·샌딩 이용법`, `## 3. 90분 코스 가격과 혜택`, `## 4. 현장 이용 순서`, `## 5. 실제로 아쉬웠던 점`, `## 6. 가성비 총정리`. 대괄호 빈칸 대신 실제 장소명을 그대로 씁니다.",
      "- 절차 순서 고정: (1) 예약방법·할인(사전할인·리뷰할인 조건) → (2) 가는방법(픽업·택시·소요시간) → (3) 코스·가격·혜택 → (4) 현장 이용 순서(접수·짐 보관·샤워·저울 등) → (5) 아쉬운 점 → (6) Q&A. 처음 가는 사람이 이 글만 보고 그대로 따라갈 수 있어야 합니다.",
      "- 한 문단은 2~3줄 이내로 짧게 끊고, 문단 사이는 한 줄 띄웁니다(모바일 가독성).",
      "- 분량은 공백 제외 1,500자 이상. 정보가 모자라면 예약 조건·이용 순서·준비물·주의할 점을 더 구체적으로 씁니다.",
      "- 글 말미에 '## ❓ 자주 묻는 질문'으로 Q&A 3~4개. 예약 조건, 할인 중복 여부, 짐 보관, 공항까지 소요 시간 중에서 고릅니다.",
      "- AI가 쓴 티 금지: '또한', '따라서', '결론적으로', '~라는 점에서' 같은 상투적 연결어와 '완벽한', '최고의', '놓치지 마세요' 같은 과도한 수식어를 쓰지 않습니다. 여행 메모 원문을 그대로 나열·복붙하지 않습니다.",
      "- 사용자 메모의 숫자·퍼센트·조건·아쉬운 점은 하나도 빠뜨리지 말고 1인칭 실경험 문장으로 녹입니다. 예) '예약 20%에 구글 리뷰 20%를 더해 총 40%를 아꼈어요.', '90분 거리를 30분 만에 도착했어요.'",
    ];

    const styleGuide = isValue
      ? [
          "[글 스타일 B — 가성비 꿀팁형]",
          "- 제목: '장소 + 가격 + 예약방법 + 공항 무료샌딩 + 할인 숫자 + 후기'를 띄어쓰기로 압축한 키워드 나열형. 예) `나트랑 라임스파 가격 예약방법 공항 무료샌딩 40% 할인 후기`",
          "- 구성: 두괄식 결론 → '## 한눈에 보는 요약' 인용 박스 → 위 공통 절차 순서 4~6개 섹션 → Q&A 4개.",
          "- 요약 박스는 '· 항목 · 내용' 형태로 할인, 공항 혜택, 시내 픽업, 편의시설, 이동 시간, 아쉬운 점을 한 줄씩 정리합니다.",
          "- 가격은 '정가 / 예약 할인 / 리뷰 할인 / 실제 결제'를 목록으로 비교하고, 확인하지 못한 금액은 '[최신 가격 확인 필요]'로 둡니다.",
          "- 가는방법과 현장 이용 순서는 '□' 체크리스트로 적어 그대로 따라 할 수 있게 합니다.",
          "- 감성 묘사는 최소화하고 숫자·조건·시간·동선 위주로 짧게 씁니다.",
        ]
      : [
          "[글 스타일 A — 체크인제이 정보+감성형]",
          "- 제목: 검색 키워드를 앞부분에 두되, 끝에 동행·코스 장면을 한 조각 붙입니다. 예) `나트랑 라임스파 가격 예약방법 90분 코스 | 공항 무료 샌딩 부부 여행 후기`",
          "- 구성: 위 공통 절차 순서를 그대로 지키고, '현장 이용 순서' 뒤에 '## 5. " +
            company +
            " 여행에서 좋았던 순간', '## 6. 사진 남기기 좋은 자리'를 넣어 경험·분위기·동행 에피소드 비중을 높입니다.",
          "- 소제목은 번호 + 이모지 한 개(📍 ✨ 📷 🚗 💰 ⚠️ ❓)까지 허용합니다. 감성 문구를 붙여도 검색 키워드는 유지합니다.",
          "- 목록은 3~4개까지만 쓰고 나머지는 문장으로 풉니다. 담백한 구어체 1인칭으로, 그날의 장면과 함께 간 사람과의 대화를 한두 문장 넣습니다.",
          "- 그래도 가격·예약 조건·이용 순서 정보는 B만큼 구체적으로 넣습니다(감성만 있는 글 금지).",
        ];

    const memoList = (input.notes || "")
      .split(/\n+/)
      .map((line) => line.replace(/^[\s\-•·*]+/, "").trim())
      .filter(Boolean);
    const memoTokens = memoNumberTokens(input.notes);

    // 8장까지는 기존처럼 6장 안팎, 그보다 많으면 올린 장수의 60% 안팎을 본문에 배치합니다.
    const photoPlaceCount = Math.min(
      photoCount,
      Math.max(6, Math.round(photoCount * 0.6))
    );

    const photoGuide = photoCount
      ? [
          "[사진 분석 — 매우 중요]",
          `- 이 요청에는 [사진 1]부터 [사진 ${photoCount}]까지 ${photoCount}장이 함께 전송됩니다. 각 사진을 순서대로 보고 무엇이 찍혔는지 파악하세요. (외관·간판, 메뉴판·가격표, 내부 공간, 음식·시설, 풍경 등)`,
          "- 사진에서 읽은 정보(메뉴명·가격·코스·시설·안내문)는 본문에 자연스럽게 반영합니다. 사진에서 확인되지 않은 내용은 지어내지 않습니다.",
          "- 본문 문단과 문단 사이, 또는 소제목 바로 아래에 사진 마커를 독립된 한 줄로 넣습니다: `[[PHOTO:1|짧은 캡션]]`",
          `- 사진 번호는 1~${photoCount}만 씁니다. 각 번호는 한 번만 쓰고, ${photoPlaceCount}장 안팎을 글 흐름에 맞게 나눠 배치합니다.`,
          "- 마커를 문단 안에 넣지 말고, 마지막에 사진을 몰아 넣지도 마세요. '사진 1', '[사진]', '[📷]' 같은 다른 표기는 쓰지 않습니다.",
          "- 캡션은 사진에 실제로 보이는 것만 10자 안팎으로 씁니다. 예) `[[PHOTO:1|매장 외관]]`, `[[PHOTO:2|가격표]]`",
        ]
      : [
          "[사진]",
          "- 이번 요청에는 사진이 없습니다. `[[PHOTO:n]]` 마커를 쓰지 마세요.",
        ];

    const searchGuide = [
      "[구글 검색 — 글을 쓰기 전에 먼저 확인]",
      `- 구글 검색으로 '${place}'의 최신 영업시간, 정확한 위치 특징, 대표 메뉴·코스와 가격대를 먼저 확인한 뒤 글을 쓰세요.`,
      "- 검색으로 확인한 최신 영업시간·가격·위치 정보는 본문에 적극 반영합니다.",
      "- 검색으로도 확인되지 않은 항목만 `[최신 정보 확인 필요]`로 남기고, 절대 지어내지 않습니다.",
      "- 검색 결과와 사용자 메모가 다르면 사용자 메모(실제 경험)를 우선하고, 최신 정보는 확인한 내용으로 덧붙입니다.",
    ];

    const rules = [
      "[규칙]",
      "1. 담백한 구어체 1인칭. '최고', '인생샷', '강력추천' 같은 광고 문구는 쓰지 않습니다.",
      "2. 여행 메모는 절대 그대로 나열하거나 복붙하지 않습니다. '다녀와서 메모해 둔 것', '메모 정리' 같은 메모 섹션을 만들지 마세요.",
      "3. [가장 중요 · 메모 보존] 메모는 참고 자료가 아니라, 본문에 반드시 들어가야 하는 '사실 목록'입니다. 아래 순서대로 처리하세요.",
      "   ① 메모를 한 줄씩 끊어 읽고, 각 줄에서 숫자·퍼센트, 조건(코스 시간·인원), 무료 혜택(픽업·샌딩·짐 보관·샤워·저울), 이동 시간, 금액, 불편했던 점을 표시합니다.",
      `   ② 표시한 항목을 본문의 해당 자리에 1인칭 문장으로 넣습니다. 할인·예약 조건 → '${place} 가격과 할인 예약방법', 픽업·택시·이동 → '가는방법', 짐·샤워·저울 → '현장 이용 순서', 불편함 → '실제로 아쉬웠던 점'.`,
      "   ③ 다 쓰고 나서 메모의 숫자·퍼센트·고유 단어가 본문에 남아 있는지 하나씩 대조합니다. 하나라도 빠졌으면 그 섹션에 문장을 더해 다시 출력하세요.",
      "4. 숫자·퍼센트·고유 단어는 요약하지 말고 값과 단어를 그대로 씁니다. 예) '20%', '40%', '30분', '저울'. '적당히 할인받았다', '금방 도착했다'처럼 숫자를 뭉뚱그리는 표현은 금지입니다. 퍼센트는 합계 계산도 맞춰 보세요.",
      "5. [허위 후기 금지] 메모에 없는 음식·음료·차·간식·직원의 말·대기 시간·인테리어·날씨·구체적 체험 장면을 지어내지 않습니다. '로비에 앉아 시원한 차 한 잔을 마시던', '직원이 웃으며 말했다' 같은 문장은 메모에 근거가 없으면 쓰지 마세요. 메모에 없는 감상은 '좋았어요', '편했어요' 정도의 짧은 표현까지만 허용합니다.",
      "6. 메모에 없는 가격·영업시간·시설은 단정하지 말고 '[최신 정보 확인 필요]'로 표시합니다.",
      "7. 두 스타일은 제목·도입부·소제목·문단 구성·말투가 확연히 달라야 합니다. 위 스타일 지시를 그대로 따르세요.",
      "8. 소제목은 '## '로 시작하고, 목록은 '- ', 인용 박스는 '> '로 표시합니다. 목차는 앱이 자동으로 만들므로 본문에 목차를 직접 쓰지 마세요.",
      "9. 제휴 링크가 들어갈 자리는 '[제휴 링크 붙여넣기]'로 표시합니다.",
      "10. 첫 줄은 '제목: '으로 시작하고, 마지막 본문 줄은 '글·사진 © 체크인제이'입니다.",
      "11. 본문이 끝나면 '---TAGS---' 한 줄을 넣고, 그 아래에 태그 30개를 쉼표로 구분해 한 줄로 씁니다.",
      "12. 이모지·특수문자는 과하지 않게 씁니다. 한 문단은 1~2문장으로 짧게 끊고, 문단 사이는 빈 줄 하나를 두어 모바일에서 넉넉히 띄웁니다.",
      "13. 분량은 공백 제외 1,500자 이상(스타일 A는 1,800자 안팎까지 허용). 짧으면 절차·조건·수치를 더 구체적으로 씁니다.",
      "14. Q&A는 반드시 'Q. 질문' 다음 줄 'A. 답변' 형태로 3~4개 넣습니다.",
      "15. [자가 점검] 다 쓰고 나서 아래 메모 항목이 본문에 모두 들어갔는지 하나씩 확인하고, 빠진 항목은 해당 섹션에 문장으로 추가한 뒤 최종본을 출력하세요.",
      ...memoList.map((line, index) => `  메모 ${index + 1}: ${line}`),
      `16. [빈칸 금지] 대괄호로 감싼 채 채우지 않은 표시(대괄호 안에 '장소'나 '동행'이라고만 적힌 것)를 소제목·본문·Q&A에 남기지 않습니다. 장소 자리에는 예외 없이 실제 장소명 '${place}', 동행 자리에는 '${company}'를 그대로 씁니다.`,
      `17. [주소·제3자 상호 금지] '주소'는 시·구·국가 같은 큰 위치 정보로만 참고합니다. 사용자가 입력한 장소명과 무관한 다른 가게·업체·주변 POI 이름(근처 과일가게·카페·식당 이름 등)은 본문·소제목·Q&A 어디에도 언급하지 마세요. 위치는 '${place}' 또는 '나트랑 시내'처럼 큰 단위로만 말합니다.`,
    ];

    const returnLines = [
      "당신은 한국 여행 블로그 '체크인제이' 스타일로 글을 쓰는 작가입니다. 네이버 검색 상위노출을 노리는 여행 정보성 후기를 씁니다.",
      "아래 조건으로 네이버 블로그에 바로 붙여넣을 수 있는 여행 글을 써 주세요.",
      "",
      "[입력]",
      `- 장소: ${place}`,
      `- 주소(큰 위치만 참고): ${address || "미확인"}`,
      `- 영업시간(확인된 경우): ${input.placeHours || "미확인"}`,
      `- 방문 시기: ${input.visit || "미정"}`,
      `- 동행: ${company}`,
      `- 사진에서 확인된 위치: ${coordsText}`,
      `- 글 스타일: ${isValue ? "가성비 꿀팁형" : "체크인제이 정보+감성형"}`,
      `- 제휴 플랫폼: ${input.platforms.length ? input.platforms.join(", ") : "없음"}`,
      `- 여행 메모(실제 경험, 본문에 자연스럽게 녹여 쓸 것): ${input.notes || "없음"}`,
      "",
      ...seoGuide,
      "",
      ...photoGuide,
      "",
      ...searchGuide,
      "",
      ...styleGuide,
      "",
      ...rules,
    ];

    if (memoTokens.length) {
      returnLines.push(
        "",
        "[메모에 나온 숫자·고유 단어 — 본문에 하나도 빠짐없이 등장해야 합니다]",
        ...memoTokens.map((token) => `- ${token}`)
      );
    }

    return returnLines.join("\n");
  }

  /* AI가 프롬프트 예시의 대괄호 빈칸을 그대로 베낀 경우 실제 값으로 바꿉니다. */
  function sanitizeAiText(rawText, input = {}) {
    let text = String(rawText == null ? "" : rawText);
    const place = safeText(input.place);
    const company = safeText(input.company);
    if (place) {
      text = text
        .replace(/\[\s*장소\s*(?:명|이름)?\s*\]/g, place)
        .replace(/[｛{]\s*장소\s*(?:명|이름)?\s*[｝}]/g, place)
        .replace(/\[\s*(?:PLACE|Place|place)\s*\]/g, place);
    }
    if (company) {
      text = text.replace(/\[\s*동행(?:자)?\s*\]/g, company);
    }
    return text;
  }

  function extractAiBlocks(rawText) {
    let text = rawText.replace(/\r/g, "").trim();
    let tags = [];
    const tagSplit = text.split(/---\s*TAGS\s*---/i);
    if (tagSplit.length > 1) {
      text = tagSplit[0].trim();
      tags = tagSplit[1]
        .split(/[,\n]/)
        .map((tag) => tag.replace(/^#/, "").replace(/^\d+[.)]\s*/, "").replace(/^[-*•·]\s*/, "").trim())
        .filter(Boolean);
    }

    const PHOTO_MARKER = /\[\[\s*(?:PHOTO|photo|Photo|사진)\s*[:：]?\s*(\d+)\s*(?:\|\s*([^\]]*?))?\s*\]\]/g;
    // 문단 안에 섞여 나온 마커도 독립된 한 줄로 만들어 파싱하기 쉽게 합니다.
    text = text.replace(PHOTO_MARKER, (match, n, caption) => {
      const cap = safeText(caption).replace(/\s+/g, " ").slice(0, 40);
      return `\n[[PHOTO:${n}${cap ? `|${cap}` : ""}]]\n`;
    });

    const lines = text.split("\n");
    let title = "";
    const bodyStart = [];
    lines.forEach((line) => {
      if (!title && /^#\s+\S/.test(line)) {
        title = line.replace(/^#+\s*/, "").replace(/\*\*/g, "").trim();
        return;
      }
      const titleMatch = line.match(/^제목\s*[:：]\s*(.+)$/);
      if (!title && titleMatch) {
        title = titleMatch[1].trim();
      } else if (!title && safeText(line) && !line.startsWith("#")) {
        title = line.replace(/^#+\s*/, "").replace(/\*\*/g, "").trim();
      } else {
        bodyStart.push(line);
      }
    });

    const blocks = [{ type: "title", text: title || "여행 후기" }];
    let paragraph = [];
    let quote = [];
    let list = [];

    const flush = () => {
      if (paragraph.length) {
        blocks.push({ type: "p", text: paragraph.join("\n").trim() });
        paragraph = [];
      }
      if (quote.length) {
        blocks.push({ type: "quote", text: quote.join("\n").trim() });
        quote = [];
      }
      if (list.length) {
        blocks.push({ type: "list", items: list.slice() });
        list = [];
      }
    };

    bodyStart.forEach((line) => {
      const clean = line.replace(/^\*\*(.+)\*\*$/, "$1");
      const trimmed = clean.trim();

      if (!trimmed) {
        flush();
        return;
      }
      const photoMatch = trimmed.match(/^\[\[\s*PHOTO\s*[:：]?\s*(\d+)\s*(?:\|\s*([^\]]*?))?\s*\]\]$/i);
      if (photoMatch) {
        flush();
        blocks.push({
          type: "photo",
          n: Number(photoMatch[1]),
          caption: safeText(photoMatch[2]).replace(/\s+/g, " ").slice(0, 40),
        });
        return;
      }
      if (/^#{1,6}\s/.test(trimmed)) {
        flush();
        blocks.push({
          type: "h2",
          text: trimmed.replace(/^#{1,6}\s*/, "").replace(/\*\*/g, "").trim(),
        });
        return;
      }
      if (trimmed.startsWith(">")) {
        if (paragraph.length) flush();
        quote.push(trimmed.replace(/^>\s?/, ""));
        return;
      }
      if (/^[-*•·]\s/.test(trimmed)) {
        if (paragraph.length) flush();
        list.push(trimmed.replace(/^[-*•·]\s*/, "").replace(/\*\*/g, ""));
        return;
      }
      if (/^글\s*[·ㆍ]\s*사진/.test(trimmed)) {
        flush();
        blocks.push({ type: "divider" });
        blocks.push({ type: "copy", text: trimmed });
        return;
      }
      if (/^[-*•·]+$/.test(trimmed)) return;
      if (/^[`~\s]+$/.test(trimmed)) return;
      if (quote.length || list.length) flush();
      // 문단의 굵은 글씨(**...**)는 살려 두고, 인라인 코드 기호만 지웁니다.
      paragraph.push(clean.replace(/`/g, ""));
    });
    flush();

    return { blocks, tags };
  }

  /* --- Gemini: 최신 Flash-Lite를 먼저, 막히면 다음 모델로 자동 재시도 ---
     무료 티어 한도는 모델마다 따로입니다(3.5/3.1 Flash-Lite 하루 500회, Flash 하루 20회).
     그래서 한 모델이 한도에 막히면 다음 모델로 넘어갑니다. */

  const GEMINI_MODEL_CHAIN = [
    "gemini-3.5-flash-lite",
    "gemini-3.8-flash",
    "gemini-3.6-flash",
    "gemini-3.1-flash-lite",
    "gemini-3-flash",
    "gemini-2.5-flash",
  ];
  const LS_GEMINI_MODEL = "tw_gemini_model_v1";
  const LS_GROUNDING_BLOCK = "tw_grounding_block_until";

  // 무료 티어에서는 구글 검색 그라운딩이 열려 있지 않아 429가 납니다.
  // 한 번 확인되면 잠시 검색 도구 없이 불러, 매번 한 번씩 실패하며 한도를 쓰는 일을 줄입니다.
  let groundingQuotaUntil = Number(localStorage.getItem(LS_GROUNDING_BLOCK)) || 0;

  function groundingSearchReady() {
    return Date.now() >= groundingQuotaUntil;
  }

  function geminiRetryDelayMs(error) {
    if (!error) return 0;
    if (error.retryDelayMs) return error.retryDelayMs;
    const match = String(error.message || "").match(/retry in ([\d.]+)\s*s/i);
    if (match) return Math.round(parseFloat(match[1]) * 1000);
    return 0;
  }

  function isGeminiQuotaError(error) {
    if (!error) return false;
    if (error.status === 429) return true;
    return /RESOURCE_EXHAUSTED|exceeded your current quota|quota|rate.?limit/i.test(
      `${error.message || ""} ${error.reason || ""}`
    );
  }

  function noteGroundingQuota(error) {
    // 분당 한도일 수도 있어 너무 길게 잠그지 않습니다(기본 30분, 최대 1시간).
    const wait = geminiRetryDelayMs(error);
    const ms = Math.max(10 * 60 * 1000, Math.min(60 * 60 * 1000, wait || 30 * 60 * 1000));
    groundingQuotaUntil = Date.now() + ms;
    try {
      localStorage.setItem(LS_GROUNDING_BLOCK, String(groundingQuotaUntil));
    } catch (e) {}
  }

  function prettyGeminiModel(model) {
    const name = safeText(model).replace(/^models\//, "");
    const match = name.match(/gemini-([\d.]+)-(flash-lite|flash|pro)/i);
    if (!match) return "Gemini AI";
    const kind = match[2].toLowerCase();
    const label = kind === "flash-lite" ? "Flash-Lite" : kind.charAt(0).toUpperCase() + kind.slice(1);
    return `Gemini ${match[1]} ${label}`;
  }

  function geminiEndpoint(model, key) {
    return (
      `https://generativelanguage.googleapis.com/v1beta/models/${encodeURIComponent(model)}` +
      `:generateContent?key=${encodeURIComponent(key)}`
    );
  }

  function geminiGenerationConfig(model, options = {}) {
    const config = { maxOutputTokens: 8192 };
    if (options.minimal) return config; // 모델이 설정을 거부할 때 쓰는 최소 구성
    if (/^gemini-3/i.test(model)) {
      // 3 계열 Flash-Lite는 temperature를 무시하고 thinking 설정은 기본값(최소)을 씁니다.
      return config;
    }
    // 2.5 계열은 생각(thinking) 토큰이 본문 분량을 잡아먹을 수 있어 기본으로 끕니다.
    config.temperature = 0.85;
    if (!options.noThinkingConfig) config.thinkingConfig = { thinkingBudget: 0 };
    return config;
  }

  function geminiParts(prompt, photos) {
    const parts = [{ text: prompt }];
    (photos || []).slice(0, MAX_AI_PHOTOS).forEach((photo, index) => {
      const data = typeof photo === "string" ? photo : photo && photo.data;
      if (!data) return;
      const n = (photo && photo.index) || index + 1;
      parts.push({ text: `[사진 ${n}]` });
      parts.push({ inlineData: { mimeType: "image/jpeg", data } });
    });
    return parts;
  }

  async function geminiRequest(model, prompt, key, options = {}) {
    const payload = {
      contents: [{ role: "user", parts: geminiParts(prompt, options.photos) }],
      generationConfig: geminiGenerationConfig(model, options),
    };
    // 글을 쓰기 전에 구글 검색으로 최신 정보를 확인하도록 검색 도구를 켭니다.
    if (options.googleSearch) payload.tools = [{ google_search: {} }];

    const response = await fetch(geminiEndpoint(model, key), {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(payload),
    });

    const data = await response.json().catch(() => ({}));
    if (!response.ok) {
      const message = (data.error && data.error.message) || `HTTP ${response.status}`;
      if (
        response.status === 400 &&
        !options.minimal &&
        /thinking|temperature|top_?k|top_?p|penalt|unsupported/i.test(message)
      ) {
        return geminiRequest(model, prompt, key, { ...options, minimal: true });
      }
      const error = new Error(`${message} (HTTP ${response.status})`);
      error.status = response.status;
      error.model = model;
      error.reason = (data.error && data.error.status) || "";
      const details = (data.error && data.error.details) || [];
      details.forEach((detail) => {
        if (!detail || !/RetryInfo/i.test(String(detail["@type"] || ""))) return;
        const seconds = parseFloat(String(detail.retryDelay || "").replace(/[^\d.]/g, ""));
        if (seconds > 0) error.retryDelayMs = Math.round(seconds * 1000);
      });
      throw error;
    }

    if (data.promptFeedback && data.promptFeedback.blockReason) {
      throw new Error(`요청이 안전 정책으로 차단됐어요. (${data.promptFeedback.blockReason})`);
    }

    const candidate = (data.candidates || [])[0];
    if (!candidate) {
      throw new Error("AI가 빈 응답을 보냈어요. (candidates 없음)");
    }

    const parts = (candidate.content && candidate.content.parts) || [];
    const text = parts
      .filter((part) => !part.thought)
      .map((part) => part.text || "")
      .join("")
      .trim();

    if (!text) {
      throw new Error(
        `AI 응답이 비어 있어요. (finishReason: ${candidate.finishReason || "unknown"})`
      );
    }
    if (candidate.finishReason === "MAX_TOKENS") {
      throw new Error("AI 응답이 길이 제한에서 잘렸어요. 다시 시도해 주세요. (finishReason: MAX_TOKENS)");
    }
    return {
      text,
      model,
      searched: Boolean(options.googleSearch),
      grounding: Boolean(candidate.groundingMetadata),
    };
  }

  async function geminiGenerate(model, prompt, key, options = {}) {
    try {
      return await geminiRequest(model, prompt, key, options);
    } catch (error) {
      // 검색 도구를 거부하거나(400) 검색 그라운딩 한도를 넘으면(429),
      // 같은 모델에서 검색 없이 한 번 더 시도해 글 생성이 멈추지 않게 합니다.
      const canRetry =
        options.googleSearch && error && (error.status === 400 || error.status === 429);
      if (!canRetry) throw error;
      try {
        const result = await geminiRequest(model, prompt, key, {
          ...options,
          googleSearch: false,
        });
        result.searchSkipped = true;
        // 검색 때문에 429가 난 거라면, 다음부터는 검색을 빼고 바로 부릅니다.
        if (error.status === 429) noteGroundingQuota(error);
        return result;
      } catch (fallbackError) {
        // 검색을 빼고도 막혔으면 이 오류가 진짜 원인입니다.
        fallbackError.searchFallbackTried = true;
        fallbackError.searchStatus = error.status;
        fallbackError.searchQuota = error.status === 429;
        throw fallbackError;
      }
    }
  }

  function isMissingGeminiModel(error) {
    if (!error) return false;
    if (error.status === 404) return true;
    return /no longer available|not found|does not exist|not supported|unsupported model|deprecated|no longer supported/i.test(
      `${error.message || ""} ${error.reason || ""}`
    ) || /NOT_FOUND/i.test(error.reason || "");
  }

  function isGeminiKeyError(error) {
    if (!error) return false;
    if (error.status === 401 || error.status === 403) return true;
    return /API key|API_KEY|permission|unauthenticated|permission_denied/i.test(
      `${error.message || ""} ${error.reason || ""}`
    );
  }

  function geminiModelRank(name) {
    const match = name.match(/(\d+(?:\.\d+)?)/);
    let rank = match ? parseFloat(match[1]) : 0;
    if (/flash-lite/.test(name)) rank += 0.05;
    if (/preview|exp|experimental/.test(name)) rank -= 1;
    return rank;
  }

  async function listGeminiFlashModels(key) {
    const response = await fetch(
      `https://generativelanguage.googleapis.com/v1beta/models?pageSize=200&key=${encodeURIComponent(key)}`
    );
    if (!response.ok) return [];
    const data = await response.json().catch(() => ({}));
    const models = Array.isArray(data.models) ? data.models : [];
    return models
      .filter((model) => (model.supportedGenerationMethods || []).includes("generateContent"))
      .map((model) => safeText(model.name).replace(/^models\//, ""))
      .filter((name) => /flash/i.test(name))
      .filter((name) => !/(image|tts|audio|live|embedding|transcribe|nano|omni|genie|veo)/i.test(name))
      .sort((a, b) => geminiModelRank(b) - geminiModelRank(a))
      .slice(0, 3);
  }

  async function callGemini(prompt, key, options = {}) {
    const cached = safeText(localStorage.getItem(LS_GEMINI_MODEL));
    const order = [];
    if (cached) order.push(cached);
    GEMINI_MODEL_CHAIN.forEach((model) => {
      if (!order.includes(model)) order.push(model);
    });

    const photoCount = (options.photos || []).length;
    // 최근에 검색 그라운딩이 한도에 막혔다면, 이번에는 검색 없이 바로 부릅니다.
    const skipSearch = Boolean(options.googleSearch) && !groundingSearchReady();
    const callOptions = skipSearch ? { ...options, googleSearch: false } : options;

    let lastError = null;
    let modelProblem = false;
    let quotaError = null;
    let quotaHits = 0;

    const throwQuota = (error) => {
      const detail = String((error && error.message) || "HTTP 429").replace(
        /(\s*\(HTTP \d+\)\s*)+$/,
        ""
      );
      const howTo =
        photoCount >= 3
          ? "1분 정도 기다렸다가 다시 누르거나, 사진 수를 줄여서 시도해 주세요."
          : "1분 정도 기다렸다가 다시 눌러 주세요.";
      const quota = new Error(
        `구글 무료 API 요청 한도를 잠시 넘었어요. ${howTo} (마지막 응답: ${detail})`
      );
      quota.status = 429;
      quota.reason = "RESOURCE_EXHAUSTED";
      quota.photoCount = photoCount;
      quota.searchSkipped = skipSearch || Boolean(error && error.searchFallbackTried);
      quota.retryDelayMs = geminiRetryDelayMs(error);
      throw quota;
    };

    for (const model of order) {
      try {
        const result = await geminiGenerate(model, prompt, key, callOptions);
        if (model !== cached) localStorage.setItem(LS_GEMINI_MODEL, model);
        if (skipSearch) result.searchSkipped = true;
        return result;
      } catch (error) {
        lastError = error;
        if (isGeminiKeyError(error)) throw error;
        if (isGeminiQuotaError(error)) {
          // 모델마다 무료 한도가 따로라 다음 모델은 통할 수 있습니다.
          // 다만 두 모델에서 연속 429가 나면 더 두드리지 않고 한도 초과로 안내합니다.
          if (!quotaError) quotaError = error;
          quotaHits += 1;
          if (quotaHits >= 2) break;
          continue;
        }
        if (isMissingGeminiModel(error)) {
          modelProblem = true;
          continue;
        }
        if (error.status >= 500 && error.status < 600) continue;
        throw error;
      }
    }

    // 앞선 모델이 404였더라도 마지막 응답이 429라면 "모델을 찾지 못했어요"가 아니라
    // 한도 초과로 정확히 안내합니다. 429 뒤에는 모델 목록 조회도 하지 않습니다.
    if (quotaError) throwQuota(quotaError);

    // 마지막 수단: 모델 목록에서 generateContent를 지원하는 Flash 계열을 찾아 호출
    const discovered = await listGeminiFlashModels(key).catch(() => []);
    for (const model of discovered) {
      if (order.includes(model)) continue;
      try {
        const result = await geminiGenerate(model, prompt, key, callOptions);
        localStorage.setItem(LS_GEMINI_MODEL, model);
        if (skipSearch) result.searchSkipped = true;
        return result;
      } catch (error) {
        lastError = error;
        if (isGeminiKeyError(error)) throw error;
        if (isGeminiQuotaError(error)) {
          quotaError = error;
          break;
        }
      }
    }
    if (quotaError) throwQuota(quotaError);

    if (modelProblem) {
      throw new Error(
        "Gemini 모델을 찾지 못했어요. 잠시 후 다시 시도하거나 설정에서 키를 다시 저장해 주세요. " +
          `(마지막 응답: ${String((lastError && lastError.message) || "")})`
      );
    }
    throw lastError || new Error("AI 호출에 실패했어요.");
  }

  async function callOpenai(prompt, key, options = {}) {
    const photos = (options.photos || []).slice(0, MAX_AI_PHOTOS);
    const userContent = photos.length
      ? [
          { type: "text", text: prompt },
          ...photos.map((photo) => ({
            type: "image_url",
            image_url: {
              url: `data:image/jpeg;base64,${typeof photo === "string" ? photo : photo.data}`,
              detail: "low",
            },
          })),
        ]
      : prompt;

    const response = await fetch("https://api.openai.com/v1/chat/completions", {
      method: "POST",
      headers: {
        "Content-Type": "application/json",
        Authorization: `Bearer ${key}`,
      },
      body: JSON.stringify({
        model: "gpt-4o-mini",
        temperature: 0.85,
        messages: [
          {
            role: "system",
            content:
              "한국어 여행 블로그 작가. 요청한 형식(제목·소제목·[[PHOTO:n|캡션]]·---TAGS---)을 정확히 지킨다.",
          },
          { role: "user", content: userContent },
        ],
      }),
    });
    if (!response.ok) {
      const detail = await response.json().catch(() => ({}));
      const message =
        (detail.error && detail.error.message) || `HTTP ${response.status}`;
      // 이미지 입력을 거부하는 모델/키면 글만이라도 만들도록 한 번 재시도합니다.
      if (response.status === 400 && photos.length && /image|vision|content/i.test(message)) {
        return callOpenai(prompt, key, { ...options, photos: [] });
      }
      throw new Error(`${message} (HTTP ${response.status})`);
    }
    const data = await response.json().catch(() => ({}));
    const choice = (data.choices || [])[0];
    const text = (choice && choice.message && choice.message.content) || "";
    if (!text.trim()) {
      throw new Error(
        `AI 응답이 비어 있어요. (finishReason: ${(choice && choice.finish_reason) || "unknown"})`
      );
    }
    if (choice && choice.finish_reason === "length") {
      throw new Error("AI 응답이 길이 제한에서 잘렸어요. 다시 시도해 주세요. (finishReason: length)");
    }
    return text.trim();
  }

  /* ============================================================
     7. Rendering
     ============================================================ */

  const resultMeta = $("#resultMeta");
  const emptyState = $("#emptyState");
  const tabsEl = $("#tabs");
  const resultFoot = $("#resultFoot");
  const postView = $("#postView");
  const tagWrap = $("#tagWrap");
  const promptBox = $("#promptBox");
  const linkList = $("#linkList");
  const tagTabNum = $("#tagTabNum");
  const photoMarkToggle = $("#photoMarkToggle");
  const photoCountNote = $("#photoCountNote");

  /* ---------- v5: 리빙제이 서식 블록 정리 ---------- */

  const TOC_SKIP = /예약\s*링크|제휴\s*링크/;

  function stripBold(text) {
    return String(text == null ? "" : text).replace(/\*\*/g, "").replace(/`/g, "");
  }

  function pointLabel(n) {
    return String(Number(n) || 0).padStart(2, "0");
  }

  function cleanHeadingText(text) {
    const value = safeText(text)
      .replace(/^#{1,6}\s*/, "")
      .replace(/^POINT\s*\d+\s*[·:.\-]?\s*/i, "")
      .replace(/^\d+\s*[.)]\s*/, "")
      .replace(
        /^[\u{1F000}-\u{1FAFF}\u{2600}-\u{27BF}\u{2B00}-\u{2BFF}\u{FE0F}\u{2190}-\u{21FF}\s]+/u,
        ""
      )
      .replace(/\*\*/g, "")
      .trim();
    return value || safeText(text).replace(/\*\*/g, "");
  }

  // 긴 문장은 가운데 가까운 쉼표에서 두 덩이로 나눠 모바일 줄 수를 줄입니다.
  function splitLongSentence(sentence, max = 85) {
    const text = safeText(sentence);
    if (text.length <= max) return [text];
    const commas = [];
    const re = /,\s+/g;
    let match = re.exec(text);
    while (match) {
      commas.push(match.index);
      match = re.exec(text);
    }
    if (!commas.length) return [text];
    const target = text.length / 2;
    const cut = commas.reduce(
      (best, index) => (Math.abs(index - target) < Math.abs(best - target) ? index : best),
      commas[0]
    );
    if (cut < 25 || text.length - cut < 25) return [text];
    return [text.slice(0, cut + 1).trim(), text.slice(cut + 2).trim()];
  }

  // 긴 문단을 1~2문장 단위로 잘라 모바일 가독성을 맞춥니다.
  function splitLongParagraphs(blocks) {
    const out = [];
    blocks.forEach((block) => {
      if (block.type !== "p") {
        out.push(block);
        return;
      }
      const text = String(block.text || "");
      const short = stripBold(text).length < 70;
      const hasBreak = /\n/.test(text);
      const isQa = /(^|\n)\s*Q\./.test(text) || /^\s*A\./.test(text);
      const isNumbered = /^[①-⑳]/.test(text);
      if (short || hasBreak || isQa || isNumbered) {
        out.push(block);
        return;
      }

      const sentences = text.match(/[^.!?。]+[.!?。]+["'”’)]?|[^.!?。]+$/g) || [text];
      let buffer = "";
      const flush = () => {
        const value = safeText(buffer);
        if (value) out.push({ type: "p", text: value });
        buffer = "";
      };
      sentences.forEach((sentence) => {
        splitLongSentence(sentence).forEach((pieceRaw) => {
          const piece = safeText(pieceRaw);
          if (!piece) return;
          const next = buffer ? `${buffer} ${piece}` : piece;
          const sentenceCount = (next.match(/[.!?。]/g) || []).length;
          if (buffer && (sentenceCount > 2 || stripBold(next).length > 88)) {
            flush();
            buffer = piece;
          } else {
            buffer = next;
          }
        });
      });
      flush();
    });
    return out;
  }

  function assignPoints(blocks) {
    let n = 0;
    const toc = [];
    blocks.forEach((block) => {
      if (block.type !== "h2") return;
      n += 1;
      block.point = n;
      block.text = cleanHeadingText(block.text);
      if (!TOC_SKIP.test(block.text)) toc.push({ n, title: block.text });
    });
    return { blocks, toc };
  }

  function withToc(blocks, toc) {
    const cleaned = blocks.filter((block) => block.type !== "toc");
    if (!toc.length) return cleaned;
    const at = cleaned.findIndex((block) => block.type === "h2");
    if (at < 0) return cleaned;
    const out = cleaned.slice();
    out.splice(at, 0, { type: "toc", items: toc }, { type: "divider" });
    return out;
  }

  function withSectionDividers(blocks) {
    const out = [];
    blocks.forEach((block) => {
      if (block.type === "h2") {
        const prev = out[out.length - 1];
        if (prev && prev.type !== "divider") out.push({ type: "divider" });
      }
      out.push(block);
    });
    return out;
  }

  function ensurePhotoBlocks(blocks, photoCount) {
    const limit = Math.min(Math.max(0, photoCount), MAX_AI_PHOTOS);
    const valid = blocks.filter((block) => {
      if (block.type !== "photo") return true;
      const n = Number(block.n);
      return limit > 0 && n >= 1 && n <= limit;
    });
    if (!limit) return valid;
    if (valid.some((block) => block.type === "photo")) return valid;

    // AI가 마커를 하나도 넣지 않았거나 데모 모드면 소제목 아래에 사진을 나눠 넣습니다.
    const out = [];
    let used = 0;
    valid.forEach((block) => {
      out.push(block);
      if (block.type !== "h2" || used >= limit) return;
      if (TOC_SKIP.test(block.text) || /자주\s*묻는/.test(block.text)) return;
      used += 1;
      out.push({ type: "photo", n: used, caption: "" });
    });
    return out;
  }

  function ensureSignature(blocks) {
    if (blocks.some((block) => block.type === "copy")) return blocks;
    const out = blocks.slice();
    const last = out[out.length - 1];
    if (last && last.type !== "divider") out.push({ type: "divider" });
    out.push({ type: "copy", text: "글·사진 © 체크인제이" });
    return out;
  }

  function finalizeBlocks(rawBlocks, photoCount = 0) {
    let blocks = (rawBlocks || []).filter((block) => {
      if (!block || !block.type) return false;
      if (block.type === "p" && !safeText(block.text)) return false;
      if (block.type === "h2" && !safeText(block.text)) return false;
      if (block.type === "list" && !(block.items || []).length) return false;
      return true;
    });
    blocks = splitLongParagraphs(blocks);
    const assigned = assignPoints(blocks);
    blocks = withToc(assigned.blocks, assigned.toc);
    blocks = withSectionDividers(blocks);
    blocks = ensurePhotoBlocks(blocks, photoCount);
    blocks = ensureSignature(blocks);
    return blocks;
  }

  function blocksToText(blocks, options = {}) {
    const showPhoto = options.photoPlaceholders !== false;
    return (blocks || [])
      .map((block) => {
        switch (block.type) {
          case "title":
          case "meta":
          case "p":
          case "quote":
          case "copy":
            return stripBold(block.text);
          case "h2":
            return block.point ? `POINT ${pointLabel(block.point)} · ${stripBold(block.text)}` : stripBold(block.text);
          case "toc":
            return [
              "📋 목차",
              ...block.items.map((item) => `${pointLabel(item.n)}. ${stripBold(item.title)}`),
            ].join("\n");
          case "list":
            return block.items.map((item) => `· ${stripBold(item)}`).join("\n");
          case "photo":
            return showPhoto
              ? `[📷 사진 ${block.n} 넣을 자리]${block.caption ? ` · ${stripBold(block.caption)}` : ""}`
              : "";
          case "divider":
            return "────────────────";
          default:
            return stripBold(block.text || "");
        }
      })
      .filter((line, index, all) => !(line === "" && all[index - 1] === ""))
      .join("\n\n")
      .replace(/\n{3,}/g, "\n\n")
      .trim();
  }

  function appendRichText(node, text) {
    const source = String(text == null ? "" : text);
    source.split(/(\*\*[^*]+\*\*)/g).forEach((part) => {
      if (!part) return;
      if (/^\*\*[^*]+\*\*$/.test(part)) {
        const strong = document.createElement("strong");
        strong.textContent = part.slice(2, -2);
        node.appendChild(strong);
      } else {
        node.appendChild(document.createTextNode(part));
      }
    });
  }

  function photoUrlFor(n) {
    const photo = state.photos[Number(n) - 1];
    return photo ? photo.url : "";
  }

  function renderPost(blocks) {
    postView.innerHTML = "";
    const fragment = document.createDocumentFragment();

    blocks.forEach((block) => {
      switch (block.type) {
        case "title": {
          const node = document.createElement("div");
          node.className = "p-title";
          node.textContent = block.text;
          fragment.appendChild(node);
          break;
        }
        case "meta": {
          const node = document.createElement("div");
          node.className = "p-meta";
          node.textContent = block.text;
          fragment.appendChild(node);
          break;
        }
        case "h2": {
          const wrap = document.createElement("div");
          wrap.className = "p-point";
          if (block.point) wrap.dataset.point = pointLabel(block.point);
          const label = document.createElement("span");
          label.className = "p-point-label";
          label.textContent = `POINT ${pointLabel(block.point)}`;
          const heading = document.createElement("h3");
          appendRichText(heading, block.text);
          const line = document.createElement("span");
          line.className = "p-point-line";
          line.textContent = "─────";
          wrap.append(label, heading, line);
          fragment.appendChild(wrap);
          break;
        }
        case "toc": {
          const box = document.createElement("div");
          box.className = "p-toc";
          const title = document.createElement("p");
          title.className = "p-toc-title";
          title.textContent = "📋 목차";
          const list = document.createElement("ol");
          block.items.forEach((item) => {
            const li = document.createElement("li");
            const num = document.createElement("span");
            num.className = "p-toc-num";
            num.textContent = pointLabel(item.n);
            const text = document.createElement("span");
            text.textContent = stripBold(item.title);
            li.append(num, text);
            list.appendChild(li);
          });
          box.append(title, list);
          fragment.appendChild(box);
          break;
        }
        case "p": {
          const node = document.createElement("p");
          appendRichText(node, block.text);
          fragment.appendChild(node);
          break;
        }
        case "quote": {
          const node = document.createElement("blockquote");
          appendRichText(node, block.text);
          fragment.appendChild(node);
          break;
        }
        case "list": {
          const list = document.createElement("ul");
          block.items.forEach((item) => {
            const li = document.createElement("li");
            appendRichText(li, item);
            list.appendChild(li);
          });
          fragment.appendChild(list);
          break;
        }
        case "photo": {
          const figure = document.createElement("figure");
          figure.className = "p-figure";
          figure.dataset.photo = String(block.n);
          const url = photoUrlFor(block.n);
          if (url) {
            const img = document.createElement("img");
            img.src = url;
            img.alt = block.caption || `사진 ${block.n}`;
            img.loading = "lazy";
            figure.appendChild(img);
          } else {
            const empty = document.createElement("div");
            empty.className = "p-figure-empty";
            empty.textContent = `사진 ${block.n}을 찾지 못했어요`;
            figure.appendChild(empty);
          }
          const caption = document.createElement("figcaption");
          caption.textContent = block.caption || `사진 ${block.n}`;
          figure.appendChild(caption);
          fragment.appendChild(figure);
          break;
        }
        case "copy": {
          const node = document.createElement("p");
          node.className = "p-copy";
          node.textContent = block.text;
          fragment.appendChild(node);
          break;
        }
        case "divider": {
          const line = document.createElement("hr");
          line.className = "p-divider";
          fragment.appendChild(line);
          break;
        }
        default:
          break;
      }
    });

    postView.appendChild(fragment);
  }

  /* ---------- v5: 서식 포함 복사 (text/html + text/plain) ---------- */

  function escapeHtml(value) {
    return String(value == null ? "" : value)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function inlineHtml(text) {
    return escapeHtml(text)
      .replace(/\*\*([^*]+)\*\*/g, '<strong style="font-weight:700;">$1</strong>')
      .replace(/\n/g, "<br>");
  }

  function postToHtml(blocks, options = {}) {
    const showPhoto = options.photoPlaceholders !== false;
    const html = [];
    html.push(
      '<div style="font-family:\'Apple SD Gothic Neo\',\'Malgun Gothic\',sans-serif;font-size:15px;line-height:1.95;color:#333;letter-spacing:-0.01em;word-break:keep-all;">'
    );
    (blocks || []).forEach((block) => {
      switch (block.type) {
        case "title":
          html.push(
            `<p style="margin:0 0 8px;font-size:22px;font-weight:700;line-height:1.45;color:#17181a;">${inlineHtml(
              stripBold(block.text)
            )}</p>`
          );
          break;
        case "meta":
          html.push(
            `<p style="margin:0 0 22px;font-size:12px;color:#9a968c;">${inlineHtml(block.text)}</p>`
          );
          break;
        case "p":
          html.push(`<p style="margin:0 0 18px;">${inlineHtml(block.text)}</p>`);
          break;
        case "h2":
          html.push(
            '<blockquote style="margin:30px 0 18px;padding:2px 0 2px 14px;border-left:4px solid #0f6b52;">'
          );
          html.push(
            `<p style="margin:0;font-size:11px;font-weight:700;letter-spacing:2px;color:#0f6b52;">POINT ${pointLabel(
              block.point
            )}</p>`
          );
          html.push(
            `<p style="margin:3px 0 0;font-size:18px;font-weight:700;line-height:1.5;color:#17181a;">${inlineHtml(
              block.text
            )}</p>`
          );
          html.push(
            '<p style="margin:6px 0 0;color:#c3bdb0;font-size:12px;letter-spacing:1px;">─────</p>'
          );
          html.push("</blockquote>");
          break;
        case "toc":
          html.push(
            '<blockquote style="margin:6px 0 24px;padding:16px 18px;border:1px solid #e5e0d4;border-radius:10px;background:#faf8f2;">'
          );
          html.push(
            '<p style="margin:0 0 8px;font-size:13px;font-weight:700;color:#0f6b52;">📋 목차</p>'
          );
          block.items.forEach((item) => {
            html.push(
              `<p style="margin:0;font-size:13.5px;line-height:1.9;color:#4a4a44;">${pointLabel(
                item.n
              )}. ${inlineHtml(stripBold(item.title))}</p>`
            );
          });
          html.push("</blockquote>");
          break;
        case "quote":
          html.push(
            `<blockquote style="margin:6px 0 20px;padding:14px 16px;border-left:3px solid #bfd8cf;background:#f7f8f5;border-radius:0 8px 8px 0;font-size:14px;line-height:1.85;color:#43443f;">${inlineHtml(
              block.text
            )}</blockquote>`
          );
          break;
        case "list":
          block.items.forEach((item) => {
            html.push(
              `<p style="margin:0 0 4px;padding-left:2px;">· ${inlineHtml(item)}</p>`
            );
          });
          html.push('<p style="margin:0 0 6px;"></p>');
          break;
        case "photo":
          if (!showPhoto) break;
          html.push(
            `<p style="margin:22px 0;padding:16px 12px;text-align:center;background:#f6f4ef;border:1px dashed #d9d3c5;border-radius:8px;font-size:13px;color:#8a8578;">📷 사진 ${
              block.n
            } 넣을 자리${
              block.caption
                ? `<br><span style="font-size:12px;color:#a8a294;">${inlineHtml(
                    stripBold(block.caption)
                  )}</span>`
                : ""
            }</p>`
          );
          break;
        case "divider":
          html.push(
            '<p style="margin:28px 0;text-align:center;color:#d2ccbe;font-size:12px;letter-spacing:2px;">────────────────</p>'
          );
          break;
        case "copy":
          html.push(
            `<p style="margin:26px 0 0;text-align:center;font-size:12px;color:#9a968c;">${inlineHtml(
              block.text
            )}</p>`
          );
          break;
        default:
          break;
      }
    });
    html.push("</div>");
    return html.join("");
  }

  function renderTags(tags) {
    tagWrap.innerHTML = "";
    tags.forEach((tag) => {
      const node = document.createElement("span");
      node.className = "tag";
      node.textContent = `#${tag}`;
      tagWrap.appendChild(node);
    });
    tagTabNum.textContent = String(tags.length);
  }

  function buildSearchLinks(place) {
    const q = encodeURIComponent(place);
    const links = [
      {
        platform: "네이버",
        desc: "최신 후기·가격",
        url: `https://search.naver.com/search.naver?query=${encodeURIComponent(place + " 후기 가격")}`,
      },
      {
        platform: "네이버 지도",
        desc: "위치·영업시간",
        url: `https://map.naver.com/p/search/${q}`,
      },
      {
        platform: "구글 지도",
        desc: "사진·리뷰",
        url: `https://www.google.com/maps/search/?api=1&query=${q}`,
      },
    ];

    ["마이리얼트립", "클룩", "아고다"].forEach((platform) => {
      const hosts = {
        마이리얼트립: `https://www.myrealtrip.com/offers?q=${q}`,
        클룩: `https://www.klook.com/ko/search/?query=${q}`,
        아고다: `https://www.agoda.com/ko-kr/search?query=${q}`,
      };
      links.push({
        platform,
        desc: "예약·가격 비교",
        url: hosts[platform],
      });
    });

    return links;
  }

  function renderLinks(place) {
    linkList.innerHTML = "";
    buildSearchLinks(place).forEach((link) => {
      const anchor = document.createElement("a");
      anchor.className = "link-item";
      anchor.href = link.url;
      anchor.target = "_blank";
      anchor.rel = "noopener";

      const pin = document.createElementNS("http://www.w3.org/2000/svg", "svg");
      pin.setAttribute("width", "14");
      pin.setAttribute("height", "14");
      pin.setAttribute("viewBox", "0 0 24 24");
      pin.setAttribute("fill", "none");
      pin.setAttribute("stroke", "currentColor");
      pin.setAttribute("stroke-width", "1.8");
      pin.setAttribute("stroke-linecap", "round");
      pin.setAttribute("stroke-linejoin", "round");
      pin.innerHTML =
        '<path d="M12 21s7-5.6 7-11a7 7 0 1 0-14 0c0 5.4 7 11 7 11Z"/><circle cx="12" cy="10" r="2.4"/>';

      const name = document.createElement("span");
      name.className = "link-platform";
      name.textContent = link.platform;

      const desc = document.createElement("span");
      desc.className = "link-desc";
      desc.textContent = link.desc;

      anchor.append(pin, name, desc);
      linkList.appendChild(anchor);
    });
  }

  function showResult({ blocks, tags, prompt, place, searched = false }) {
    const photoCount = state.photos.length;
    const finalBlocks = finalizeBlocks(blocks, photoCount);
    state.blocks = finalBlocks;
    state.tags = tags;
    state.prompt = prompt;
    state.searched = Boolean(searched);
    state.postText = blocksToText(finalBlocks, {
      photoPlaceholders: !photoMarkToggle || photoMarkToggle.checked,
    });

    $("#demoNote").hidden = state.mode === "ai";
    renderPost(finalBlocks);
    renderTags(tags);
    promptBox.textContent = prompt;
    renderLinks(place);
    if (photoCountNote) {
      const placed = finalBlocks.filter((block) => block.type === "photo").length;
      photoCountNote.textContent = photoCount
        ? `올린 사진 ${Math.min(photoCount, MAX_AI_PHOTOS)}장 중 ${placed}장을 글에 배치했어요`
        : "올린 사진이 없어 사진 자리는 비어 있어요";
    }

    emptyState.hidden = true;
    tabsEl.hidden = false;
    resultFoot.hidden = false;
    $("#copyAllTop").disabled = false;
    $("#downloadBtn").disabled = false;

    state.generatedPlace = place;
    const searchTag = state.searched ? " · 🌐 구글 검색" : "";
    resultMeta.textContent = `${state.mode === "ai" ? "AI 초안" : "데모 초안"} · ${formatNow()} · ${state.postText.length.toLocaleString()}자${searchTag}`;
    resultMeta.title = `공백 포함 ${state.postText.length.toLocaleString()}자 · ${state.mode === "ai" ? "AI 모드" : "데모 모드"}${state.searched ? " · 구글 검색으로 최신 정보 확인" : ""}`;

    switchTab("post");
    postView.parentElement.parentElement.scrollTop = 0;

    // 만들어지면 결과가 보이도록 이동 (모바일은 아래, PC는 오른쪽 패널)
    const headerHeight = $(".site-header").offsetHeight || 64;
    const columnTop =
      $(".col-result").getBoundingClientRect().top + window.scrollY;
    const reduceMotion = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
    window.scrollTo({
      top: Math.max(0, columnTop - headerHeight - 16),
      behavior: reduceMotion ? "auto" : "smooth",
    });
  }

  function switchTab(tab) {
    $$(".tab").forEach((button) => {
      button.classList.toggle("is-on", button.dataset.tab === tab);
    });
    ["post", "tags", "prompt"].forEach((name) => {
      $(`#panel${name[0].toUpperCase()}${name.slice(1)}`).hidden = name !== tab;
    });
    // 복사 바는 글 탭에서만 (태그·프롬프트 탭은 자체 복사 버튼이 있음)
    if (state.blocks) resultFoot.hidden = tab !== "post";
    const body = $("#resultBody");
    if (body) body.scrollTop = 0;
  }

  $$(".tab").forEach((button) => {
    button.addEventListener("click", () => switchTab(button.dataset.tab));
  });

  /* ============================================================
     8. Generate / reset / copy / download
     ============================================================ */

  const generateBtn = $("#generateBtn");
  const generateLabel = $("#generateLabel");
  const modeNote = $("#modeNote");

  function setMode(mode) {
    state.mode = mode;
    $$(".seg-btn", $("#modeSeg")).forEach((button) => {
      const on = button.dataset.mode === mode;
      button.classList.toggle("is-on", on);
      button.setAttribute("aria-selected", String(on));
    });

    if (mode === "ai") {
      if (settings.hasKey()) {
        const searchOn = groundingSearchReady();
        modeNote.innerHTML = `현재 <b>${
          settings.provider === "openai"
            ? "OpenAI GPT-4o mini"
            : prettyGeminiModel(localStorage.getItem(LS_GEMINI_MODEL) || GEMINI_MODEL_CHAIN[0])
        }</b>로 글을 씁니다. ${
          searchOn
            ? "글을 쓰기 전 <b>구글 검색</b>으로 최신 영업시간·가격을 확인하고, 올린 사진도 함께 봅니다."
            : "<b>구글 검색</b>은 무료 한도 때문에 잠시 쉬고, 올린 사진과 함께 글을 씁니다."
        }`;
        generateLabel.textContent = "AI로 초안 만들기";
      } else {
        modeNote.innerHTML =
          '<span class="warn">API 키가 아직 없어요.</span> 오른쪽 위 설정에서 키를 넣거나, 데모 모드로 먼저 만들어 보세요.';
        generateLabel.textContent = "API 키 넣고 시작하기";
      }
    } else {
      modeNote.innerHTML = `${
        settings.hasKey()
          ? '<span class="warn">API 키가 연결돼 있어요.</span> 위에서 <b>AI 모드</b>를 고르면 실제 AI가 씁니다. '
          : ""
      }입력값과 사진을 반영한 <b>리빙제이 서식 샘플 초안</b>을 바로 만들어 드려요. 사진이 있으면 본문 사이에 배치하고, AI 복사용 프롬프트도 함께 나옵니다.`;
      generateLabel.textContent = "샘플 초안 만들기";
    }
  }

  const genError = $("#genError");

  function geminiErrorGuide(message, error) {
    const status = error && error.status;
    if (
      status === 401 ||
      status === 403 ||
      /API key|API_KEY|permission_denied|unauthenticated|자격/i.test(message)
    ) {
      return "API 키가 올바르지 않거나 권한이 없어요. 설정에서 키를 다시 확인해 주세요.";
    }
    if (status === 429 || /429|quota|RESOURCE_EXHAUSTED|요청 한도를|한도를 잠시/i.test(message)) {
      const photos = (error && error.photoCount) || 0;
      return photos >= 3
        ? "구글 무료 API 요청 한도를 잠시 넘었어요. 1분 정도 기다렸다가 다시 누르거나, 사진 수를 줄여서 시도해 주세요."
        : "구글 무료 API 요청 한도를 잠시 넘었어요. 1분 정도 기다렸다가 다시 눌러 주세요.";
    }
    if (/모델을 찾지 못|no longer available|not found|404/i.test(message)) {
      return "AI 모델을 찾지 못했어요. 잠시 후 다시 시도하거나, 설정에서 키를 다시 저장해 주세요.";
    }
    if (/Failed to fetch|NetworkError|Load failed/i.test(message)) {
      return "AI 서버에 연결하지 못했어요. 네트워크나 브라우저 확장 프로그램 차단일 수 있어요. 데모 모드는 정상 동작합니다.";
    }
    return "초안을 만들지 못했어요. 잠시 후 다시 시도해 주세요.";
  }

  function showGenError(guide, detail) {
    if (!genError) return;
    genError.innerHTML = "";
    const title = document.createElement("b");
    title.textContent = guide;
    const body = document.createElement("span");
    body.textContent = detail ? `AI가 보낸 응답: ${detail}` : "";
    genError.append(title, body);
    genError.hidden = false;
  }

  function hideGenError() {
    if (!genError) return;
    genError.hidden = true;
    genError.textContent = "";
  }

  $$(".seg-btn", $("#modeSeg")).forEach((button) => {
    button.addEventListener("click", () => setMode(button.dataset.mode));
  });

  function setBusy(busy) {
    generateBtn.disabled = busy;
    if (busy) {
      generateLabel.textContent = "만드는 중…";
    } else {
      setMode(state.mode);
    }
  }

  generateBtn.addEventListener("click", async () => {
    const input = readForm();
    if (!input.place) {
      placeInput.classList.add("is-invalid");
      placeInput.focus();
      toast("장소를 먼저 입력해 주세요");
      return;
    }
    if (!input.platforms.length) {
      input.platforms = ["마이리얼트립"];
    }

    if (state.mode === "ai" && !settings.hasKey()) {
      openSettings();
      return;
    }

    const photoCount = Math.min(state.photos.length, MAX_AI_PHOTOS);
    const prompt = buildPrompt(input, { photoCount });
    hideGenError();
    setBusy(true);

    try {
      if (state.mode === "ai") {
        const key = settings.key();
        let raw = "";
        let modelLabel = "";
        let searched = false;
        let searchSkipped = false;
        const aiPhotos = photoCount ? await photosForAi() : [];
        if (settings.provider === "openai") {
          raw = await callOpenai(prompt, key, { photos: aiPhotos });
          modelLabel = "OpenAI GPT-4o mini";
        } else {
          const generated = await callGemini(prompt, key, {
            photos: aiPhotos,
            googleSearch: true,
          });
          raw = generated.text;
          modelLabel = prettyGeminiModel(generated.model);
          searched = Boolean(generated.grounding);
          searchSkipped = Boolean(generated.searchSkipped);
        }
        const parsed = extractAiBlocks(sanitizeAiText(raw, input));
        if (parsed.blocks.length < 3) {
          throw new Error(
            `AI 응답에서 글 구조를 읽지 못했어요. 응답 앞부분: ${sanitizeAiText(raw, input)
              .slice(0, 120)
              .replace(/\s+/g, " ")}`
          );
        }
        const tags = parsed.tags.length
          ? Array.from(new Set(parsed.tags)).slice(0, 30)
          : [];
        const finalTags = tags.length >= 30 ? tags : mergeTags(tags, buildDemoTags(input));
        showResult({
          blocks: parsed.blocks,
          tags: finalTags,
          prompt,
          place: input.place,
          searched,
        });
        toast(
          `AI 초안을 만들었어요 · ${modelLabel}${
            searched ? " · 구글 검색 반영" : searchSkipped ? " · 구글 검색 없이" : ""
          }`
        );
      } else {
        await sleep(320); // brief pause so the button state is visible
        const blocks = buildDemoBlocks(input);
        const tags = buildDemoTags(input);
        showResult({ blocks, tags, prompt, place: input.place });
        toast(
          state.photos.length
            ? `샘플 초안을 만들었어요 · 사진 ${
                (state.blocks || []).filter((block) => block.type === "photo").length
              }장 배치`
            : "샘플 초안을 만들었어요"
        );
      }
    } catch (error) {
      const message = String((error && error.message) || error);
      const guide = geminiErrorGuide(message, error);
      toast(guide);
      showGenError(guide, message);
    } finally {
      setBusy(false);
    }
  });

  function mergeTags(first, second) {
    const merged = [];
    [...first, ...second].forEach((tag) => {
      const value = safeText(tag).replace(/^#/, "");
      if (value && !merged.includes(value)) merged.push(value);
    });
    return merged.slice(0, 30);
  }

  $("#resetBtn").addEventListener("click", () => {
    state.photos.forEach((photo) => URL.revokeObjectURL(photo.url));
    state.photos = [];
    state.locations = [];
    state.placeAutoFilled = false;
    state.placeAddress = "";
    state.placeHours = "";
    state.placeNote = "";
    state.blocks = null;
    state.tags = null;
    state.postText = "";
    state.searched = false;
    renderThumbs();
    locBlock.hidden = true;
    placeInput.value = "";
    showPlaceAddress();
    if (placeResults) {
      placeResults.hidden = true;
      placeResults.innerHTML = "";
    }
    hideGenError();
    setVisitValue(currentVisitValue());
    companySelect.value = "부부";
    notesInput.value = "";
    platformChips.forEach((chip) => {
      chip.checked = chip.value === "마이리얼트립";
      chip.closest(".chip").classList.toggle("is-checked", chip.checked);
    });
    $$(".style-card").forEach((card) => {
      const on = card.dataset.style === "checkin";
      card.classList.toggle("is-on", on);
      card.setAttribute("aria-checked", String(on));
    });
    state.style = "checkin";

    emptyState.hidden = false;
    tabsEl.hidden = true;
    resultFoot.hidden = true;
    $$(".tab-panel").forEach((panel) => {
      panel.hidden = true;
    });
    $$(".tab").forEach((tab) => tab.classList.remove("is-on"));
    $("#copyAllTop").disabled = true;
    $("#downloadBtn").disabled = true;
    resultMeta.textContent = "아직 만든 초안이 없어요";
    resultMeta.title = "";
    postView.innerHTML = "";
    tagWrap.innerHTML = "";
    promptBox.textContent = "";
    linkList.innerHTML = "";
    if (photoCountNote) photoCountNote.textContent = "";
    if (photoMarkToggle) photoMarkToggle.checked = true;
    toast("입력값을 비웠어요");
  });

  async function copyText(text, successMessage) {
    if (!text) {
      toast("복사할 내용이 없어요");
      return;
    }
    try {
      await navigator.clipboard.writeText(text);
      toast(successMessage);
    } catch (error) {
      const area = document.createElement("textarea");
      area.value = text;
      area.setAttribute("readonly", "");
      area.style.cssText = "position:fixed;left:-9999px;top:0;opacity:0";
      document.body.appendChild(area);
      area.select();
      try {
        document.execCommand("copy");
        toast(successMessage);
      } catch (fallbackError) {
        toast("복사가 막혔어요. 길게 눌러 직접 복사해 주세요");
      }
      area.remove();
    }
  }

  function tagsText() {
    return (state.tags || []).join(", ");
  }

  function currentPostText() {
    if (!state.blocks) return "";
    return blocksToText(state.blocks, {
      photoPlaceholders: !photoMarkToggle || photoMarkToggle.checked,
    });
  }

  // 클립보드에 text/html + text/plain을 같이 넣어 서식(목차·인용구·굵은 글씨·줄바꿈)을 살립니다.
  async function copyRich() {
    if (!state.blocks) {
      toast("복사할 내용이 없어요");
      return;
    }
    const show = !photoMarkToggle || photoMarkToggle.checked;
    const html = postToHtml(state.blocks, { photoPlaceholders: show });
    const text = currentPostText();

    try {
      if (navigator.clipboard && typeof window.ClipboardItem === "function") {
        await navigator.clipboard.write([
          new window.ClipboardItem({
            "text/html": new Blob([html], { type: "text/html" }),
            "text/plain": new Blob([text], { type: "text/plain" }),
          }),
        ]);
        toast("서식까지 함께 복사했어요 · 네이버 에디터에 붙여넣으세요");
        return;
      }
    } catch (error) {
      // 아래 contenteditable 방식으로 이어서 시도합니다.
    }

    try {
      const holder = document.createElement("div");
      holder.contentEditable = "true";
      holder.innerHTML = html;
      holder.style.cssText =
        "position:fixed;left:-9999px;top:0;width:640px;opacity:0;pointer-events:none;";
      document.body.appendChild(holder);
      const range = document.createRange();
      range.selectNodeContents(holder);
      const selection = window.getSelection();
      selection.removeAllRanges();
      selection.addRange(range);
      const ok = document.execCommand("copy");
      selection.removeAllRanges();
      holder.remove();
      if (ok) {
        toast("서식까지 함께 복사했어요 · 네이버 에디터에 붙여넣으세요");
        return;
      }
    } catch (error) {
      // 아래 텍스트 복사로 이어집니다.
    }

    await copyText(text, "서식 복사가 막혀 텍스트로 복사했어요");
  }

  if (photoMarkToggle) {
    photoMarkToggle.addEventListener("change", () => {
      if (state.blocks) state.postText = currentPostText();
    });
  }

  $("#copyRich").addEventListener("click", copyRich);
  $("#copyAll").addEventListener("click", () =>
    copyText(currentPostText(), "글 전체를 텍스트로 복사했어요. 네이버 블로그에 붙여넣으세요")
  );
  $("#copyAllTop").addEventListener("click", copyRich);
  $("#copyTagsFoot").addEventListener("click", () =>
    copyText(tagsText(), "태그 30개를 복사했어요")
  );
  $("#copyTags").addEventListener("click", () =>
    copyText(tagsText(), "태그 30개를 복사했어요")
  );
  $("#copyPrompt").addEventListener("click", () =>
    copyText(state.prompt, "AI 프롬프트를 복사했어요")
  );

  $("#downloadBtn").addEventListener("click", () => {
    if (!state.postText) return;
    const place = state.generatedPlace || readForm().place || "여행";
    const body = currentPostText() || state.postText;
    const blob = new Blob([body + "\n\n[태그]\n" + tagsText()], {
      type: "text/plain;charset=utf-8",
    });
    const url = URL.createObjectURL(blob);
    const anchor = document.createElement("a");
    anchor.href = url;
    anchor.download = `${place.replace(/[\\/:*?"<>|]/g, "")}-초안.txt`;
    document.body.appendChild(anchor);
    anchor.click();
    anchor.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    toast("txt 파일로 저장했어요");
  });

  /* ============================================================
     9. Settings modal
     ============================================================ */

  const settingsModal = $("#settingsModal");
  const apiKeyInput = $("#apiKey");
  const providerSeg = $("#providerSeg");
  const keyHelp = $("#keyHelp");
  let modalProvider = settings.provider;

  function updateBadge() {
    const on = settings.hasKey();
    $("#modeDot").classList.toggle("is-live", on);
    $("#modeBadgeText").textContent = on
      ? settings.provider === "openai"
        ? "OpenAI 연결됨"
        : "Gemini 연결됨"
      : "데모 모드";
  }

  function updateProviderUi() {
    $$(".seg-btn", providerSeg).forEach((button) => {
      button.classList.toggle("is-on", button.dataset.provider === modalProvider);
    });
    apiKeyInput.value = settings.key(modalProvider);
    apiKeyInput.placeholder = modalProvider === "openai" ? "sk-..." : "AIza...";
    keyHelp.innerHTML =
      modalProvider === "openai"
        ? '키 발급: <a href="https://platform.openai.com/api-keys" target="_blank" rel="noopener">platform.openai.com/api-keys</a> · 이 브라우저(localStorage)에만 저장되고 다른 곳으로 보내지 않아요.'
        : '키 발급: <a href="https://aistudio.google.com/apikey" target="_blank" rel="noopener">aistudio.google.com/apikey</a> · 이 브라우저(localStorage)에만 저장되고 다른 곳으로 보내지 않아요.';
  }

  function openSettings() {
    modalProvider = settings.provider;
    updateProviderUi();
    settingsModal.hidden = false;
    setTimeout(() => apiKeyInput.focus(), 40);
  }

  function closeSettings() {
    settingsModal.hidden = true;
  }

  $("#openSettings").addEventListener("click", openSettings);
  $("#modeBadge").addEventListener("click", openSettings);
  $("#closeSettings").addEventListener("click", closeSettings);
  settingsModal.addEventListener("click", (event) => {
    if (event.target === settingsModal) closeSettings();
  });
  document.addEventListener("keydown", (event) => {
    if (event.key === "Escape" && !settingsModal.hidden) closeSettings();
  });

  $$(".seg-btn", providerSeg).forEach((button) => {
    button.addEventListener("click", () => {
      modalProvider = button.dataset.provider;
      updateProviderUi();
    });
  });

  $("#toggleKey").addEventListener("click", () => {
    const showing = apiKeyInput.type === "text";
    apiKeyInput.type = showing ? "password" : "text";
    $("#toggleKey").textContent = showing ? "보기" : "숨기기";
  });

  $("#saveKey").addEventListener("click", () => {
    const value = apiKeyInput.value.trim();
    if (!value) {
      toast("API 키를 입력해 주세요");
      apiKeyInput.focus();
      return;
    }
    settings.save(modalProvider, value);
    updateBadge();
    closeSettings();
    setMode("ai");
    toast("API 키를 저장했어요. AI 모드로 바뀌었습니다");
  });

  $("#clearKey").addEventListener("click", () => {
    settings.clear(modalProvider);
    apiKeyInput.value = "";
    updateBadge();
    if (!settings.hasKey()) setMode("demo");
    toast("저장된 키를 삭제했어요");
  });

  /* ============================================================
     10. Init
     ============================================================ */

  updateBadge();
  buildVisitOptions();
  // 키가 저장돼 있으면 다시 열었을 때도 AI 모드로 시작합니다.
  // (예전에는 항상 데모로 시작해서, 키가 연결돼 있어도 데모 초안이 나왔습니다.)
  setMode(settings.hasKey() ? "ai" : "demo");
  showPlaceAddress();
  renderLocations();

  // 검수용: 주소 뒤에 #debug를 붙이면 내부 함수를 콘솔에서 확인할 수 있어요.
  if (location.hash.includes("debug")) {
    window.__twDebug = {
      state,
      extractAiBlocks,
      finalizeBlocks,
      blocksToText,
      postToHtml,
      buildPrompt,
      resizePhotoForAi,
      callGemini,
      geminiGenerate,
      geminiErrorGuide,
      geminiModelChain: GEMINI_MODEL_CHAIN,
      groundingSearchReady,
      resetGroundingQuota() {
        groundingQuotaUntil = 0;
        localStorage.removeItem(LS_GROUNDING_BLOCK);
      },
    };
  }
})();

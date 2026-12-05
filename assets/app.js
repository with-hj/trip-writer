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
    photos: [],          // {id, name, url, lat, lon}
    locations: [],       // {key, lat, lon, count, label, area, status}
    mode: "demo",
    style: "checkin",
    blocks: null,
    tags: null,
    prompt: "",
    postText: "",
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
        renderLocations();
        toast("장소를 채웠어요. 필요하면 다듬어 주세요.");
      });

      row.append(body, apply);
      locListEl.appendChild(row);
    });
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
          address.city || address.town || address.village || address.county || "";
        const areaParts = Array.from(
          new Set(
            [address.suburb || address.neighbourhood, city, address.country].filter(
              Boolean
            )
          )
        );
        const label = [primary, city && city !== primary ? city : ""]
          .filter(Boolean)
          .join(" ");
        if (label) return { label, area: areaParts.join(", ") };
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
        const area = [data.city, data.principalSubdivision, data.countryName]
          .filter(Boolean)
          .join(", ");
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
  });

  /* ============================================================
     4. Form
     ============================================================ */

  const visitInput = $("#visit");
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
    return {
      place: safeText(placeInput.value),
      visit: safeText(visitInput.value),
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
    placeInput.value = "나트랑 아이리조트";
    visitInput.value = "2026년 12월";
    companySelect.value = "부부";
    notesInput.value =
      "이메일로 미리 예약해 10% 할인받았어요. 기본 머드탕 2인 720,000동(1인 360,000동), 그랩 편도 115,000동. 오후에는 사람이 많았고 오전이 한적했어요.";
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
     ============================================================ */

  const COMPANION = {
    부부: { with: "남편과 둘이서", short: "부부", tag: "부부여행" },
    커플: { with: "둘이서", short: "커플", tag: "커플여행" },
    가족: { with: "가족과 함께", short: "가족", tag: "가족여행" },
    친구: { with: "친구와 함께", short: "친구", tag: "친구여행" },
    혼자: { with: "혼자서", short: "혼자", tag: "혼자여행" },
  };

  function seasonOf(visit) {
    const monthMatch = visit.match(/(\d{1,2})\s*월/);
    if (!monthMatch) return { season: "", month: "" };
    const month = Number(monthMatch[1]);
    const map = {
      12: "겨울", 1: "겨울", 2: "겨울",
      3: "봄", 4: "봄", 5: "봄",
      6: "여름", 7: "여름", 8: "여름",
      9: "가을", 10: "가을", 11: "가을",
    };
    return { season: map[month] || "", month: `${month}월` };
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
    ["가격", "할인", "예약", "꿀팁", "위치"].forEach((word) =>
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
    if (input.style === "value") {
      add("가성비여행");
      add("가성비숙소");
    }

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

  function buildDemoBlocks(input) {
    const place = input.place;
    const companion = COMPANION[input.company] || COMPANION["커플"];
    const visitText = input.visit || "이번 여행";
    const platforms = input.platforms.length ? input.platforms : ["마이리얼트립"];
    const platformLine = platforms.join(" / ");
    const notes = input.notes
      ? input.notes
          .split(/\n+/)
          .flatMap((line) => line.match(/[^.!?]+[.!?]*/g) || [line])
          .map((line) => line.trim())
          .filter(Boolean)
      : [];

    const notesText = notes.join(" ");
    const money = Array.from(
      new Set(notesText.match(/[\d][\d,]*\s?(?:동|원|달러|엔|바트)/g) || [])
    ).slice(0, 3);
    const totalLabel =
      input.company === "부부" || input.company === "커플"
        ? "2인 합계"
        : input.company === "혼자"
        ? "1인 합계"
        : input.company === "가족"
        ? "가족 합계"
        : "일행 합계";

    const isValue = input.style === "value";
    const blocks = [];
    const push = (block) => blocks.push(block);

    push({
      type: "title",
      text: isValue
        ? `${place} 가성비 정리 | 비용·동선·꿀팁 한 번에`
        : `${place} 다녀왔어요 | ${companion.short} 여행에서 좋았던 것들`,
    });
    push({
      type: "meta",
      text: `${place} · ${visitText} · ${companion.short}`,
    });

    if (isValue) {
      push({
        type: "p",
        text: `${place}, 결론부터 말하면 ${companion.short} 여행 코스로 만족스러웠어요. ${visitText}에 다녀왔고, 실제로 들어간 비용과 움직인 순서만 정리했습니다.`,
      });
      push({
        type: "p",
        text: "예약은 미리, 결제는 현장에서 하는 쪽이 유리했어요. 아래 순서대로 보시면 준비는 10분이면 끝납니다.",
      });
      push({
        type: "p",
        text: `정리한 내용은 ${companion.with} 다녀온 날의 메모를 기준으로 했어요. 가격처럼 바뀌는 정보는 링크로 확인하실 수 있게 따로 표시해 두었습니다.`,
      });
    } else {
      push({
        type: "p",
        text: `이번 여행에서 가장 기억에 남는 곳 중 한 곳이 ${place}예요. ${visitText}에 ${companion.with} 다녀왔는데, 사진으로 봤을 때보다 현장 분위기가 훨씬 좋았어요.`,
      });
      push({
        type: "p",
        text: "여행 전에 정보를 꽤 찾아봤는데 가격도 운영 시간도 다 흩어져 있더라고요. 그래서 다녀온 김에, 다음에 오실 분들이 한 번에 볼 수 있게 정리해 봅니다.",
      });
      push({
        type: "p",
        text: `결론부터 말하면, 다시 와도 좋을 곳이에요. 특히 ${companion.with} 왔다면 하루 일정에 꼭 넣으시길 추천합니다.`,
      });
    }

    push({ type: "h2", text: `📍 ${place} 기본 정보` });
    push({
      type: "quote",
      text: [
        `위치 · 지도 앱에서 ‘${place}’ 검색`,
        "이용 시간 · 방문 전 확인 필요 (시즌마다 달라요)",
        `예약 · ${platformLine} 사전 예약 추천`,
        "준비물 · 수건, 여분 옷, 현금 소액",
      ].join("\n"),
    });

    if (isValue) {
      push({ type: "h2", text: "💰 비용 정리" });
      push({
        type: "p",
        text: `${companion.short} 기준으로 정리했어요. 정확한 금액은 시즌과 환율에 따라 달라지니 예약 전에 꼭 확인하세요.`,
      });
      push({
        type: "list",
        items: [
          money.length
            ? `메모에 적은 금액 · ${money.join(", ")}`
            : "이용료 · [최신 가격 확인 필요]",
          "이동비 · 왕복 기준 [금액 확인]",
          "식사·음료 · 별도",
          `${totalLabel} · 약 [금액 확인]`,
        ],
      });
      push({
        type: "p",
        text: "예약 페이지에 날짜를 넣으면 실제 결제 금액이 바로 나옵니다. 아래 링크에서 비교해 보세요.",
      });
    }

    push({ type: "h2", text: isValue ? "🚗 동선 짜기" : "🚗 가는 길과 하루 동선" });
    push({
      type: "p",
      text: `숙소에서 출발해 ${place}에 도착하면, 입구에서 예약 이름을 말하고 바로 들어가면 됩니다. 차를 가져오지 않았다면 택시가 가장 편했어요.`,
    });
    push({
      type: "list",
      items: [
        "오전 · 대기 짧고 여유롭게 이용",
        "오후 · 가장 붐비는 시간, 대기가 길어질 수 있어요",
        "저녁 · 조명이 예뻐서 마무리 코스로 좋아요",
      ],
    });
    push({
      type: "p",
      text: "이동은 편도로 끊어서 타는 쪽이 편했어요. 왕복으로 예약하면 시간을 맞춰야 해서, 돌아올 때는 현장에서 바로 잡는 게 마음이 편합니다.",
    });
    if (isValue) {
      push({
        type: "p",
        text: "하루 일정에 넣는다면 오전 10시 전후로 들어가 두 시간 정도 머물고, 점심은 근처에서 먹는 순서가 가장 편했어요. 오후에는 대기가 길어져서 시간을 넉넉히 잡는 게 좋습니다.",
      });
    }

    if (!isValue) {
      push({ type: "h2", text: "✨ 다녀와서 좋았던 점" });
      push({
        type: "p",
        text: `제 기준에서 가장 좋았던 건 ${place}의 분위기였어요. 사진으로 담기 좋은 자리가 많아서 예상보다 오래 머물렀습니다.`,
      });
      push({
        type: "list",
        items: [
          "직원이 친절해서 처음 가도 어렵지 않았어요",
          "생각보다 넓어서 사람이 많아도 답답하지 않았어요",
          "주변에 함께 둘러볼 곳이 있어 하루 코스로 좋았어요",
        ],
      });
    }

    if (notes.length) {
      push({ type: "h2", text: "🧾 다녀와서 메모해 둔 것" });
      push({ type: "list", items: notes.slice(0, 6) });
    }

    if (!isValue) {
      push({ type: "h2", text: "💰 비용 정리" });
      push({
        type: "p",
        text: `현장에서 결제한 금액을 기준으로 적어 둡니다. 시즌과 환율에 따라 달라지니, 예약 전에 최신 가격을 한 번 더 확인해 주세요.`,
      });
      push({
        type: "list",
        items: [
          money.length
            ? `메모에 적은 금액 · ${money.join(", ")}`
            : "이용료 · [최신 가격 확인 필요]",
          "이동비 · 왕복 기준 [금액 확인]",
          "식사·음료 · 별도",
          `${totalLabel} · 약 [금액 확인]`,
        ],
      });
    }

    push({ type: "h2", text: isValue ? "🧳 가성비 꿀팁" : "🧳 챙기면 좋은 것과 꿀팁" });
    push({
      type: "list",
      items: [
        "수건·여분 옷은 하나씩 더 챙기면 편해요",
        "현금 소액을 두면 현장 결제가 빨라요",
        "사진을 많이 찍는다면 보조배터리는 필수",
        "예약 화면을 캡처해 두면 입구에서 바로 확인돼요",
      ],
    });

    push({ type: "h2", text: "⚠️ 아쉬웠던 점" });
    push({
      type: "p",
      text: "사람이 몰리는 시간대에는 대기 줄이 길어요. 오전 첫 타임을 노리거나, 미리 예약하고 가는 쪽이 마음 편합니다.",
    });

    push({ type: "h2", text: "👥 이런 분께 추천해요" });
    push({
      type: "list",
      items: [
        `${companion.short} 여행에서 조용히 쉬고 싶은 분`,
        "사진 남기기를 좋아하는 분",
        "하루 일정에 한 곳만 여유롭게 넣고 싶은 분",
      ],
    });
    push({
      type: "p",
      text: "돌아와서 사진을 다시 보니, 그날의 공기와 소리가 같이 떠오르더라고요. 다음에 다시 온다면 같은 시간대에, 조금 더 천천히 머물러 보고 싶습니다.",
    });

    push({ type: "h2", text: "❓ 자주 묻는 질문" });
    push({
      type: "p",
      text: `Q. 예약 없이 가도 되나요?\nA. 평일 오전에는 현장 입장이 가능했지만, 주말과 성수기는 사전 예약을 권합니다.`,
    });
    push({
      type: "p",
      text:
        input.company === "부부" || input.company === "커플"
          ? "Q. 처음 가는 사람도 괜찮나요?\nA. 네, 저도 처음이었는데 입구 안내가 잘 되어 있어서 어렵지 않았어요."
          : `Q. ${companion.short} 함께 가기 괜찮나요?\nA. 네, ${companion.with} 다녀왔는데 동선이 단순해서 부담이 없었어요.`,
    });
    push({
      type: "p",
      text: `Q. 얼마나 머물면 좋을까요?\nA. 사진까지 찍는다면 두 시간 정도를 잡아 두시면 여유롭습니다.`,
    });

    push({ type: "h2", text: "🔗 예약 링크" });
    push({
      type: "p",
      text: "예약할 때는 아래 플랫폼에서 날짜별 가격을 비교해 보세요. 같은 상품도 날짜에 따라 차이가 꽤 납니다.",
    });
    push({
      type: "list",
      items: platforms.map((platform) => `${platform} · [제휴 링크 붙여넣기]`),
    });
    push({ type: "p", text: "이 글은 제휴 링크를 포함하고 있으며, 예약 시 일정액의 수수료를 받을 수 있습니다." });
    push({ type: "divider" });
    push({ type: "copy", text: "글·사진 © 체크인제이" });

    return blocks;
  }

  /* ============================================================
     6. AI prompt + API call
     ============================================================ */

  function buildPrompt(input) {
    const styleText =
      input.style === "value"
        ? "가성비 꿀팁형 — 가격·동선·할인 중심, 짧은 문장, 목록 위주"
        : "체크인제이 정보+감성형 — 담백한 구어체, 다녀온 하루의 장면과 함께 정보 정리";
    const coordsText = input.coords.length
      ? input.coords
          .map(
            (coord) =>
              `${coord.label || "이름 미확인"} (${coord.lat.toFixed(4)}, ${coord.lon.toFixed(4)})`
          )
          .join(" / ")
      : "없음 (사진 GPS 미확인)";

    return [
      "당신은 한국 여행 블로그 '체크인제이' 스타일로 글을 쓰는 작가입니다.",
      "아래 조건으로 네이버 블로그에 바로 붙여넣을 수 있는 여행 글을 써 주세요.",
      "",
      "[입력]",
      `- 장소: ${input.place}`,
      `- 방문 시기: ${input.visit || "미정"}`,
      `- 동행: ${input.company}`,
      `- 사진에서 확인된 위치: ${coordsText}`,
      `- 글 스타일: ${styleText}`,
      `- 제휴 플랫폼: ${input.platforms.length ? input.platforms.join(", ") : "없음"}`,
      `- 여행 메모(실제 경험, 반드시 반영): ${input.notes || "없음"}`,
      "",
      "[규칙]",
      "1. 담백한 구어체 1인칭. '최고', '인생샷', '강력추천' 같은 광고 문구는 쓰지 않습니다.",
      "2. 확인되지 않은 가격·영업시간은 단정하지 말고 '[최신 정보 확인 필요]'로 표시합니다.",
      "3. 분량은 공백 포함 1,500~1,800자.",
      "4. 구성: 제목 / 도입부 2~3문단 / 이모지 숫자 소제목 5~6개 / 비용 정리 / Q&A 3개 / 제휴 링크 자리 / 저작권.",
      "5. 소제목은 '## '로 시작하고, 목록은 '- ', 인용 박스는 '> '로 표시합니다.",
      "6. 제휴 링크가 들어갈 자리는 '[제휴 링크 붙여넣기]'로 표시합니다.",
      "7. 첫 줄은 '제목: '으로 시작하고, 마지막 본문 줄은 '글·사진 © 체크인제이'입니다.",
      "8. 본문이 끝나면 '---TAGS---' 한 줄을 넣고, 그 아래에 태그 30개를 쉼표로 구분해 한 줄로 씁니다.",
      "9. 이모지·특수문자는 과하지 않게, 문단 사이는 한 줄씩 띄웁니다.",
    ].join("\n");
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

    const lines = text.split("\n");
    let title = "";
    const bodyStart = [];
    lines.forEach((line) => {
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
      if (quote.length || list.length) flush();
      paragraph.push(clean.replace(/\*\*/g, "").replace(/`/g, ""));
    });
    flush();

    return { blocks, tags };
  }

  async function callGemini(prompt, key) {
    const endpoint =
      "https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-flash:generateContent?key=" +
      encodeURIComponent(key);
    const response = await fetch(endpoint, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({
        contents: [{ role: "user", parts: [{ text: prompt }] }],
        generationConfig: { temperature: 0.85, maxOutputTokens: 4096 },
      }),
    });
    if (!response.ok) {
      const detail = await response.json().catch(() => ({}));
      const message =
        (detail.error && detail.error.message) || `HTTP ${response.status}`;
      throw new Error(message);
    }
    const data = await response.json();
    const candidate = (data.candidates || [])[0];
    if (!candidate) throw new Error("빈 응답을 받았어요.");
    const parts = (candidate.content && candidate.content.parts) || [];
    const text = parts
      .filter((part) => !part.thought)
      .map((part) => part.text || "")
      .join("")
      .trim();
    if (!text) throw new Error("빈 응답을 받았어요.");
    return text;
  }

  async function callOpenai(prompt, key) {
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
              "한국어 여행 블로그 작가. 요청한 형식(제목·소제목·---TAGS---)을 정확히 지킨다.",
          },
          { role: "user", content: prompt },
        ],
      }),
    });
    if (!response.ok) {
      const detail = await response.json().catch(() => ({}));
      const message =
        (detail.error && detail.error.message) || `HTTP ${response.status}`;
      throw new Error(message);
    }
    const data = await response.json();
    const text =
      (data.choices &&
        data.choices[0] &&
        data.choices[0].message &&
        data.choices[0].message.content) ||
      "";
    if (!text.trim()) throw new Error("빈 응답을 받았어요.");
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

  function blocksToText(blocks) {
    return blocks
      .map((block) => {
        switch (block.type) {
          case "title":
          case "meta":
          case "h2":
          case "p":
          case "quote":
          case "copy":
            return block.text;
          case "list":
            return block.items.map((item) => `· ${item}`).join("\n");
          case "divider":
            return "";
          default:
            return block.text || "";
        }
      })
      .join("\n\n")
      .replace(/\n{3,}/g, "\n\n")
      .trim();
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
          const node = document.createElement("h3");
          node.textContent = block.text;
          fragment.appendChild(node);
          break;
        }
        case "p": {
          const node = document.createElement("p");
          node.textContent = block.text;
          fragment.appendChild(node);
          break;
        }
        case "quote": {
          const node = document.createElement("blockquote");
          node.textContent = block.text;
          fragment.appendChild(node);
          break;
        }
        case "list": {
          const list = document.createElement("ul");
          block.items.forEach((item) => {
            const li = document.createElement("li");
            li.textContent = item;
            list.appendChild(li);
          });
          fragment.appendChild(list);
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
          fragment.appendChild(document.createElement("hr"));
          break;
        }
        default:
          break;
      }
    });

    postView.appendChild(fragment);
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

  function showResult({ blocks, tags, prompt, place }) {
    state.blocks = blocks;
    state.tags = tags;
    state.prompt = prompt;
    state.postText = blocksToText(blocks);

    $("#demoNote").hidden = state.mode === "ai";
    renderPost(blocks);
    renderTags(tags);
    promptBox.textContent = prompt;
    renderLinks(place);

    emptyState.hidden = true;
    tabsEl.hidden = false;
    resultFoot.hidden = false;
    $("#copyAllTop").disabled = false;
    $("#downloadBtn").disabled = false;

    state.generatedPlace = place;
    resultMeta.textContent = `${state.mode === "ai" ? "AI 초안" : "데모 초안"} · ${formatNow()} · ${state.postText.length.toLocaleString()}자`;
    resultMeta.title = `공백 포함 ${state.postText.length.toLocaleString()}자 · ${state.mode === "ai" ? "AI 모드" : "데모 모드"}`;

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
        modeNote.innerHTML = `현재 <b>${settings.provider === "openai" ? "OpenAI GPT-4o mini" : "Gemini 2.5 Flash"}</b>로 글을 씁니다. 최신 정보는 생성 결과의 확인 링크로 검증해 주세요.`;
        generateLabel.textContent = "AI로 초안 만들기";
      } else {
        modeNote.innerHTML =
          '<span class="warn">API 키가 아직 없어요.</span> 오른쪽 위 설정에서 키를 넣거나, 데모 모드로 먼저 만들어 보세요.';
        generateLabel.textContent = "API 키 넣고 시작하기";
      }
    } else {
      modeNote.innerHTML =
        "입력값과 사진 위치를 반영한 <b>체크인제이 포맷 샘플 초안</b>을 바로 만들어 드려요. 최신 가격·영업시간 링크와 AI 복사용 프롬프트도 함께 나옵니다.";
      generateLabel.textContent = "샘플 초안 만들기";
    }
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

    const prompt = buildPrompt(input);
    setBusy(true);

    try {
      if (state.mode === "ai") {
        const key = settings.key();
        const raw =
          settings.provider === "openai"
            ? await callOpenai(prompt, key)
            : await callGemini(prompt, key);
        const parsed = extractAiBlocks(raw);
        const tags = parsed.tags.length
          ? Array.from(new Set(parsed.tags)).slice(0, 30)
          : [];
        const finalTags = tags.length >= 30 ? tags : mergeTags(tags, buildDemoTags(input));
        showResult({ blocks: parsed.blocks, tags: finalTags, prompt, place: input.place });
        toast("AI 초안을 만들었어요");
      } else {
        await sleep(320); // brief pause so the button state is visible
        const blocks = buildDemoBlocks(input);
        const tags = buildDemoTags(input);
        showResult({ blocks, tags, prompt, place: input.place });
        toast("샘플 초안을 만들었어요");
      }
    } catch (error) {
      const message = String((error && error.message) || error);
      let guide = "초안을 만들지 못했어요. 잠시 후 다시 시도해 주세요.";
      if (/API key|401|403|permission|invalid|자격/i.test(message)) {
        guide = "API 키가 올바르지 않거나 권한이 없어요. 설정에서 키를 다시 확인해 주세요.";
      } else if (/429|quota|rate/i.test(message)) {
        guide = "요청 한도를 넘었어요. 잠시 후 다시 시도해 주세요.";
      } else if (/Failed to fetch|NetworkError|Load failed/i.test(message)) {
        guide =
          "AI 서버에 연결하지 못했어요. 네트워크나 브라우저 확장 프로그램 차단일 수 있어요. 데모 모드는 정상 동작합니다.";
      }
      toast(guide);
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
    state.blocks = null;
    state.tags = null;
    state.postText = "";
    renderThumbs();
    locBlock.hidden = true;
    placeInput.value = "";
    visitInput.value = "";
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
    postView.innerHTML = "";
    tagWrap.innerHTML = "";
    promptBox.textContent = "";
    linkList.innerHTML = "";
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

  $("#copyAll").addEventListener("click", () =>
    copyText(state.postText, "글 전체를 복사했어요. 네이버 블로그에 붙여넣으세요")
  );
  $("#copyAllTop").addEventListener("click", () =>
    copyText(state.postText, "글 전체를 복사했어요")
  );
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
    const blob = new Blob([state.postText + "\n\n[태그]\n" + tagsText()], {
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
  setMode("demo");
  renderLocations();
})();

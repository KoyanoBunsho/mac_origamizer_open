// Both views use a fitted orthographic projection. Export coordinates stay in model units.
export function prepareModel({ vertices, faces, sources, crossings }) {
  const hits = crossings && new Set(crossings);
  const lo = [Infinity, Infinity, Infinity],
    hi = [-Infinity, -Infinity, -Infinity];
  for (const vertex of vertices) {
    vertex.forEach((n, i) => {
      lo[i] = Math.min(lo[i], n);
      hi[i] = Math.max(hi[i], n);
    });
  }
  const center = lo.map((n, i) => (n + hi[i]) / 2);
  const points = vertices.map((v) => v.map((n, i) => n - center[i]));
  const panels = faces.map((ids, i) => {
    const [a, b, c] = ids.map((i) => points[i]);
    const u = b.map((n, i) => n - a[i]),
      v = c.map((n, i) => n - a[i]);
    const normal = [
      u[1] * v[2] - u[2] * v[1],
      u[2] * v[0] - u[0] * v[2],
      u[0] * v[1] - u[1] * v[0],
    ];
    const length = Math.hypot(...normal) || 1;
    const light =
      (normal[0] * -0.37 + normal[1] * 0.84 + normal[2] * -0.39) / length;
    const tone = Math.round(168 + 75 * light);
    const color =
      sources && sources[i] === null
        ? `rgb(${Math.round(tone * 0.55)},${Math.round(tone * 0.83)},${Math.round(tone * 0.82)})`
        : `rgb(${tone},${tone},${tone - 2})`;
    return { ids, color: hits?.has(i) ? "#d63136" : color };
  });
  const radius = points.reduce((r, p) => Math.max(r, Math.hypot(...p)), 0);
  return { points, panels, radius, crossings: hits?.size };
}

export function drawModel(ctx, width, height, model, camera, wire) {
  const { points, panels, radius } = model;
  const { yaw, pitch, zoom } = camera;
  const cy = Math.cos(yaw),
    sy = Math.sin(yaw),
    cp = Math.cos(pitch),
    sp = Math.sin(pitch);
  const project = ([x, y, z]) => {
    const side = cy * x + sy * z,
      depth = -sy * x + cy * z;
    return [side, sp * depth - cp * y, cp * depth + sp * y];
  };
  const projected = points.map(project);
  let left = Infinity,
    right = -Infinity,
    top = Infinity,
    bottom = -Infinity;
  for (const [x, y] of projected) {
    left = Math.min(left, x);
    right = Math.max(right, x);
    top = Math.min(top, y);
    bottom = Math.max(bottom, y);
  }
  const scale =
    Math.min(
      (width * 0.73) / (right - left || 1),
      (height * 0.62) / (bottom - top || 1),
    ) * zoom;
  for (const p of projected) {
    p[0] = (p[0] - (left + right) / 2) * scale;
    p[1] = (p[1] - (top + bottom) / 2) * scale;
  }
  const ordered = panels.map((p) => ({
    ...p,
    depth: p.ids.reduce((d, i) => d + projected[i][2], 0),
  }));
  ordered.sort((a, b) => a.depth - b.depth);
  ctx.save();
  ctx.translate(width / 2, height * 0.5);
  const shadowY = projected.reduce((v, p) => Math.max(v, p[1]), -Infinity);
  ctx.save();
  ctx.translate(0, shadowY + 10);
  ctx.scale(radius * scale * 0.64, radius * scale * 0.068);
  const shadow = ctx.createRadialGradient(0, 0, 0.02, 0, 0, 1);
  shadow.addColorStop(0, "rgba(0,0,0,.28)");
  shadow.addColorStop(1, "rgba(0,0,0,0)");
  ctx.fillStyle = shadow;
  ctx.fillRect(-1, -1, 2, 2);
  ctx.restore();
  ctx.lineJoin = "round";
  for (const { ids, color } of ordered) {
    ctx.beginPath();
    ids.forEach((i, j) =>
      j
        ? ctx.lineTo(projected[i][0], projected[i][1])
        : ctx.moveTo(projected[i][0], projected[i][1]),
    );
    ctx.closePath();
    ctx.fillStyle = color;
    ctx.fill();
    // A same-colour hairline seals the anti-aliased boundaries between panels.
    ctx.strokeStyle = wire ? "rgba(41,42,43,.64)" : color;
    ctx.lineWidth = wire ? 0.9 : 0.65;
    ctx.stroke();
  }
  ctx.restore();
}

export function readPattern(source) {
  const doc = new DOMParser().parseFromString(source, "image/svg+xml");
  if (doc.querySelector("parsererror"))
    throw new Error("SVGを読み込めませんでした。");
  const attrs = doc.documentElement;
  const paperShape = attrs.getAttribute("data-paper-shape");
  const paperSize = paperShape
    ? ["width", "height"].map((key) =>
        Number(attrs.getAttribute("data-paper-" + key)),
      )
    : null;
  const stock = {
    paperShape,
    paperSize,
    unit: attrs.getAttribute("data-paper-unit"),
  };
  if (attrs.getAttribute("data-layout") === "tachi") {
    const tachi = attrs.getAttribute("data-tuck-method");
    const strokes = new Map();
    for (const el of doc.querySelectorAll("path[data-kind]")) {
      strokes.set(el.getAttribute("data-kind"), {
        path: new Path2D(el.getAttribute("d")),
        color: el.getAttribute("stroke"),
        weight: Number(el.getAttribute("stroke-width")),
        dash: [],
      });
    }
    const fill = doc.querySelector("path[data-facets]");
    const rim = doc.querySelector("path[data-rim]");
    return {
      ...stock,
      tachi,
      moleculeFolds: tachi === "tachi" || tachi === "tachi-crimp",
      paperShape: "convex",
      bounds: [30, 30, 970, 970],
      rim: rim ? new Path2D(rim.getAttribute("d")) : null,
      paper: fill ? new Path2D(fill.getAttribute("d")) : new Path2D(),
      notes: doc.querySelector("desc")?.textContent,
      strokes,
    };
  }
  if (
    ["surface-wrap", "continuous-band"].includes(
      attrs.getAttribute("data-layout"),
    )
  ) {
    stock.band = attrs.getAttribute("data-layout") === "continuous-band";
    const tiles = Array.from(doc.querySelectorAll("pattern"), (el) => ({
      x: Number(el.getAttribute("x")),
      width: Number(el.getAttribute("width")),
      viewWidth: Number(el.getAttribute("viewBox").split(/\s+/)[2]),
      height: Number(el.getAttribute("height")) / 2,
      face: Number(el.getAttribute("data-face")),
      paths: Array.from(el.querySelectorAll("path[data-kind]"), (p) => ({
        kind: p.getAttribute("data-kind"),
        d: p.getAttribute("d"),
      })),
    }));
    return { ...stock, tiles, notes: doc.querySelector("desc")?.textContent };
  }
  const paper = new Path2D(),
    strokes = new Map();
  let hasCuts = false;
  const bounds = [Infinity, Infinity, -Infinity, -Infinity];
  function include(x, y) {
    bounds[0] = Math.min(bounds[0], x);
    bounds[1] = Math.min(bounds[1], y);
    bounds[2] = Math.max(bounds[2], x);
    bounds[3] = Math.max(bounds[3], y);
  }
  for (const el of doc.querySelectorAll("polygon")) {
    const pts = el
      .getAttribute("points")
      .trim()
      .split(/\s+/)
      .map((pair) => pair.split(",").map(Number));
    let poly = new Path2D();
    pts.forEach(([x, y], i) => {
      include(x, y);
      if (i) poly.lineTo(x, y);
      else poly.moveTo(x, y);
    });
    poly.closePath();
    paper.addPath(poly);
  }
  for (const el of doc.querySelectorAll("line")) {
    if (el.querySelector("title")?.textContent.startsWith("cut edge "))
      hasCuts = true;
    const [x, y, xx, yy] = ["x1", "y1", "x2", "y2"].map((k) =>
      Number(el.getAttribute(k)),
    );
    include(x, y);
    include(xx, yy);
    const color = el.getAttribute("stroke"),
      dash = el.getAttribute("stroke-dasharray") || "";
    const key = color + " " + dash;
    if (!strokes.has(key))
      strokes.set(key, {
        path: new Path2D(),
        color,
        dash: dash ? dash.split(" ").map(Number) : [],
      });
    const path = strokes.get(key).path;
    path.moveTo(x, y);
    path.lineTo(xx, yy);
  }
  if (!Number.isFinite(bounds[0]))
    throw new Error("表示できる折り線がありません。");
  return {
    paper,
    strokes,
    hasCuts,
    bounds,
    ...stock,
  };
}

export function drawWrap(ctx, w, h, pattern, camera, detail, paths) {
  const tile = detail === null ? null : pattern.tiles[detail];
  const [width, height] = tile ? [tile.width, tile.height] : pattern.paperSize;
  const band = pattern.band && tile;
  const scale =
    Math.min((w * (band ? 0.55 : 0.81)) / width, (h * 0.75) / height) *
    camera.zoom;
  ctx.save();
  ctx.translate(
    (w - width * scale) / 2 + camera.x,
    (h - height * scale) / 2 + camera.y,
  );
  ctx.scale(scale, scale);
  ctx.fillStyle = tile ? "#f7f6f2" : "#d3d5d6";
  ctx.fillRect(0, 0, width, height);
  ctx.strokeStyle = "#464e56";
  ctx.lineWidth = 1 / scale;
  if (!band) ctx.strokeRect(0, 0, width, height);
  if (tile) {
    const local = tile.width / (tile.viewWidth ?? 3.5);
    ctx.translate(0, height);
    ctx.scale(local, -local);
    ctx.lineWidth = 1 / (scale * local);
    if (band) {
      ctx.fillStyle = "#d3d5d6";
      for (const path of paths || []) {
        if (path.dx) ctx.fillRect(path.dx, 0, path.span, 1);
      }
    }
    for (const path of paths || []) {
      ctx.save();
      if (path.dx) {
        ctx.translate(path.dx, 0);
        ctx.globalAlpha = 0.45;
      }
      ctx.strokeStyle = { U: "#425264", M: "#b94735", V: "#3270ad" }[path.kind];
      ctx.stroke(new Path2D(path.d));
      ctx.restore();
    }
  } else {
    ctx.strokeStyle = "#7d8388";
    ctx.beginPath();
    let previous = -Infinity;
    for (const column of pattern.tiles) {
      if ((column.x - previous) * scale < 1.5) continue;
      ctx.moveTo(column.x, 0);
      ctx.lineTo(column.x, height);
      previous = column.x;
    }
    ctx.stroke();
  }
  ctx.restore();
}

export function drawPattern(ctx, w, h, pattern, camera) {
  const {
    paper,
    strokes,
    bounds: [x, y, xx, yy],
  } = pattern;
  const scale =
    Math.min((w * 0.8) / (xx - x || 1), (h * 0.73) / (yy - y || 1)) *
    camera.zoom;
  ctx.save();
  ctx.translate(w / 2 + camera.x, h / 2 + camera.y);
  ctx.scale(scale, scale);
  ctx.translate(-(x + xx) / 2, -(y + yy) / 2);
  if (pattern.rim) {
    ctx.fillStyle = "#fff";
    ctx.fill(pattern.rim);
  }
  ctx.fillStyle = pattern.tachi ? "#cdddea" : "#f5f4f0";
  ctx.fill(paper);
  ctx.lineCap = "round";
  ctx.lineJoin = "round";
  for (const line of strokes.values()) {
    ctx.strokeStyle = line.color;
    ctx.lineWidth =
      (line.weight
        ? Math.min(1.4, Math.max(0.35, line.weight * scale))
        : 1.25) / scale;
    ctx.setLineDash(line.dash.map((n) => (n * 0.6) / scale));
    ctx.stroke(line.path);
  }
  ctx.restore();
}

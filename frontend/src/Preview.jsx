import React, { useEffect, useMemo, useRef, useState } from "react";
import {
  Box,
  Grid2X2,
  Hand,
  Maximize,
  Minus,
  Orbit,
  Plus,
  Scan,
  UnfoldVertical,
  X,
} from "lucide-react";
import { prepareModel, drawModel, drawPattern, drawWrap } from "./viewport";

const initial = { yaw: -0.58, pitch: 0.72, x: 0, y: 0, zoom: 1 };
const formatNumber = new Intl.NumberFormat("ja-JP");

export function Preview({ mesh, result, view, changeView, busy }) {
  const canvas = useRef(null),
    surface = useRef(null),
    drag = useRef(null);
  const [camera, setCamera] = useState(initial),
    [wire, setWire] = useState(false);
  const [expanded, setExpanded] = useState(false),
    [size, setSize] = useState([1, 1]);
  const inputModel = useMemo(() => mesh && prepareModel(mesh), [mesh]);
  const isFolded = view === "folded";
  const is3D = view === "model" || isFolded;
  const band = result?.pattern.band;
  const foldedLabel = band ? "折り後の表面" : "折り後のひだ";
  const [folded, setFolded] = useState(null);
  const foldUrl =
    isFolded && (band || result?.pattern.moleculeFolds) ? result.fold : null;
  useEffect(() => {
    if (!foldUrl) return;
    const controller = new AbortController();
    async function loadFold() {
      try {
        const response = await fetch(foldUrl, { signal: controller.signal });
        if (!response.ok)
          throw new Error("折り後の形状を取得できませんでした。");
        const doc = await response.json();
        const frame = doc.file_frames?.find((f) =>
          f.frame_classes?.includes("foldedForm"),
        );
        if (!frame?.vertices_coords)
          throw new Error("FOLDに折り後の座標がありません。");
        // The surplus paper in a band lies on the same facets. Display the
        // designated surface triangles from the folded frame only.
        const sources = doc["faces_mo:surface"];
        let model;
        if (band) {
          const vertices = [],
            faces = [];
          doc.faces_vertices.forEach((ids, i) => {
            if (sources[i] === null) return;
            faces.push(
              ids.map((id) => vertices.push(frame.vertices_coords[id]) - 1),
            );
          });
          model = prepareModel({ vertices, faces });
        } else {
          model = prepareModel({
            vertices: frame.vertices_coords,
            faces: doc.faces_vertices,
            sources,
            crossings: doc["mo:surfaceCrossings"],
          });
        }
        if (!controller.signal.aborted) setFolded({ url: foldUrl, model });
      } catch (error) {
        if (!controller.signal.aborted)
          setFolded({ url: foldUrl, error: error.message });
      }
    }
    loadFold();
    return () => controller.abort();
  }, [foldUrl, band]);
  const model = isFolded
    ? folded?.url === foldUrl
      ? folded.model
      : null
    : inputModel;
  const [detail, setDetail] = useState(0),
    [overview, setOverview] = useState(false);
  const tiles = result?.pattern.tiles;
  const paperHeight = result?.pattern.paperSize?.[1];
  const fullRows = useMemo(() => {
    if (!tiles?.length) return 0;
    const maxTileHeight = tiles.reduce(
      (max, tile) => Math.max(max, tile.height),
      0,
    );
    return Math.floor(paperHeight / maxTileHeight);
  }, [tiles, paperHeight]);
  const current = Math.min(detail, (tiles?.length || 1) - 1);
  const tileUrl =
    !is3D && !overview && result?.preview
      ? result.preview + "/" + current
      : null;
  const [loadedTile, setLoadedTile] = useState(null);
  useEffect(() => {
    if (!tileUrl) return;
    const ctrl = new AbortController();
    async function loadTile() {
      try {
        const response = await fetch(tileUrl, { signal: ctrl.signal });
        if (!response.ok) throw new Error("区間を取得できませんでした。");
        const paths = await response.json();
        if (!ctrl.signal.aborted) setLoadedTile({ url: tileUrl, paths });
      } catch (err) {
        if (!ctrl.signal.aborted)
          setLoadedTile({ url: tileUrl, error: err.message });
      }
    }
    loadTile();
    return () => ctrl.abort();
  }, [tileUrl]);
  const tilePaths =
    tileUrl && loadedTile?.url === tileUrl
      ? loadedTile.paths
      : tiles?.[current]?.paths;
  useEffect(() => {
    setDetail(0);
    setOverview(false);
  }, [result]);
  useEffect(() => {
    setCamera(initial);
    drag.current = null;
  }, [view, mesh, result, overview, current]);
  useEffect(() => {
    function onKey(e) {
      if (e.key === "Escape") setExpanded(false);
    }
    if (!expanded) return;
    document.addEventListener("keydown", onKey);
    return () => document.removeEventListener("keydown", onKey);
  }, [expanded]);
  useEffect(() => {
    const obs = new ResizeObserver(([e]) =>
      setSize([e.contentRect.width, e.contentRect.height]),
    );
    obs.observe(surface.current);
    return () => obs.disconnect();
  }, []);
  function zoom(factor) {
    setCamera((c) => ({
      ...c,
      zoom: Math.max(0.25, Math.min(4, c.zoom * factor)),
    }));
  }
  useEffect(() => {
    const el = canvas.current;
    const wheel = (e) => {
      e.preventDefault();
      zoom(Math.exp(-Math.max(-100, Math.min(100, e.deltaY)) * 0.003));
    };
    el.addEventListener("wheel", wheel, { passive: false });
    return () => el.removeEventListener("wheel", wheel);
  }, []);
  useEffect(() => {
    const [w, h] = size,
      el = canvas.current,
      dpr = Math.min(devicePixelRatio || 1, 2);
    el.width = Math.max(1, Math.round(w * dpr));
    el.height = Math.max(1, Math.round(h * dpr));
    const ctx = el.getContext("2d");
    if (!ctx) return;
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    if (is3D && model) drawModel(ctx, w, h, model, camera, wire);
    if (!is3D && result) {
      if (tiles)
        drawWrap(
          ctx,
          w,
          h,
          result.pattern,
          camera,
          overview ? null : current,
          tilePaths,
        );
      else drawPattern(ctx, w, h, result.pattern, camera);
    }
  }, [
    model,
    camera,
    result,
    is3D,
    size,
    wire,
    tiles,
    current,
    overview,
    tilePaths,
  ]);
  function move(e) {
    if (!drag.current || drag.current.id !== e.pointerId) return;
    const dx = e.clientX - drag.current.x,
      dy = e.clientY - drag.current.y;
    drag.current = { id: e.pointerId, x: e.clientX, y: e.clientY };
    setCamera((c) =>
      is3D
        ? {
            ...c,
            yaw: c.yaw + dx * 0.008,
            pitch: Math.max(-1.5, Math.min(1.5, c.pitch + dy * 0.008)),
          }
        : { ...c, x: c.x + dx, y: c.y + dy },
    );
  }
  function keyboard(e) {
    if (
      ![
        "ArrowLeft",
        "ArrowRight",
        "ArrowDown",
        "ArrowUp",
        "+",
        "=",
        "-",
        "0",
      ].includes(e.key)
    )
      return;
    e.preventDefault();
    if (e.key === "0") return setCamera(initial);
    if (["+", "=", "-"].includes(e.key))
      return zoom(e.key === "-" ? 0.8 : 1.25);
    const dx = e.key === "ArrowLeft" ? -1 : e.key === "ArrowRight" ? 1 : 0,
      dy = e.key === "ArrowUp" ? -1 : e.key === "ArrowDown" ? 1 : 0;
    setCamera((c) =>
      is3D
        ? {
            ...c,
            yaw: c.yaw + dx * 0.15,
            pitch: Math.max(-1.5, Math.min(1.5, c.pitch + dy * 0.15)),
          }
        : { ...c, x: c.x + dx * 16, y: c.y + dy * 16 },
    );
  }
  return (
    <section
      className={"viewer panel" + (expanded ? " expanded" : "")}
      aria-label="プレビュー"
    >
      <div className="viewer-head">
        <div className="tabs" aria-label="表示切替">
          <button
            aria-pressed={view === "model"}
            onClick={() => changeView("model")}
          >
            <Box />
            入力モデル
          </button>
          <button
            aria-pressed={!is3D}
            disabled={busy || !mesh}
            onClick={() => changeView("net")}
          >
            <UnfoldVertical />
            展開図
          </button>
          {(band || result?.pattern.moleculeFolds) && result.fold && (
            <button
              aria-pressed={isFolded}
              onClick={() => changeView("folded")}
            >
              <Box />
              {foldedLabel}
            </button>
          )}
        </div>
        <div className="viewer-tools">
          {is3D && (
            <button
              className="icon-button"
              title="メッシュの辺を表示"
              aria-label="メッシュの辺を表示"
              aria-pressed={wire}
              onClick={() => setWire(!wire)}
            >
              <Grid2X2 />
            </button>
          )}
          <button
            className="icon-button"
            title={expanded ? "元の表示に戻す" : "プレビューを拡大"}
            aria-label={expanded ? "元の表示に戻す" : "プレビューを拡大"}
            onClick={() => setExpanded(!expanded)}
          >
            {expanded ? <X /> : <Maximize />}
          </button>
        </div>
      </div>
      <div ref={surface} className="stage" aria-busy={busy}>
        <canvas
          ref={canvas}
          tabIndex={0}
          aria-label={
            isFolded
              ? foldedLabel + "。ドラッグまたは矢印キーで回転"
              : is3D
                ? "入力モデル。ドラッグまたは矢印キーで回転"
                : "展開図。ドラッグまたは矢印キーで移動"
          }
          onKeyDown={keyboard}
          onPointerDown={(e) => {
            if (e.button !== 0) return;
            drag.current = { id: e.pointerId, x: e.clientX, y: e.clientY };
            e.currentTarget.setPointerCapture(e.pointerId);
          }}
          onPointerMove={move}
          onLostPointerCapture={() => (drag.current = null)}
          onDoubleClick={() => setCamera(initial)}
        />
        {mesh && (
          <div className="stage-label">
            <span className="stage-square" />
            {mesh.name}
          </div>
        )}
        <div className="stage-caption">
          {isFolded
            ? band
              ? "FOLDの折り後の表面 · 重なる余白は非表示"
              : "折り後の配置 · 灰は表面、青緑はひだ・余白"
            : is3D
              ? "入力メッシュの平行投影"
              : tiles
                ? overview
                  ? "用紙全体の区間配置"
                  : band
                    ? `帯の区間 ${formatNumber.format(current + 1)} / ${formatNumber.format(tiles.length)}`
                    : "反復タイルの折り線"
                : "平面図"}
        </div>
        {tileUrl && loadedTile?.url === tileUrl && loadedTile.error && (
          <div className="busy-indicator" role="alert">
            {loadedTile.error}
          </div>
        )}
        {foldUrl && folded?.url === foldUrl && folded.error && (
          <div className="busy-indicator" role="alert">
            {folded.error}
          </div>
        )}
        {(busy ||
          (foldUrl && folded?.url !== foldUrl) ||
          (tileUrl && loadedTile?.url !== tileUrl)) && (
          <div className="busy-indicator" role="status">
            <i />
            処理中…
          </div>
        )}
        <div className="view-hint">
          {is3D ? <Orbit /> : <Hand />}
          {is3D ? "ドラッグで回転" : "ドラッグで移動"}
        </div>
        <div className="zoom-controls">
          <button
            title="縮小"
            aria-label="縮小"
            disabled={camera.zoom <= 0.25}
            onClick={() => zoom(0.8)}
          >
            <Minus />
          </button>
          <output aria-label="表示倍率">
            {Math.round(camera.zoom * 100)}%
          </output>
          <button
            title="拡大"
            aria-label="拡大"
            disabled={camera.zoom >= 4}
            onClick={() => zoom(1.25)}
          >
            <Plus />
          </button>
          <button
            className="fit"
            title="全体を表示"
            aria-label="全体を表示"
            onClick={() => setCamera(initial)}
          >
            <Scan />
          </button>
        </div>
      </div>
      {band && (
        <p className="feedback" role="note">
          各区間は一枚の帯でつながります。余白は各面に重なり、180度折りの山谷と層順、折り手順は未検証です。
          {fullRows > 1 &&
            ` 各入力面には、タイルの反復だけで少なくとも${formatNumber.format(fullRows)}枚の紙が重なります。`}
        </p>
      )}
      {!is3D && tiles && (
        <div className="wrap-controls">
          {(!band || fullRows > 1) && (
            <label>
              <input
                type="checkbox"
                checked={overview}
                onChange={(e) => setOverview(e.target.checked)}
              />
              用紙全体
            </label>
          )}
          <label>
            区間{" "}
            <input
              type="number"
              min="1"
              max={tiles.length}
              disabled={overview}
              value={current + 1}
              onChange={(e) =>
                setDetail(
                  Math.min(
                    tiles.length,
                    Math.max(1, Number(e.target.value) || 1),
                  ) - 1,
                )
              }
            />{" "}
            / {formatNumber.format(tiles.length)}
          </label>
          {!overview && <span>入力面 {tiles[current].face + 1}</span>}
          {band && (
            <input
              type="range"
              aria-label="帯の表示区間"
              min="1"
              max={tiles.length}
              value={current + 1}
              disabled={overview}
              onChange={(e) => setDetail(Number(e.target.value) - 1)}
            />
          )}
        </div>
      )}
      <div className="metrics">
        {!is3D && result?.pattern.paperSize && (
          <span>
            {result.pattern.paperShape === "square"
              ? "正方形の用紙"
              : "長方形の用紙"}
            <strong>
              {result.pattern.paperSize
                .map((n) =>
                  n.toLocaleString("ja-JP", { maximumSignificantDigits: 5 }),
                )
                .join(" × ")}
              {result.pattern.unit !== "unit" ? " " + result.pattern.unit : ""}
            </strong>
          </span>
        )}
        <span>
          頂点
          <strong>
            {mesh ? formatNumber.format(mesh.vertices.length) : "—"}
          </strong>
        </span>
        <span>
          三角形
          <strong>{mesh ? formatNumber.format(mesh.faces.length) : "—"}</strong>
        </span>
        <span>
          入力形式
          <strong>{mesh?.name.split(".").at(-1).toUpperCase() || "—"}</strong>
        </span>
      </div>
      {isFolded && model?.crossings != null && (
        <div className="legend">
          赤は表面を横切るひだ（{formatNumber.format(model.crossings)} 面）。ひだ同士の干渉と層順は未検証です。
        </div>
      )}
      {!is3D && tiles && (
        <div className="legend">
          黒・灰は山谷未確定の折り線、赤は山折り、青は谷折り
        </div>
      )}
      {!is3D && result && !tiles && (
        <div className="legend">
          <span>
            <i />
            境界
          </span>
          {(result.pattern.moleculeFolds || result.pattern.tachi) && (
            <>
              <span>
                <i className="tuck-mountain" />
                ひだの山折り
              </span>
              <span>
                <i className="tuck-valley" />
                ひだの谷折り
              </span>
            </>
          )}
          {result.pattern.hasCuts && (
            <span>
              <i className="cut" />
              切断
            </span>
          )}
          <span>
            <i className="mountain" />
            山折り
          </span>
          <span>
            <i className="valley" />
            谷折り
          </span>
        </div>
      )}
    </section>
  );
}

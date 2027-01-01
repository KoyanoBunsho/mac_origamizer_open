import React, { useEffect, useRef, useState } from "react";
import { createRoot } from "react-dom/client";
import {
  AlertCircle,
  ArrowDownToLine,
  ArrowRight,
  Box,
  Check,
  ChevronDown,
  FileBox,
  FileDown,
  Info,
  Layers2,
  Monitor,
  Origami,
  Settings2,
  Upload,
  X,
} from "lucide-react";
import { Preview } from "./Preview";
import { readPattern } from "./viewport";

const defaults = {
  mode: "net",
  paper_shape: "square",
  sheet_method: "auto",
  root_face: "0",
  candidate: "",
  cuts: "",
  pleat: "",
  output_name: "",
  write_fold: true,
};
const usesBand = (method) => ["band", "strip"].includes(method);
const usesTachi = (method) => ["tachi", "tachi-map", "tachi-crimp"].includes(method);
const modes = [
  {
    id: "net",
    name: "紙模型",
    icon: Box,
    description: "切り出して組み立てる展開図を作ります。",
  },
  {
    id: "single",
    name: "一枚紙",
    icon: Origami,
    description: "紙を切らずに各面をつなぎます。",
  },
  {
    id: "guides",
    name: "ガイド",
    icon: Layers2,
    description: "切断辺と頂点の対応を補助線で示します。",
  },
];
const bytes = (n) =>
  n < 1024
    ? n + " B"
    : n < 1048576
      ? (n / 1024).toFixed(1) + " KB"
      : (n / 1048576).toFixed(1) + " MB";

async function request(url, options) {
  const response = await fetch(url, options);
  const data = await response.json();
  if (!response.ok) throw new Error(data.error || "読み込みに失敗しました。");
  return data;
}

async function loadPattern(result, signal) {
  if (result.preview) return request(result.preview, { signal });
  const svg = await fetch(result.svg, { signal });
  if (!svg.ok) throw new Error("展開図を取得できませんでした。");
  return readPattern(await svg.text());
}

function FilePanel({ mesh, file, busy, onFile, onSample }) {
  const [dragging, setDragging] = useState(false);
  const picker = useRef(null),
    depth = useRef(0);
  return (
    <section className="input-section">
      <div className="section-title">
        <FileBox />
        <h2>入力メッシュ</h2>
      </div>
      <button
        type="button"
        disabled={busy}
        className={"dropzone" + (dragging ? " dragging" : "")}
        onClick={() => picker.current.click()}
        onDragOver={(e) => e.preventDefault()}
        onDragEnter={(e) => {
          e.preventDefault();
          depth.current++;
          setDragging(true);
        }}
        onDragLeave={() => {
          if (--depth.current <= 0) setDragging(false);
        }}
        onDrop={(e) => {
          e.preventDefault();
          depth.current = 0;
          setDragging(false);
          if (!busy && e.dataTransfer.files[0]) onFile(e.dataTransfer.files[0]);
        }}
      >
        <span className="upload-icon">
          <Upload />
        </span>
        <span>
          <b>ファイルを選択</b> またはドロップ
        </span>
        <small>OBJ / STL</small>
      </button>
      <input
        ref={picker}
        className="sr-only"
        type="file"
        accept=".obj,.stl"
        aria-label="メッシュファイル"
        onChange={(e) => {
          const next = e.target.files[0];
          e.target.value = "";
          if (next) onFile(next);
        }}
      />
      {mesh && (
        <div className="selected-file">
          <div className="file-icon">
            <Box />
          </div>
          <div>
            <strong title={mesh.name}>{mesh.name}</strong>
            <small>
              {file ? "" : "サンプル · "}
              {bytes(mesh.size)}
            </small>
          </div>
          <Check className="file-check" aria-label="読込済み" />
        </div>
      )}
      <label className="sample-chooser">
        サンプル
        <select
          aria-label="サンプル"
          disabled={busy}
          value={file ? "" : mesh?.name.split(".")[0] || "crane"}
          onChange={(e) => onSample(e.target.value)}
        >
          {file && <option value="">選択してください</option>}
          <option value="crane">折り鶴</option>
          <option value="cube">立方体</option>
          <option value="tetrahedron">正四面体</option>
          <option value="bunny">Stanford Bunny</option>
        </select>
      </label>
    </section>
  );
}

function Settings({ values, setValue, busy, formRef, onGenerate }) {
  const [advanced, setAdvanced] = useState(false);
  const current = modes.find((m) => m.id === values.mode);
  const tachi = values.mode === "single" && usesTachi(values.sheet_method);
  function field(key, label, props = {}) {
    return (
      <label className="field" key={key}>
        <span>{label}</span>
        <input
          value={values[key]}
          onChange={(e) => setValue(key, e.target.value)}
          {...props}
        />
      </label>
    );
  }
  return (
    <form
      id="settings"
      ref={formRef}
      onSubmit={(e) => {
        e.preventDefault();
        onGenerate();
      }}
    >
      <fieldset disabled={busy}>
        <div className="section-title">
          <Settings2 />
          <h2>展開設定</h2>
        </div>
        <label className="field-label" id="mode-label">
          展開モード
        </label>
        <div className="mode-bar" role="group" aria-labelledby="mode-label">
          {modes.map((m) => (
            <button
              type="button"
              key={m.id}
              aria-pressed={m.id === values.mode}
              onClick={() => setValue("mode", m.id)}
            >
              <m.icon />
              {m.name}
            </button>
          ))}
        </div>
        <p className="mode-hint">{current.description}</p>
        {values.mode === "single" && (
          <>
            <label className="field">
              <span>用紙の形</span>
              <select
                value={values.paper_shape}
                disabled={tachi}
                onChange={(e) => setValue("paper_shape", e.target.value)}
              >
                <option value="square">正方形</option>
                <option value="rectangle">長方形</option>
                <option value="convex">形状に合わせた凸多角形</option>
              </select>
            </label>
            <label className="field">
              <span>余白の折り方</span>
              <select
                value={values.sheet_method}
                onChange={(e) => setValue("sheet_method", e.target.value)}
              >
                <option value="auto">自動（内側折り込みを優先）</option>
                <option value="tachi-map">舘方式 2010（平面配置）</option>
                <option value="tachi-crimp">舘方式を応用（ひだの立体配置）</option>
                <option value="tachi">舘方式 2010（立体検証）</option>
                <option value="tucks">コンパクトな内側折り込み</option>
                {(tachi || values.paper_shape !== "convex") && (
                  <>
                    <option value="band">一枚の帯で全体をつなぐ</option>
                    <option value="strip">帯をつないで裏へ折る</option>
                  </>
                )}
              </select>
            </label>
            {tachi && (
              <p className="mode-hint">
                {values.sheet_method === "tachi-map"
                  ? "面とボロノイ図を凸多角形の用紙に配置します。ひだの調整前で、立体に折れるかは未検証です。"
                  : values.sheet_method === "tachi-crimp"
                    ? "ひだの辺長と折り角を検査します。表面を突き抜けるひだが残る場合も出力する実験用の配置です。"
                    : "閉じた凸多面体用です。折り角から立体を復元できた場合だけ出力します。"}
              </p>
            )}
            {values.sheet_method === "band" && (
              <p className="mode-hint">
                余白を各面に重ねます。180度折りの山谷と層順は未確定です。
                {values.paper_shape === "square" &&
                  "正方形は帯を蛇腹に反復します。FOLDの標準フレームは帯1本分です。"}
              </p>
            )}
            {values.sheet_method === "strip" && (
              <p className="mode-hint">
                隣り合う面を帯でつなぎ、余白を裏に折ります。一部は表面にも重なります。層の順序と折り手順は未検証です。
              </p>
            )}
          </>
        )}
        {field("root_face", "ルート面", {
          type: "number",
          min: 0,
          step: 1,
          required: true,
        })}
        <button
          type="button"
          className="advanced-toggle"
          aria-expanded={advanced}
          aria-controls="advanced"
          onClick={() => setAdvanced(!advanced)}
        >
          <span>
            <Settings2 />
            詳細設定
          </span>
          <ChevronDown className={advanced ? "rotated" : ""} />
        </button>
        <div id="advanced" hidden={!advanced}>
          {!(values.mode === "single" && usesBand(values.sheet_method)) && (
            <>
              {field(
                "candidate",
                tachi ? "切れ目の枝を短くする回数" : "展開候補",
                {
                  type: "number",
                  min: 0,
                  step: 1,
                  placeholder: "自動選択",
                },
              )}
              {field("cuts", "固定する切断辺", { placeholder: "例  0-3, 2-5" })}
              {values.mode === "single" &&
                !tachi &&
                field("pleat", "辺tuckと幅", { placeholder: "例  0-2:0.1" })}
            </>
          )}
          {field("output_name", "出力ファイル名", {
            placeholder: "入力名を使用",
          })}
        </div>
        <div className="output-section">
          <span className="field-label">出力形式</span>
          <div className="format-row">
            <span className="fixed-format">
              <span>
                <Check />
              </span>
              SVG
            </span>
            <label className="format">
              <input
                type="checkbox"
                checked={values.write_fold}
                onChange={(e) => setValue("write_fold", e.target.checked)}
              />
              FOLD
            </label>
          </div>
        </div>
      </fieldset>
      <button className="generate" type="submit" disabled={busy}>
        {busy
          ? "処理中…"
          : values.mode === "single" && values.sheet_method === "tachi-map"
            ? "平面配置を生成"
            : "展開図を生成"}
        <ArrowRight />
      </button>
    </form>
  );
}

function Downloads({ result }) {
  const [open, setOpen] = useState(false),
    menu = useRef(null);
  useEffect(() => {
    if (!open) return;
    function dismiss(e) {
      if (!menu.current?.contains(e.target) || e.key === "Escape")
        setOpen(false);
    }
    document.addEventListener("pointerdown", dismiss);
    document.addEventListener("keydown", dismiss);
    return () => {
      document.removeEventListener("pointerdown", dismiss);
      document.removeEventListener("keydown", dismiss);
    };
  }, [open]);
  return (
    <div ref={menu} className="downloads">
      <button
        className="export-button"
        disabled={!result}
        aria-expanded={open}
        title={
          result ? "生成したファイルを保存" : "展開図を生成すると保存できます"
        }
        onClick={() => setOpen(!open)}
      >
        <ArrowDownToLine />
        書き出し
        <ChevronDown />
      </button>
      {result && open && (
        <div className="download-menu">
          {["svg", "fold"]
            .filter((k) => result[k])
            .map((k) => (
              <a
                key={k}
                download={result.name + "." + k}
                href={result[k]}
                onClick={() => setOpen(false)}
              >
                <FileDown />
                {k === "fold" && result.pattern.tiles
                  ? result.pattern.band
                    ? "FOLD（帯1本分）"
                    : "FOLD（反復タイル）"
                  : k.toUpperCase()}
                を保存
              </a>
            ))}
        </div>
      )}
    </div>
  );
}

function Editor() {
  const [mesh, setMesh] = useState(null),
    [file, setFile] = useState(null),
    [values, setValues] = useState(defaults);
  const [result, setResult] = useState(null),
    [view, setView] = useState("model"),
    [busy, setBusy] = useState(true);
  const [error, setError] = useState(""),
    [warningsOpen, setWarningsOpen] = useState(false);
  const form = useRef(null),
    pending = useRef(null);
  async function load(next, sample = "crane", saved = null) {
    if (next && !/\.(obj|stl)$/i.test(next.name)) {
      setError("OBJまたはSTLファイルを選んでください。");
      return;
    }
    pending.current?.abort();
    const task = new AbortController();
    pending.current = task;
    setBusy(true);
    setError("");
    try {
      let data;
      if (next) {
        const body = new FormData();
        body.append("mesh", next);
        data = await request("/api/mesh", {
          method: "POST",
          body,
          signal: task.signal,
        });
        data.name = next.name;
      } else
        data = await request("/api/sample/" + sample, { signal: task.signal });
      if (task.signal.aborted) return;
      setMesh(data);
      setFile(next);
      setView("model");
      setResult(null);
      setValues(
        !next && sample !== "crane"
          ? {
              ...defaults,
              mode: "single",
              paper_shape:
                sample === "bunny" ? "rectangle" : defaults.paper_shape,
              sheet_method: sample === "bunny" ? "band" : defaults.sheet_method,
              ...(sample === "bunny" && data.tachiAvailable
                ? {
                    sheet_method: "tachi-crimp",
                    paper_shape: "convex",
                    root_face: "1200",
                    candidate: "51",
                  }
                : {}),
            }
          : defaults,
      );
      setWarningsOpen(false);
      if (saved) {
        const generated = await request(
          "/api/results/" + encodeURIComponent(saved),
          { signal: task.signal },
        );
        const pattern = await loadPattern(generated, task.signal);
        if (task.signal.aborted) return;
        if (pattern.tiles || pattern.tachi)
          setValues((v) => ({
            ...v,
            mode: "single",
            paper_shape: pattern.paperShape,
            sheet_method: pattern.tachi || (pattern.band ? "band" : "strip"),
          }));
        setResult({
          ...generated,
          pattern,
          warnings: pattern.notes ? [pattern.notes] : data.warnings,
        });
        setView("net");
      }
    } catch (e) {
      if (!task.signal.aborted) setError(e.message);
    } finally {
      if (!task.signal.aborted) setBusy(false);
    }
  }
  useEffect(() => {
    const query = new URLSearchParams(window.location.search);
    const sample = query.get("sample");
    load(
      null,
      ["cube", "tetrahedron", "bunny"].includes(sample) ? sample : "crane",
      query.get("result"),
    );
    return () => pending.current?.abort();
  }, []);
  function update(key, value) {
    setValues((v) => ({
      ...v,
      [key]: value,
      ...(key === "mode" && usesTachi(v.sheet_method) ? { candidate: "" } : {}),
      ...(key === "sheet_method" &&
      usesBand(value) &&
      v.paper_shape === "convex"
        ? { paper_shape: "rectangle" }
        : {}),
      ...(key === "sheet_method" && usesTachi(value)
        ? { paper_shape: "convex" }
        : {}),
      ...(key === "sheet_method" &&
      usesTachi(v.sheet_method) !== usesTachi(value)
        ? { candidate: "" }
        : {}),
      ...(key === "paper_shape" &&
      value === "convex" &&
      usesBand(v.sheet_method)
        ? { sheet_method: "tucks" }
        : {}),
    }));
    setResult(null);
    setView("model");
    setError("");
  }
  async function generate() {
    if (!mesh || busy || !form.current.reportValidity()) return;
    setBusy(true);
    setError("");
    setWarningsOpen(false);
    try {
      const data = new FormData();
      if (file) data.append("mesh", file);
      else data.append("sample", mesh.name.split(".")[0]);
      for (const [k, v] of Object.entries(values)) {
        if (k === "pleat" && usesTachi(values.sheet_method)) continue;
        if (
          values.mode === "single" &&
          usesBand(values.sheet_method) &&
          ["candidate", "pleat", "cuts"].includes(k)
        )
          continue;
        if (k === "write_fold") {
          if (v) data.append(k, "on");
        } else if (k !== "pleat" || values.mode === "single") data.append(k, v);
      }
      const generated = await request("/api/generate", {
        method: "POST",
        body: data,
      });
      const pattern = await loadPattern(generated);
      setResult({ ...generated, pattern });
      setView("net");
    } catch (e) {
      setError(e.message);
    } finally {
      setBusy(false);
    }
  }
  const warnings = result?.warnings || mesh?.warnings || [];
  return (
    <>
      <header className="app-header">
        <div className="header-inner">
          <div className="brand">
            <span className="brand-glyph">
              <Origami />
            </span>
            <span>
              Origamizer <em>Open</em>
            </span>
          </div>
          <div className="local">
            <span />
            ローカル環境
            <Monitor />
          </div>
        </div>
      </header>
      <main>
        <div className="page-heading">
          <h1>ワークスペース</h1>
          <Downloads key={result?.svg || "empty"} result={result} />
        </div>
        <div className="workspace">
          <aside className="inspector panel">
            <FilePanel
              mesh={mesh}
              file={file}
              busy={busy}
              onFile={load}
              onSample={(sample) => load(null, sample)}
            />
            <Settings
              values={values}
              setValue={update}
              busy={busy || !mesh}
              formRef={form}
              onGenerate={generate}
            />
          </aside>
          <div className="preview-column">
            <Preview
              mesh={mesh}
              result={result}
              view={view}
              busy={busy}
              changeView={(next) => {
                if (next === "net" && !result) generate();
                else setView(next);
              }}
            />
            {error && (
              <div className="feedback error" role="alert">
                <AlertCircle />
                <div>
                  <strong>処理を完了できませんでした</strong>
                  <p>{error}</p>
                  {!mesh && (
                    <button onClick={() => load(null)}>サンプルを再読込</button>
                  )}
                </div>
                <button
                  aria-label="エラーを閉じる"
                  className="icon-button"
                  onClick={() => setError("")}
                >
                  <X />
                </button>
              </div>
            )}
            {warnings.length > 0 && (
              <div className="feedback">
                <button
                  className="warning-button"
                  aria-expanded={warningsOpen}
                  onClick={() => setWarningsOpen(!warningsOpen)}
                >
                  <Info />
                  メッシュの診断<span>{warnings.length}</span>
                  <ChevronDown className={warningsOpen ? "rotated" : ""} />
                </button>
                {warningsOpen && (
                  <ul>
                    {warnings.map((w, i) => (
                      <li key={i}>{w}</li>
                    ))}
                  </ul>
                )}
              </div>
            )}
            <div className="status-line" role="status">
              <span className={"status-dot" + (busy ? " waiting" : "")} />
              {busy
                ? "処理中"
                : error
                  ? "操作待ち"
                  : result
                    ? "展開図を生成しました"
                    : mesh
                      ? "メッシュを読み込みました"
                      : "ファイルを選択してください"}
            </div>
          </div>
        </div>
      </main>
    </>
  );
}

createRoot(document.getElementById("root")).render(<Editor />);

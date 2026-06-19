# mac-origamizer-open

`mac-origamizer-open` is a small, MIT-licensed, macOS-friendly starter implementation inspired by Origamizer-style workflows.

It reads an OBJ or STL mesh, unfolds a triangular face graph into a 2D paper net, and exports a crease-pattern SVG and optional FOLD JSON file.

This is **not** a full reimplementation of Tomohiro Tachi's Origamizer algorithm. The real Origamizer system includes advanced tuck/molecule generation for folding arbitrary polyhedra. This project is deliberately smaller and open: it is a practical base that can be extended.

## Features

- Runs on macOS with the system Python 3 or Homebrew Python.
- No required third-party dependencies.
- Reads `.obj` and `.stl` files.
- Triangulates polygonal OBJ faces using a simple fan method.
- Builds a face spanning tree and unfolds the mesh into a net.
- Marks crease types:
  - black solid: boundary
  - black dashed: cut
  - red: mountain
  - blue: valley
  - gray: flat
- Writes `.svg` for viewing/printing/cutting.
- Writes `.fold` JSON for origami software pipelines.
- Optional experimental tucking output for visualizing where cut pairs and
  vertex copies should become tuck molecules.
- Includes a tiny Tkinter GUI for Mac.
- If your Python has no Tkinter support, automatically falls back to a browser-based local web GUI.

## Install / run on Mac

From this folder:

```bash
poetry run python -m mac_origamizer.cli samples/tetrahedron.obj -o tetrahedron.svg --fold tetrahedron.fold
open tetrahedron.svg
```

Or use the GUI:

```bash
poetry run python -m mac_origamizer.gui
```

If you use pyenv and see `ModuleNotFoundError: No module named '_tkinter'`, the same command now falls back to the browser GUI automatically. You can also launch the browser GUI directly:

```bash
poetry run python -m mac_origamizer.web_gui
```

Optional editable install:

```bash
poetry run python -m pip install -e .
mac-origamizer samples/cube.obj -o cube.svg --fold cube.fold
mac-origamizer-gui
```

## Example

```bash
poetry run python -m mac_origamizer.cli samples/cube.obj -o cube.svg --fold cube.fold
open cube.svg
```

Experimental tucking molecule visualization:

```bash
poetry run python -m mac_origamizer.cli samples/cube.obj -o cube_tuck.svg --fold cube_tuck.fold --experimental-tucks
open cube_tuck.svg
```

Molecule mesh diagnostics:

```bash
poetry run python -m mac_origamizer.cli samples/cube.obj -o cube.svg --molecule-report
```

## Algorithm used in this starter version

This implementation currently generates a simple spanning-tree net. It is useful
for inspection, printing, and extension work, but it is not the complete
Origamizer algorithm.

1. Load an OBJ or STL mesh.
2. Convert every face to triangles.
   - OBJ polygon faces are triangulated with a simple fan method.
   - STL triangles are read directly.
3. Run a lightweight face-orientation pass so neighboring triangles are more
   consistently wound.
4. Build edge-to-face adjacency from the triangular mesh.
5. Choose a root face, defaulting to face `0`.
6. Build a deterministic breadth-first spanning tree across adjacent faces.
   Tree edges become fold hinges; mesh edges outside the tree become cuts.
7. Place the root triangle in 2D using its original 3D edge lengths.
8. Walk the spanning tree. For each child face, place its third vertex across
   the shared edge on the opposite side from the already placed triangle.
9. Classify crease segments:
   - single-face edges are `boundary`
   - spanning-tree shared edges are `mountain`, `valley`, or `flat`
   - non-tree shared edges are `cut`
10. Export the resulting 2D net as SVG and, optionally, FOLD JSON.

This produces a useful paper net, but it does not yet guarantee non-overlap for arbitrary meshes and does not synthesize Origamizer-like tuck molecules.

If `--experimental-tucks` is enabled, paired `cut` copies are replaced with
simple edge-tucking bridge guides, and multiple 2D copies of the same original
mesh vertex are connected with provisional vertex-tucking molecule guides. This
is a visual and data-structure step toward tucking molecules, not a complete
solution of the equality/inequality constraints in Tachi's paper.

If `--molecule-report` is enabled, the CLI reports how many surface polygons,
edge molecule candidates, and vertex molecule candidates were detected from the
current net.

## 改善すべき点

現在のコードで未完成または改善優先度が高い部分は次の通りです。

1. **面の重なり検出と解消**
   - 現在はBFSのスパニングツリーに沿って機械的に展開します。
   - 任意のメッシュで2D展開図の三角形同士が重ならない保証はありません。
   - 改善するなら、三角形ポリゴン交差判定、衝突時の切断辺変更、複数候補探索が必要です。

2. **切断線の最適化**
   - 現在の切断線は「スパニングツリーに含まれなかった共有辺」です。
   - 見た目、組み立てやすさ、部品の細長さ、重なり回避を考慮していません。
   - 最小コスト全域木、ランダム探索、局所探索、ユーザー指定の固定カットなどを追加すると実用性が上がります。

3. **本来のOrigamizer的なtuck/molecule生成**
   - 本プロジェクトはポリヘドラルな紙模型ネット生成に近く、Tomohiro Tachi氏のOrigamizerの中核であるtuck/molecule構成は未実装です。
   - 任意多面体を1枚の紙で折るための分子配置、余白領域設計、山谷割り当ての幾何制約解決が必要です。

4. **山折り/谷折り判定の厳密化**
   - `signed_dihedral` は可視化用の安定した符号付けで、物理的に完全な折り方向判定ではありません。
   - 面の向き、紙の表裏、展開時の反転を含めて一貫した割り当てにする必要があります。

5. **メッシュ品質への対応**
   - 非多様体辺、穴、重複頂点、ゼロ面積三角形、自己交差、法線不整合への診断・修復は限定的です。
   - 読み込み時の検証、頂点マージ、孤立成分の扱い、エラー表示を強化すると安定します。

6. **FOLD出力の拡充**
   - 現在は基本的な `vertices_coords`、`edges_vertices`、`edges_assignment`、`faces_vertices` を出力します。
   - 単位、フレーム情報、面/辺メタデータ、インポート/ラウンドトリップ検証を追加すると他ツール連携が改善します。

7. **GUI/UXの改善**
   - Tkinter GUIと簡易Web GUIは最小限です。
   - SVGプレビュー、警告の詳細表示、root face選択、カット線候補選択、出力先管理、進捗表示があると使いやすくなります。

8. **テストの拡充**
   - 現在のテストはテトラヘドロンの基本出力確認が中心です。
   - OBJ/STL読み込み、法線修正、切断線分類、FOLD仕様、重なり検出、異常メッシュの失敗ケースを追加すべきです。

## 論文のOrigamizerとの差分

Tomohiro Tachi, "Origamizing Polyhedral Surfaces" の方法と比べると、このリポジトリはまだ最初のごく一部だけを実装しています。現在の `cut` は紙を実際に切る線に近く、論文でいう「切らずに余白をtuckとして裏側へ隠す」処理にはなっていません。

論文側の大きな流れは次の通りです。

1. 入力多面体を、必要ならcutlineで位相的なdiskにする。
2. 表面ポリゴンを平面上に合同に配置する。
3. 隣接ポリゴンの間に edge-tucking molecule を入れる。
4. 頂点周りに vertex-tucking molecule を入れる。
5. molecule mesh 全体が凸な紙領域をタイルし、重ならず、妥当なcrease patternを持つようにする。
6. 角度変数 `theta` と幅変数 `w` に対する等式・不等式を解く。
7. 必要なら edge splitting でtuck moleculeを細分化し、条件を満たしやすくする。
8. Voronoi folding、crimp fold、sink fold などを使ってtuckを裏側に隠す。

現在の実装との対応は次の通りです。

- 実装済み
  - OBJ/STL読み込み
  - 三角形化
  - 面隣接グラフ作成
  - ルート面からの単純な2D展開
  - tree edgeをfold、non-tree edgeをcutとしてSVG/FOLD出力
  - surface polygon / edge molecule / vertex molecule の実験的なデータ構造化
  - 実験的な edge-tucking bridge へのcut pair置換
  - 実験的な vertex-tucking molecule guide の生成
- 未実装
  - polygonal schemaとしてのcutline編集
  - 表面ポリゴン間のgap生成
  - edge-tucking molecule
  - vertex-tucking molecule
  - molecule mesh
  - `theta` / `w` の等式制約と不等式制約
  - two-step mapping
  - remapping
  - edge splitting
  - tuck proxy
  - Voronoi foldingによるvertex moleculeのcrease生成
  - crimp/sink foldを含む3D側の妥当性チェック

したがって、現状の出力は「切らない折り紙」ではなく、「切って組み立てる展開図」に近いです。

## 切らないOrigamizerへ近づける実装順

一気に論文全体を実装するより、次の順で段階的に進めるのが現実的です。

1. **データ構造を分ける**
   - surface mesh、molecule mesh、crease patternを別の構造として定義する。
   - 現在の `Face2D` / `CreaseSegment` だけではtucking moleculeを表現しきれません。

2. **cutではなくgapを作る**
   - 隣接面を完全に共有辺で貼るのではなく、対応する辺同士の間に四角形領域を挿入する。
   - これが edge-tucking molecule の土台になります。
   - 現在の `--experimental-tucks` は、既存のcut pair同士をbridgeでつなぎ、頂点コピーを暫定的なvertex molecule guideで結ぶ段階です。

3. **edge-tucking moleculeの最小実装**
   - 論文の対称な等脚台形ケースに限定する。
   - 対応する2本の辺を1本の谷折り軸で重ねるcreaseを生成する。

4. **vertex-tucking moleculeの最小実装**
   - 頂点周りのgapをN角形として作る。
   - まずは凸なvertex moleculeだけを対象にし、Voronoi diagramベースのcreaseを生成する。
   - 現在は頂点コピーを角度順に結び、中心への山折りガイドを出す暫定版です。次にVoronoi diagramベースへ置き換える必要があります。

5. **2D妥当性チェック**
   - molecule meshの自己交差、edge moleculeの反転、vertex moleculeの非凸化を検出する。
   - 最初は「検出して失敗する」だけでもよいです。

6. **two-step mapping**
   - 角度 `theta` を先に解き、次に幅 `w` を解く構成にする。
   - 論文の等式制約を線形代数で扱うため、ここからは `numpy` などの依存導入を検討すべきです。

7. **不等式制約の最適化**
   - `theta` と `w` の範囲条件、凸性条件、境界条件をペナルティ関数で解く。
   - 失敗時はユーザーがcutlineや幅を編集できる余地を残す。

8. **edge splitting**
   - 条件を満たせないedge-tucking moleculeをdigonで分割する。
   - これにより局所的にtuckを細くし、crease干渉やtuck幅制約を緩和する。

9. **GUIでの対話編集**
   - 論文のシステムと同様、完全自動だけでなく、cutline移動、molecule幅調整、分割/結合をGUIで触れるようにする。

最初の実装ターゲットとしては、閉じた任意メッシュではなく、数枚の三角形からなるdisk状メッシュに限定して edge-tucking molecule と vertex-tucking molecule を出すところから始めるのが安全です。

## ファイル構成と役割

- `mac_origamizer/geometry.py`
  - 2D/3Dベクトル、距離、外積、三角形の第三点配置、法線、符号付き二面角などの幾何ユーティリティ。
- `mac_origamizer/mesh.py`
  - `Mesh` データ構造、OBJ/STL読み込み、OBJ多角形面の三角形分割、辺と面の隣接表作成、簡易的な法線向き補正。
- `mac_origamizer/unfold.py`
  - メッシュを2D展開図に変換する中心処理。面のスパニングツリー作成、2D三角形配置、crease/cut/boundary分類を行う。
- `mac_origamizer/molecules.py`
  - 現在の2D netから、実験的な `SurfacePolygon2D`、`EdgeTuckingMolecule2D`、`VertexTuckingMolecule2D`、`MoleculeMesh2D` を構築する。
- `mac_origamizer/tucking.py`
  - molecule meshからedge/vertex tucking guideのcreaseを生成する実験的な処理。
- `mac_origamizer/exporters.py`
  - `UnfoldedPattern` をSVGとFOLD JSONへ書き出す。SVG線種とFOLD assignmentの対応もここで定義する。
- `mac_origamizer/cli.py`
  - コマンドライン入口。入力メッシュを読み込み、展開し、SVG/FOLDを書き出す。
- `mac_origamizer/gui.py`
  - macOS向けの簡易Tkinter GUI。Tkinterが使えない場合はWeb GUIへフォールバックする。
- `mac_origamizer/web_gui.py`
  - 依存パッケージなしのローカルHTTP GUI。アップロードされたOBJ/STLを `uploads/` に保存し、結果を `outputs/` に書き出す。
- `mac_origamizer/__init__.py`
  - Pythonパッケージ初期化ファイル。
- `tests/test_basic.py`
  - テトラヘドロンを読み込み、展開、SVG/FOLD出力まで通ることを確認する最小テスト。
- `samples/`
  - 動作確認用のサンプルOBJファイル。
- `outputs/`
  - Web GUIなどで生成されたSVG/FOLD出力先。
- `uploads/`
  - Web GUIでアップロードされたOBJ/STLの保存先。
- `Run_GUI.command`
  - macOSでGUIをダブルクリック起動するためのスクリプト。
- `Run_Web_GUI.command`
  - macOSでWeb GUIをダブルクリック起動するためのスクリプト。
- `INSTALL_MAC.md`
  - macOS向けの起動手順とTkinterなし環境への補足。
- `pyproject.toml`
  - パッケージ設定、Pythonバージョン、CLIエントリポイント定義。
- `poetry.lock`
  - Poetryで管理する場合のロックファイル。
- `LICENSE`
  - MITライセンス本文。

## Development roadmap

Possible next steps:

- Implement overlap detection and an overlap-aware cut-tree search.
- Add cut-tree optimization for cleaner and easier-to-assemble layouts.
- Add FOLD import/export roundtripping tests.
- Add DXF export.
- Add real Origamizer-inspired tuck/molecule construction.
- Add a SwiftUI wrapper or a bundled `.app` using `py2app`/Briefcase.
- Add stronger mesh repair, validation, and normal-orientation tools.

## License

MIT License. See `LICENSE`.

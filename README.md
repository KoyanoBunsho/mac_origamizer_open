# mac-origamizer-open

`mac-origamizer-open` is a small, MIT-licensed, macOS-friendly starter implementation inspired by Origamizer-style workflows.

It reads an OBJ or STL mesh, unfolds a triangular face graph into a 2D paper net, and exports a crease-pattern SVG and optional FOLD JSON file.

The default mode makes cut-and-assemble nets. The single-sheet mode can generate an uncut square, rectangle or convex polygon with creases for the model and the folded margins. The default modes run on Python 3.10+ with the standard library. The experimental Tachi 2010 solvers use the optional `tachi` dependencies.

## Features

- OBJ polygons and ASCII/binary STL, with vertex welding, winding repair and mesh diagnostics.
- Reproducible, overlap-aware layout search with user-selected seams, root face and candidate index.
- SVG preview and FOLD import/export with crease angles, coordinate units and source identifiers.
- Single-sheet tuck construction with a 3D folded FOLD frame.
- Tkinter desktop GUI and local browser GUI.

## Install / run on Mac

From this folder:

```bash
python3 -m mac_origamizer.cli samples/tetrahedron.obj -o tetrahedron.svg --fold tetrahedron.fold
open tetrahedron.svg
```

Or use the GUI:

```bash
python3 -m mac_origamizer.gui
```

If you use pyenv and see `ModuleNotFoundError: No module named '_tkinter'`, the same command now falls back to the browser GUI automatically. You can also launch the local React editor directly:

```bash
python3 -m mac_origamizer.web_gui
```

ブラウザ版では、折り鶴のサンプルをドラッグして回転できます。OBJ/STLをドロップし、「展開図を生成」を押すと、同じ画面で折り線を確認できます。「書き出し」からSVGとFOLDを保存できます。Reactは同梱しており、起動にNode.jsやインターネット接続は不要です。

Optional editable install:

```bash
python3 -m pip install -e .
mac-origamizer samples/cube.obj -o cube.svg --fold cube.fold
mac-origamizer-gui
```

## Example

```bash
python3 -m mac_origamizer.cli samples/cube.obj -o cube.svg --fold cube.fold
open cube.svg
```

To keep edge `0-2` as a cut and compare 12 layouts, run the following command. Vertex indices start at zero after duplicate vertices are merged.

```bash
python3 -m mac_origamizer.cli samples/cube.obj --cut 0-2 --candidates 12 -o cube_cut.svg
```

Experimental tucking molecule visualization:

```bash
python3 -m mac_origamizer.cli samples/cube.obj -o cube_tuck.svg --fold cube_tuck.fold --experimental-tucks
open cube_tuck.svg
```

Molecule mesh diagnostics:

```bash
python3 -m mac_origamizer.cli samples/cube.obj -o cube.svg --molecule-report
```

## 正方形の一枚紙で立方体を折る展開図

ブラウザ版でサンプルの「立方体」を選ぶと、「一枚紙」と「正方形」が選択されます。「展開図を生成」を押すと、用紙の四隅まで余白の折り線を確認できます。同じ展開図をコマンドラインでも生成できます。

```bash
python3 -m mac_origamizer.cli samples/cube.obj -o cube_sheet.svg --fold cube_sheet.fold --paper square
open cube_sheet.svg
```

一辺2の立方体のサンプルでは、一辺8の正方形を使います。黒の実線が用紙の外周、赤・橙が山折り、青・青緑が谷折りです。FOLDファイルのフレーム0は平面の展開図、フレーム1は同じ頂点を使った折り後の3D形状です。長方形には `--paper rectangle`、モデルに合わせた凸多角形には `--paper convex` を指定します。

特定のヒンジにひだを入れるには、`--single-sheet` と併せて `--pleat U-V:WIDTH` で辺と幅を指定します。幅の単位は入力メッシュの座標と同じです。

## 2017年の Origamizer に関連する厳密解法

`--sheet-method exact` は入力の円板が直接凸多角形に展開できたとき、表面積と等しい最小面積の紙を返します。直線 brook の分割と固定領域の bank 被覆は Python API から個別に使えます。[適用条件、検証結果、Bunny の円弧分割の実験](docs/exact.md)と[面片数の下界の証明](docs/output-size.tex)を参照してください。

```bash
python3 -m mac_origamizer.cli samples/direct-strip.obj --sheet-method exact --paper rectangle -o direct-strip.svg --fold direct-strip.fold
python3 -m scripts.verify_exact --export-dir build/exact
```

2行目では NumPy と SciPy を使い、Bunny の切断後の形状を検査して平面図を出力します。

### 折り線図を作らずに必要な面積を調べる

任意の凸多角形の紙を対象に、指定した切断と許容誤差で表面積を達成できるか調べます。面積の下界と、予算に対する判定も JSON で返します。判定に必要な根拠が足りない場合は `UNKNOWN` を返します。

```bash
python3 -m mac_origamizer.origamizer_value samples/corner-value.json --budget 3.63617
python3 -m scripts.verify_value --epsilon 1/10000 --budget 0.05659
```

2行目は同梱の Bunny を検査します。[入力形式と検証手順](docs/origamizer-value.md)と[面積下界と出力長の証明](docs/origamizer-value.tex)を参照してください。

### 格子閉路からの帰着と Lean 4 による検証

格子グラフから四角形の目標曲面を生成し、4×4格子の有限例を検査できます。[強 NP 困難性の証明案](docs/origamizer-hardness.tex)では、面分割を指定した円板の静的な折り状態を対象に、紙全体の層順と有効境界を構成します。Lean では下部の長方形群について、閉路の存在と面積判定の同値性を証明しました。上部の経路と目標の条件を与えると、五角形全体の区分等長写像と櫛形の単純閉曲線を構成し、その内部からの被覆を含む面積判定まで証明できます。全入力での目標の構成、層順と非貫通性、計算量理論との接続は未形式化です。

```bash
python3 -m scripts.verify_grid
python3 -m scripts.verify_grid_lean
python3 -m mac_origamizer.origamizer_grid --example --ratio 1e-30 --audit-yes
```

3行目は3×2格子から目標を生成し、許容誤差の直径に対する比を指定値未満にします。閉路と櫛形の有効境界も検査します。この目標では、面積予算を満たすには格子間隔の半分以上の許容誤差が必要です。[再現手順と Lean の証明範囲](docs/origamizer-grid.md)、[水平投影への帰着](docs/origamizer-grid.tex)、[直径比の上界と最短辺に対する下界](docs/origamizer-small-epsilon.tex)を参照してください。

## 舘知宏氏の Origamizer の再現状況

同梱の `samples/bunny-tachi.html` をブラウザで開くと、オフラインで入力モデルと平面図を見比べられます。ウサギの面をクリックすると、対応する三角形が平面図で拡大されます。SVG と FOLD もページから保存できます。

[舘、2010年、Origamizing Polyhedral Surfaces の第3〜8節](https://tsg.ne.jp/TT/cg/OrigamizingPolyhedralSurfaces_tachi_IEEETVCG.pdf#page=4)に沿って、面の配置と折り込みの生成を実装しています。数値計算には NumPy と SciPy を使います。

```bash
python3 -m pip install -e '.[tachi]'
python3 -m mac_origamizer.cli mac_origamizer/static/bunny.obj --sheet-method tachi-map --root-face 1200 --candidate 51 -o bunny_map.svg --fold bunny_map.fold
python3 -m mac_origamizer.cli mac_origamizer/static/bunny.obj --sheet-method tachi-crimp --root-face 1200 --candidate 51 -o bunny_crimp.svg --fold bunny_crimp.fold
python3 -m scripts.verify_bunny --fold bunny_crimp.fold
python3 -m scripts.bunny_viewer bunny_crimp.fold
python3 -m mac_origamizer.cli samples/tetrahedron.obj --sheet-method tachi -o tetra_tachi.svg --fold tetra_tachi.fold
```

**平面配置**（`tachi-map`）では、凸多角形の紙に元の三角形、辺の折り込み、頂点の折り込みを配置します。薄い青が元の三角形です。SVG と FOLD の山谷はひだによる角度調整前の案です。FOLD の `faces_mo:surface` に入力の面番号を保存し、未確定の角度は `null` にします。3D フレームは含みません。

`scripts.bunny_viewer` は FOLD と同じ場所に単体 HTML を生成します。「交差箇所を拡大」で該当するひだを順に確認できます。「正方形の余白」は余白だけを裏へ折るための参考図です。ダウンロードする SVG と FOLD には凸多角形の本体を収録しています。

**ひだの立体配置**（`tachi-crimp`）は、NumPy と SciPy がある環境でブラウザの「Stanford Bunny」を選んだときの既定値です。舘氏の方法を応用し、ボロノイ図の交点ごとに折り込み方向を最適化します。角度が不足する辺や中央のひだが表面を横切る辺を再分割し、角度を縮める折り線を追加します。頂点付近では沈め折りを試し、表面を横切る三角形が減る場合に採用します。交点ごとに方向を変える点と沈め折りの選び方は本実装独自の近似です。

**干渉が残る場合も実験用の FOLD を出力します。** 折り角から座標を復元して辺長と接続を検査し、表面を横切るひだの三角形の番号を `mo:surfaceCrossings` に記録します。番号は `faces_vertices` の 0 始まりの添字です。「折り後のひだ」で該当する三角形を赤く表示します。ひだ同士の交差、層の順序、紙厚、折り手順は検証していません。

同梱の Bunny（境界4つ、ルート面1200、枝刈り51回）では、全4,968面が元の座標に一致し、197,292辺の最大長さ誤差は約 2.7×10⁻¹² でした。表面を横切るひだは1,130枚残りました。入力の表面積は凸多角形の紙の約7.10%、最小の正方形の約4.71%です。数値解は環境により変わります。出力の外形は凸多角形です。上記の検証コマンドは正方形の余白の折り返しを平面上で別に検査します。`--fold` を省くと、同梱 HTML のひだ調整前の配置を検査します。

**立体検証**（`tachi`）では、閉じた凸多面体の各頂点から頂点座標の平均に向かう軸を取り、各辺とその両端の軸が張る三角形にひだを畳みます。折り込みを細分化して角度を合わせ、紙の被覆、辺長、立体内部への収まり、パネルの横断交差、折り角から復元した座標を検査します。検査を通ると FOLD に折り後のフレームを追加します。正四面体と正八面体で確認しました。解が見つからなければエラーを返します。紙厚、層の順序、連続した折り手順は未検証です。

### 平面配置の計算方法

1. 面の隣接関係を幅優先でたどり、切れ目の末端を短くして曲面を円板にします。`--root-face` が探索の起点、`--candidate` が枝刈りの回数です。省略すると面数に応じた長さで止めます。`--cut U-V` で残す切れ目を指定できます。切れ目は立体表面の継ぎ目に対応し、紙の内部はつながっています。
2. 境界に二角形を追加し、各頂点の角度の総和と多角形の閉じ方を制約にします。式(16)、(18)の射影を疎行列の LU 分解で計算し、面の回転と平行移動を順に求めます。実装では射影した勾配を L-BFGS-B に渡し、式(19)の違反と隙間の広がりを抑えます。
3. 式(9)とドロネー条件を検査し、必要な辺を円弧に沿って分割します。分割後に隣接する頂点の条件を再検査し、ボロノイ図の境界を谷、母点への線を山としてつなぎます。最後に外周が一つで凸になることと面積の一致を検査します。

原論文の重心座標による再配置と、一般の凹形状に合わせた折り込み領域の決定は未実装です。沈め折りは `tachi-crimp` でのみ試します。分割は各辺128区間、各頂点2,048点を上限としています。

## Stanford Bunny の全4,968面を一枚の帯でつなぐ

ブラウザで「Stanford Bunny」を選び、「一枚紙」の「余白の折り方」を「一枚の帯で全体をつなぐ」にします。用紙を「長方形」、ルート面を0にします。「展開図を生成」を押し、区間番号またはスライダーで見たい場所に移動してください。白い部分が選択した区間、灰色の部分が隣の区間です。FOLD を有効にすると「折り後の表面」で出力した3D座標を確認できます。重なる余白はこの表示では省略します。

```bash
python3 -m mac_origamizer.cli mac_origamizer/static/bunny.obj --sheet-method band -o bunny_band.svg --fold bunny_band.fold
```

`band` は面を間引かず、元の4つの穴も保ちます。ルート面0では全4,968面を5,576区間でたどります。用紙の寸法は入力と同じ単位で約38.3864 × 0.01021です。縦横比が約1対3,759あるため、SVG の全体表示では細い線に見えます。

各三角形の最長辺に対する高さを求め、最大値に0.1%の余裕を加えて帯の幅を決めます。隣り合う区間は共有辺の上を同じ速さで往復します。各共有辺をどちらからたどるかは、帯の全長を短くするように動的計画法で選びます。各面の初回訪問時に合同な三角形を確保し、残りの紙はBrehmの区分的等長拡張でその面の上に折り返します。最後に継ぎ目の両側の分割点を統合し、紙の内部に切れ目がないこと、各辺の長さ、折り角と面の向き、被覆面積を検査します。

長方形の FOLD は帯全体を一つのモデルに収録します。平面と折り後の3Dフレームで頂点番号を共有し、外周だけを `B` とします。`faces_mo:surface` は元の入力面番号で、余白は `null` です。灰色の線は180度の折り返しです。山谷を決められないため `edges_assignment` は `U`、幾何計算に使う `edges_foldAngle` は180です。

**紙の厚み、層の順序、実際に折れる手順は未検証です。** `--paper square` を加えると帯を上下に鏡映して正方形を埋めます。SVG は正方形全体、FOLD は帯1本と `mo:band` の反復情報を収録します。Bunny では完全な帯だけで3,759層になります。通常の正方形の一枚紙探索で解が得られなかったときに、この方式に自動で切り替えることはありません。

## 従来の帯状の試験配置

ブラウザの **Stanford Bunny** サンプルは、同梱OBJの4,968面をすべて使います。「一枚紙」で「帯をつないで裏へ折る」を選ぶと、隣り合う三角面を5,576区間でたどる正方形の展開図ができます。プレビューの「区間」で折り線を拡大でき、「用紙全体」で区間の並びを確認できます。アップロードした連結メッシュでも同じ計算を実行します。

```bash
python3 -m mac_origamizer.cli mac_origamizer/static/bunny.obj --paper square --sheet-method strip -o bunny.svg --fold bunny.fold
```

2017年のDemaine・舘論文では、紙の上に多面体の面を配置し、対応する辺をその辺長と同じ幅の領域でつなぎます。本実装ではこの考え方を帯状の展開に取り入れました。各入力面の初回訪問時に、内側に折り線が入らない合同な三角形を一つ確保します。同じ面を経由する区間では接続に必要な幅だけを取ります。隣り合う区間は共有辺の端から端まで同じ位置に折り重なります。各面の向きと位置を複数試し、折り後に点どうしの距離が紙上の距離を超えない範囲で、帯が最も細くなる候補を選びます。[Demaine・舘「Origamizer: A Practical Algorithm for Folding Any Polyhedron」第5–6節](https://erikdemaine.org/papers/Origamizer_SoCG2017/paper.pdf)

各三角面の裏に四面体を取り、近接する面の四面体と内部が重なる場合は深さを縮めます。三角面と裏のひだを一緒に開いた平面でBrehmの区分的等長拡張を行い、区間の残りを埋めます。各区間を上下に鏡映して用紙全体を覆い、生成時に辺長、継ぎ目の連続性、面の被覆、ひだの収まりを検査します。[区分的等長拡張の構成（Petrunin・Yashinski、第2章）](https://anton-petrunin.github.io/papers/pdp-maps/pdp-minimum.pdf)

Bunnyの同梱OBJでルート面を0にした場合、必要な正方形の一辺は従来の136.79から39.35（入力座標の単位）に縮まり、用紙面積が91.7%減りました。モデルの最大寸法を10 cmに換算すると、一辺約25.4 mの紙に相当します。表面やひだには多数の層が重なります。論文の測地的Voronoi図による折り線生成は未実装で、層の上下関係、180度折りの山谷、紙厚、折る過程の干渉は未検証です。

SVGは用紙全体の折り線を表します。FOLDは各区間の平面・3Dのフレームと、用紙上の位置・反復方法を `mo:surfaceWrap` に格納します。各区間の `surfacePanel` は、その入力面に割り当てたパネルのフレーム内インデックスです。経由するだけの区間では `null` です。一般のFOLDビューアでは個別タイルとして表示されます。タイルの外周にある `B` は区間の境界を示し、隣り合う区間は用紙上でつながります。

## 展開方法と適用範囲

通常モードは指定したルートから面の隣接グラフをたどり、辺長と面の向きを保って三角形を配置します。最初の候補は長い共有辺と浅い折り角を優先し、次の候補は幅優先、それ以降は固定シードで辺の優先順位を変えます。候補数の既定値は通常モードで4、一枚紙モードで16です。部品が複数になると、その数を出力します。

コンパクトな内側折り込み方式は、連結した展開図の凹部に三角形の余白を加えます。余白を二つに折ったときに両側の面を所定の3D位置に置けるよう、平面と3Dで同じ角をなす折り軸を求めます。出力前に、凸な紙領域の充填、各パネルの辺長、追加したパネルの横断交差を検査します。閉じた凸多面体については、tuckが各表面の内側に収まることも検査します。正方形・長方形の自動設定では、この探索で解が見つからなければ帯状の折り込みを試します。候補や切断辺を明示した場合、または `--sheet-method tucks` を選んだ場合は、指定した探索の結果を返します。

正方形・長方形を選ぶと、凸多角形を囲む用紙を取り、はみ出す部分を凸多角形の辺に沿って裏側に畳みます。重なった余白にも対応する折り線を写し、用紙全体が埋まること、四辺だけが外周になること、各パネルの辺長が折り後も保たれることを確認します。

辺の分割と面全体の数値最適化は `tachi-map`、`tachi-crimp`、`tachi` に実装しています。各パネルの折り後の座標は検査しますが、紙厚、重なる層の順序、平面からの連続した折り手順は検証しません。`--experimental-tucks` は切断辺の対応と、凸な頂点molecule内のVoronoi境界（谷）および生成点への折り線（山）をガイドとして描きます。[Origamizing Polyhedral Surfaces](https://origami.c.u-tokyo.ac.jp/~tachi/cg/OrigamizingPolyhedralSurfaces_tachi_IEEETVCG.pdf)

FOLDでは、展開によって分離した切断辺の各コピーを境界辺 `B` として保存します。偶然座標が一致した頂点も、ヒンジで接続されていなければ別の紙頂点として扱います。山折りの角度は負、谷折りは正です。単位と標準フィールドの定義は[FOLD仕様](https://github.com/edemaine/fold/blob/main/doc/spec.md)に従います。

## ファイル構成と役割

- `mac_origamizer/tachi.py`、`mac_origamizer/tachi_diagram.py`、`mac_origamizer/tachi_fold.py`
  - 舘方式の面配置、辺の細分化とボロノイ図、凸多面体のひだと立体検証。
- `mac_origamizer/tachi_crimp.py`、`mac_origamizer/tachi_clearance.py`
  - ひだの方向と角度の調整、表面との交差の検出、沈め折り。
- `mac_origamizer/geometry.py`
  - 2D/3Dベクトル、距離、外積、三角形の第三点配置、法線、符号付き二面角などの幾何ユーティリティ。
- `mac_origamizer/mesh.py`
  - `Mesh` データ構造、OBJ/STL読み込み、OBJ多角形面の三角形分割、辺と面の隣接表作成、頂点統合、自己交差検査と成分ごとの向き補正。
- `mac_origamizer/unfold.py`
  - メッシュを2D展開図に変換する中心処理。面のスパニングツリー作成、2D三角形配置、crease/cut/boundary分類を行う。
- `mac_origamizer/molecules.py`
  - 現在の2D netから、表面パネル、`EdgeTuckingMolecule2D`、`VertexTuckingMolecule2D`、`MoleculeMesh2D` を構築する。
- `mac_origamizer/single_sheet.py`
  - 一枚紙の境界、辺と角のtuck、折り後の座標と各パネルの検証。
- `mac_origamizer/band.py`、`mac_origamizer/band_export.py`
  - 隣り合う面の継ぎ目をつないで帯全体の折り線を求め、区間ごとに処理しながら SVG と FOLD を書き出す。
- `mac_origamizer/paper.py`
  - 正方形・長方形の余白に折り線を加え、用紙全体の折り後の座標を求める。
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
- `tests/`
  - 既存の展開・ガイドの回帰テスト、メッシュ診断、展開と一枚紙の幾何、FOLD往復、Web GUIのテスト。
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

Reactの画面を編集するときは `frontend/src/` を変更し、次のコマンドで同梱JavaScriptを更新します。スタイルシートは `mac_origamizer/static/editor.css` にあります。

```bash
npm --prefix frontend ci
npm --prefix frontend run build
```

## Development roadmap

Further work includes general vertex molecules and crimp folds, layer ordering and folding motion, DXF export, and a bundled macOS application.

## License

MIT License. See `LICENSE`.

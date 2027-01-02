# 格子閉路から紙の面積判定への帰着

[検証報告の LaTeX 原稿](origamizer-grid.tex)は、立体を水平に投影して得られる条件と、[Demaine・Tachi（2017）第2節](https://erikdemaine.org/papers/Origamizer_SoCG2017/paper.pdf#page=4)の折り状態の条件を分けて扱う。Lean では**投影問題の両方向の帰着**と、**立体の折り問題に移すための条件付き定理**を証明した。一般の Origamizer の強 NP 困難性と FPTAS 不存在の形式証明は未完成である。

## 再現

リポジトリのルートで実行する。Python は3.10以上の標準ライブラリ、Lean は elan と Mathlib 4.28.0 を使う。初回は Lean の依存関係の取得が必要になる。

~~~bash
mkdir -p build/grid
python3 -m mac_origamizer.origamizer_grid --example > build/grid/example.json
python3 -m scripts.verify_grid > build/grid/audit.json
python3 -m pytest -q tests/test_origamizer_grid.py
(cd lean && lake exe cache get)
python3 -m scripts.verify_grid_lean
lualatex -output-directory=build/grid docs/origamizer-grid.tex
lualatex -output-directory=build/grid docs/origamizer-grid.tex
~~~

最後の Python コマンドは Lean のプロジェクト内で次の2行を実行し、[検査対象](../lean/Audit.lean)の全宣言に対する公理の一覧を確認する。許可するのは Lean 標準の propext、Classical.choice、Quot.sound だけである。仮定を引数にして証明した定理では、公理検査に加えて引数の型を確認する必要がある。

~~~bash
lake build
lake env lean Audit.lean
~~~

## 直径に対する誤差を指定する

[補足原稿](origamizer-small-epsilon.tex)では、格子間隔を1とし、高さを正整数 $J$ 倍する。相対誤差の上界は $\varepsilon/H=1/(409600(n+1)WJ)$ である。紙全体の面積を目的関数に使い、櫛形の有効境界の内側だけを被覆の検査に使う。

~~~bash
mkdir -p build/small
python3 -m mac_origamizer.origamizer_grid --example --ratio 1e-30 --audit-yes > build/small/example.json
python3 -m mac_origamizer.origamizer_grid --example --stretch 1 > build/small/unit.json
python3 -m scripts.verify_grid > build/small/audit.json
lualatex -output-directory=build/small docs/origamizer-small-epsilon.tex
lualatex -output-directory=build/small docs/origamizer-small-epsilon.tex
~~~

| 引数 | 動作 |
|---|---|
| 指定なし | 従来の高さで $\varepsilon=10H$ とする |
| --ratio 1e-30 | 正の有理数 $\delta$ を読み、$J=\lceil 1/\delta\rceil$ とする。分数表記も受け付ける |
| --stretch 1 | 正整数 $J$ を直接与える。--ratio と併用できない |
| --audit-yes | 合同コピーと有効境界を追加で検査する。倍率の指定がなければ $J=1$。指数時間の探索を含むため頂点数20以下の YES 例専用 |

3×2格子では面数110、境界の往復数8である。例の relative_error_upper_bound は直径の下界 diameter_lower_bound を使った有理数で、約 $2.91\times10^{-43}$ になる。audit.effective_boundary は拡大後の紙上の頂点列である。末尾から先頭への辺を含み、非整数座標は分数の文字列で表す。--audit-yes を付けなければ生成に閉路探索は要らない。

### 最短辺に対する限界

格子間隔1の単位で任意の許容誤差を $e$ とする。$B_+$ 以下の紙なら、紙の中央の水平線は追加点 $(-1,1)$ の縦面の中心線の原像に達する。基準面からそこへ進む間に像の第2座標は必ず $1/2$ を通る。上部の帯には届かず、下部の面はすべて整数行にある。紙全体の像に課される距離制限から $e\ge 1/2$ が必要になる。$e<1/2$ なら面積の下限自体も $B_+$ 以上になる。

最短辺長 $s$ は $w/8$ 以下なので、予算 $B$ を満たすには $e/s\ge 16384N$ が必要である。高さ倍率と有効境界の選び方には依存しない。3×2格子の必要下界は131,072で、構成で採用した誤差と最短辺の比は13,194,139,533,312である。他の形状や予算に対する結論は得ていない。

## Lean での定理の読み方

[入口](../lean/Origamizer.lean)の grid_decision は、正規化後のグラフ g に対し、g.HC と水平投影問題の面積の下限が B 以下であることの同値性を述べる。grid_approximation は両側の乗法近似値が B 未満かどうかで g.HC を判定できることを述べる。どちらも入力サイズや層数を有限のテスト範囲に限定しない。

| モジュール | 主な定理と仮定 |
|---|---|
| [Grid](../lean/Origamizer/Grid.lean) | 原点を最左列の最下点とし、元の頂点が4個以上、重複なしと仮定する。hc_to_hp と hp_to_hc は原点で始まる閉路と追加点を含む路を相互変換する |
| [Route](../lean/Origamizer/Route.lean) | Grid.width は交点をソートし、閉路のないとき、水平断面が基準長方形の右側に少なくとも $n-1/10$ 延びることを示す |
| [Area](../lean/Origamizer/Area.lean) | コンパクトな凸集合に対し、二次元 Lebesgue 測度と切片から面積を評価する。三角形の底辺に近い半分だけで足りる |
| [Lower](../lean/Origamizer/Lower.lean) | Projection.lower_bound は水平投影と中心線の条件から、任意の NO 側の実行可能面積が $B_+$ を超えることを証明する |
| [Guide](../lean/Origamizer/Guide.lean) | 折れ線を区分線形補間した写像を長方形上に構成する。relaxed_iff は予算内に投影の実行可能解が存在する条件を示す |
| [Scale](../lean/Origamizer/Scale.lean) と [Encoding](../lean/Origamizer/Encoding.lean) | 実際の二冪への切り上げ、半減回数、上部の長さの評価、面積予算の差、$1/\rho$ と拡大後の数値の多項式上界を証明する |
| [Layers](../lean/Origamizer/Layers.lean) | packet は接続対が非交互で、旧端と新接続が同じブロックを使わない場合の置換則。width_edges は全半減段の左右端の再帰的接続を扱う。clipped は両端の元の座標を保存する |
| [Paper](../lean/Origamizer/Paper.lean) | 凸五角形のコンパクト性、凸性、必要な左端の保存、面積上界を証明する |
| [Patches](../lean/Origamizer/Patches.lean) | 幅の半減と枝の往復を実数上で定義し、定義域の被覆、共有境界での一致、各領域の合同性、指定した順での枝の可視性を示す |
| [Spatial](../lean/Origamizer/Spatial.lean) | 基準面の位置と縦面の上下端を与えた3次元の距離非増大写像から中心線を導く。spatial_transfer は追加条件を引数に取る |
| [Boundary](../lean/Origamizer/Boundary.lean) | 紙の直径を評価し、双方の曲線が像に入るとき任意の対応点の距離が許容誤差未満であることを示す |
| [Decision](../lean/Origamizer/Decision.lean) | 最適値を下限として定義し、Gap.decision、Gap.attained、Gap.decode で下限値の比較、予算内の解の存在、近似値からの判定を区別する |
| [Comb](../lean/Origamizer/Comb.lean) | retained_iff と retained_connected は櫛形の開領域の記述と弧状連結性を示す。clearance は列の中心のずれが $[0,8nw]$ 内なら列全体が迂回と交わらないことを示す |
| [Offset](../lean/Origamizer/Offset.lean) | Walls.escape と escape_closed は鉛直な面の位置に関する仮定から、開球と閉球のそれぞれで目標の補集合の弧状連結性を証明する |
| [Small](../lean/Origamizer/Small.lean) | relative、requested、relative_power は直径比を評価する。distance は同期した点対に一様な上界を与える。offset は指定範囲の点が目標に分断されない球に入ることを示す |
| [Sync](../lean/Origamizer/Sync.lean) | 下降、底辺、上昇、高い弧を連結した経路を Wave と定義し、loop_bound は同数の Wave に分解済みの閉路二本の対応を評価する |
| [Obstruction](../lean/Origamizer/Obstruction.lean) | LowerFaces.crossing、tolerance_floor と small_error_excludes_budget が整数行の間を横切る点の存在、誤差の下界、下限値と予算の分離を証明する |
| [Relative](../lean/Origamizer/Relative.lean) | relative_grid は任意の高さ倍率での直径比と投影問題の判定をまとめる。ratio_floor_of_opt は実行可能な紙の族が空でなく、各紙が LowerFaces と Near を満たせば成立する。comb_estimates は原像の位置と境界の経路分解などを仮定する |

## 元の折り問題について残る仮定

投影問題の実行可能解は長い縦面の中心線しか保持しない。上の帯を全ての枝につなぐ操作も、厚さゼロの立体の層順も投影の定義には含まれない。したがって投影の実行可能解を入力面を覆う折り状態として使うことはできない。

spatial_transfer の requirements は追加の幾何条件を指定する引数である。元の問題に適用する場合、少なくとも以下の作業が残る。

1. 面分割付きの目標、領域ごとの等長写像と層順、seamless、watertight、許される余剰紙の範囲を定義する。座標の正規化を含めて実際の折り状態と対応付け、実行可能集合が空でないことを示す。
2. 指定始点の路から五角形全体の折り状態を作る。全ての断面が packet の仮定を満たすことと、頂点での球面上の非交差条件を示す。[平坦折りの定理1](https://erikdemaine.org/papers/FlatFolder_OSME2024/paper.pdf#page=7)の対象は平坦折りである。[球面による定義](https://erikdemaine.org/papers/PaperReachability_CCCG2004/paper.pdf#page=3)との対応が必要になる。
3. 異なる枝と下部の重なりも含めて全入力面の最外層を確認する。実際の境界を Waves に分解し、櫛形の開領域と単純閉曲線の内部を同一視する。共有辺を含む内部の原像が Lifts を満たし、紙全体の像が envelope 内にあることを示す。ここまでを合わせて construct 引数を与える。
4. 強 NP 困難性を計算量理論の定理として Lean で述べるには、[格子閉路の NP 完全性](https://doi.org/10.1137/0211056)、入力符号化、帰着の実行時間、近似アルゴリズムの計算時間も扱う必要がある。数値上界だけで実行時間を保証することはできない。

## Python との対応

[生成器](../mac_origamizer/origamizer_grid.py)は整数座標対の JSON 配列から目標だけを作る。例えば次の入力は単位正方形である。

~~~bash
printf '%s\n' '[[0,0],[1,0],[1,1],[0,1]]' | python3 -m mac_origamizer.origamizer_grid - > build/grid/square.json
~~~

出力の vertices と faces は拡大済みの整数座標と0始まりの四角形の頂点番号である。長さの倍率は scale で、epsilon は拡大後の許容誤差である。B、gap_YES、gap_NO は面積の倍率を掛けた閾値 $B,B_-,B_+$ を表し、入力の可否の判定結果ではない。生成器は閉路を探索しない。非連結または最小次数が2未満なら固定 NO 例に置き換える。

[再現検査](../scripts/verify_grid.py)では4×4の対象382例で閉路あり196例、なし186例を得た。平行移動を除く284種類の目標のうち、YES 131例の21,911面に対し合同性、原像の内部の非重複、四頂点と平均点の写像を検査した。Python の出力と Lean の定義の一致を全入力にわたって証明するものではない。

[櫛形の検査](../mac_origamizer/grid_witness.py)では、目標の有向境界と紙上の境界を別々にたどり、高さの往復数を照合した。全284種類について RowPanels の座標条件を確認した。4種類の入力で倍率を1、面数の7乗、2の面数乗、10の30乗、10の100乗とした20例では、全頂点対から直径の二乗を求め、全辺から最短辺長の二乗を求めた。出力の stretch_checks に各例の値を記録する。幾何の検査には Python の assert を使うため、最適化オプション -O を外して実行する。

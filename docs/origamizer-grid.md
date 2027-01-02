# 格子閉路から紙の面積判定への帰着

[主原稿](origamizer-hardness.tex)は、[Demaine・Tachi（2017）第2節](https://erikdemaine.org/papers/Origamizer_SoCG2017/paper.pdf#page=4)に沿って、面分割を指定した境界付き円板の静的な折り状態を扱う。第2節で閉路の解に依存しない目標を作り、否定例に対する面積下界を導く。第3〜6節で肯定例の折り写像、層順と有効境界を構成し、第7節で直径に対する許容誤差、強 NP 困難性と FPTAS に関する結論を述べる。閉多面体だけの問題、最短辺に対して誤差が小さい問題、平らな紙からの連続運動を要求する問題には適用していない。

Lean では、**下部の長方形群に対する面積判定**を任意の正規化済み格子グラフについて証明した。上部の経路と目標に関する条件を与えると、五角形全体の写像を構成し、**単純閉曲線の内部による被覆と境界上の距離制限を含む面積判定**まで証明できる。主原稿の強 NP 困難性と FPTAS 不存在の形式証明は未完成である。以前の[投影の報告](origamizer-grid.tex)と[誤差の補足](origamizer-small-epsilon.tex)には、それぞれの段階で使った仮定を残している。

## Lean 4 で証明した同値性

以下の各行で、元のグラフにハミルトン閉路が存在することと、指定した実行可能集合で紙の面積の下限が予算以下になることが同値である。上部の経路を指定する定理の入力に、ハミルトン路や折り写像を用意する必要はない。

| 定理 | 実行可能集合と追加の仮定 |
|---|---|
| [grid_decision](../lean/Origamizer.lean) | 水平投影と各縦面の中心線を指定した relaxed |
| [lower_decision](../lean/Origamizer/LowerDecision.lean) | 基準面の位置を固定し、各縦面の合同な原像と紙全体の単射な区分等長写像を要求する lowerSheets。上部の接続帯は指定しない |
| [Ribbon.Plan.decision](../lean/Origamizer/Geometric.lean) | 下部の合同な原像、紙全体の区分等長性、目標とその指定部分の被覆、距離制限を課す geometricSheets。上部の経路と目標に下記の条件を課す |
| [Ribbon.relative_decision](../lean/Origamizer/TargetWalk.lean) | 単純閉曲線の内部からの被覆、指定経路と同期した距離制限、目標によって分断されない球による余剰紙の制限を含む Ribbon.boundarySheets。さらに目標側の経路分解と高さ倍率、直径の上界を与える |

後の3行では、紙全体の二次元 Lebesgue 測度の下限 infArea を拡張非負実数で取る。実行可能集合が空なら下限は正の無限大になる。下限の達成を仮定せず、予算以下の紙が存在することとの同値も面積の差から別に導く。最後の定理は、$J\ge 1/\delta$ と直径の上界 $d$ から $0<\varepsilon/d<\delta$ を導く。直径そのものを $d$ に取れば所望の比になる。両側の乗法誤差を満たす有限な近似値からの閉路判定も同じ定理に含む。

### 立体に関する仮定

[Ribbon.Plan](../lean/Origamizer/Plan.lean) は、導入部に続く直線区間と縦の枝の列である。枝の本数を $k$、水平長を $t$ とし、$k\le n$、$t+w/2<3W$、半減後の幅の条件を使う。高さを伸ばす stretched では幅の条件を Tower.scaled が与える。目標 $Q$ は [RowPanels](../lean/Origamizer/Relative.lean) の座標条件を満たし、指定集合 $T$ の閉包が $Q$ を含み、各点が経路から定まる被覆範囲に入ること、すなわち $T\subseteq\mathrm{swept}(c,K)$ を仮定する。

[Ribbon.Plan.construct](../lean/Origamizer/TargetWalk.lean) はさらに、縦面の3辺と高さ $H$ 以上の弧を $n+1$ 回つないだ目標曲線を BoundaryWalk.Trace で受け取る。閉路の存在から一つの五角形と写像を作り、同じ写像について面積上界、被覆、余剰紙の位置、紙上の単純閉曲線と指定曲線の対応点間の距離上界を示す。紙側の曲線とその内部は構成から導く。目標側の曲線が指定境界を一周し、$T$ が内在的な内部であることは Trace や RowPanels の定義に含まれない。

## 再現

リポジトリのルートで実行する。Python は3.10以上の標準ライブラリ、Lean は elan と Mathlib 4.28.0 を使う。初回は Lean の依存関係の取得が必要になる。

~~~bash
mkdir -p build/grid build/yes
python3 -m mac_origamizer.origamizer_grid --example > build/grid/example.json
python3 -m scripts.verify_grid > build/grid/audit.json
python3 -m pytest -q tests/test_origamizer_grid.py
(cd lean && lake exe cache get)
python3 -m scripts.verify_grid_lean
lualatex -output-directory=build/yes docs/origamizer-hardness.tex
lualatex -output-directory=build/yes docs/origamizer-hardness.tex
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
| [Creases](../lean/Origamizer/Creases.lean) | 幅を半減する5本と枝の3本の接続を分類し、新たな折り線と進入時の幅端が線分を共有しないことを示す |
| [Fiber](../lean/Origamizer/Fiber.lean) と [Lift](../lean/Origamizer/Lift.lean) | 全半減段の合成の逆像を列挙し、幅端で原像が一致する順位の組を特定する。back_lift は幅座標が0でも紙の内部に原像を与える |
| [Links](../lean/Origamizer/Links.lean) と [Order](../lean/Origamizer/Order.lean) | 接続先の元の紙の座標と読み順を Record で与え、Section.circular で断面の円周上に交互に現れる接続対を排除する |
| [Rigid](../lean/Origamizer/Rigid.lean) | 閉集合による有限被覆と各部分の合同性から距離非増大性を導く。corners は頂点での一致を凸包全体に拡張する |
| [Certificate](../lean/Origamizer/Certificate.lean) | check_witness は同じ紙と写像について面積上界、与えた断面の非交差、面全体の一致、目標と内部の被覆、余剰紙の位置、同期した経路の距離を同時に導く |
| [Exposure](../lean/Origamizer/Exposure.lean) | 各枝で手前の部分が決まると、exposed が斜辺で層を除いた後の先頭の座標を導く。copy_rigid と next_branch はその合同性と次の枝での一致を示す。lift_at は段数と幅の関係、紙上の高さの範囲と枝の順方向の式から LiftAt を作る |
| [Arms](../lean/Origamizer/Arms.lean)、[Cells](../lean/Origamizer/Cells.lean)、[Visit](../lean/Origamizer/Visit.lean) | 各格子点の前後を長さの比が3対4対5の線分などでつなぎ、中心を通る幅 $6w$ の水平区間と単射性を証明する |
| [Tour](../lean/Origamizer/Tour.lean)、[Base](../lean/Origamizer/Base.lean)、[Landing](../lean/Origamizer/Landing.lean) | Track.build はハミルトン路から下部の単射な経路を作る。各縦面の合同な原像と、櫛の歯を避ける位置の評価を導く |
| [LowerDecision](../lean/Origamizer/LowerDecision.lean) | lower_decision と lower_decode は下部の長方形群について判定する。SpatialGap は上部も含むモデルに面積の差を適用する |
| [Tiles](../lean/Origamizer/Tiles.lean)、[Widen](../lean/Origamizer/Widen.lean)、[Stack](../lean/Origamizer/Stack.lean) | 半減の5領域を接合し、任意段の合成と元の紙からの順方向の式を結び付ける |
| [Tower](../lean/Origamizer/Tower.lean)、[Reach](../lean/Origamizer/Reach.lean) | 下部と上部の区分等長写像をつなぎ、幅の端を含む上部の点に対して紙の内部に原像を取る |
| [Ribbon](../lean/Origamizer/Ribbon.lean)、[Spur](../lean/Origamizer/Spur.lean)、[Elbow](../lean/Origamizer/Elbow.lean) | 枝の往復による幅方向の反転を含めて直線区間、枝、入口の写像を合成する |
| [Plan](../lean/Origamizer/Plan.lean)、[Geometric](../lean/Origamizer/Geometric.lean) | Plan.build で五角形全体の写像を作る。Built.cover はコンパクト性と連続性から境界を含む被覆を導く |
| [Contour](../lean/Origamizer/Contour.lean)、[Simple](../lean/Origamizer/Simple.lean)、[Rim](../lean/Origamizer/Rim.lean)、[Jordan](../lean/Origamizer/Jordan.lean) | 歯と斜辺を含む閉曲線を定義し、loop_simple で始点と終点を除く自己交差を排除する |
| [Incidence](../lean/Origamizer/Incidence.lean)、[Inside](../lean/Origamizer/Inside.lean)、[Interior](../lean/Origamizer/Interior.lean) | component と inside_eq は、曲線の補集合の有界な連結成分がただ一つあり、それが retained であることを示す |
| [TargetWalk](../lean/Origamizer/TargetWalk.lean) | Trace.waves が目標側の往復を与える。Plan.construct と relative_decision は単純閉曲線とその内部を使う。Plan.boundary_gap は2種類の実行可能集合の間にある集合にも適用できる |

## 主原稿と Lean の間に残る仮定

投影問題の実行可能解は長い縦面の中心線しか保持しない。上の帯を全ての枝につなぐ操作も、厚さゼロの立体の層順も投影の定義には含まれない。したがって投影の実行可能解を入力面を覆う折り状態として使うことはできない。

主原稿第8節の check_witness の後に、上記の写像と紙側の有効境界を形式化した。Ribbon.boundarySheets では層順を要求していない。主原稿の問題との対応には以下の証明が残る。

1. 全入力に対して、四角形分割した目標を行順に生成し、Plan の長さと本数、RowPanels、被覆範囲、内在的内部の稠密性、指定境界の Trace を導く。グラフに必要な前処理も含める。
2. 頂点を含む[球面上の各方向](https://erikdemaine.org/papers/PaperReachability_CCCG2004/paper.pdf#page=3)を断面に対応付ける。実際の層順から各断面の Layers.Section を構成し、接続列が全接触を尽くすことと非貫通性を示す。異なる枝と下部の重なりを含めて、全入力面に対し最外層の合同な一枚の紙片を特定する。
3. 原論文の実行可能性を定義し、上記の構成が全条件を満たすことを示す。逆向きには、任意の実行可能解について、座標の正規化を経て下部の面積下界に必要な条件を取り出す。
4. 強 NP 困難性を計算量理論の定理として Lean で述べるには、[格子閉路の NP 完全性](https://doi.org/10.1137/0211056)、入力符号化、帰着の実行時間、近似アルゴリズムの計算時間も扱う必要がある。数値上界だけで実行時間を保証することはできない。

## Python との対応

[生成器](../mac_origamizer/origamizer_grid.py)は整数座標対の JSON 配列から目標だけを作る。例えば次の入力は単位正方形である。

~~~bash
printf '%s\n' '[[0,0],[1,0],[1,1],[0,1]]' | python3 -m mac_origamizer.origamizer_grid - > build/grid/square.json
~~~

出力の vertices と faces は拡大済みの整数座標と0始まりの四角形の頂点番号である。長さの倍率は scale で、epsilon は拡大後の許容誤差である。B、gap_YES、gap_NO は面積の倍率を掛けた閾値 $B,B_-,B_+$ を表し、入力の可否の判定結果ではない。生成器は閉路を探索しない。非連結または最小次数が2未満なら固定 NO 例に置き換える。

[再現検査](../scripts/verify_grid.py)では4×4の対象382例で閉路あり196例、なし186例を得た。平行移動を除く284種類の目標のうち、YES 131例の21,911面に対し合同性、原像の内部の非重複、四頂点と平均点の写像を検査した。さらに、上部の原像が紙の左端に触れるときは、面全体を反対の層に移して再度写像を照合した。紙の外周に残る点は目標の実際の境界上にあることを調べ、内部辺を境界と取り違える例をテストに加えた。Python の出力と Lean の定義の一致を全入力にわたって証明するものではない。

[櫛形の検査](../mac_origamizer/grid_witness.py)では、目標の有向境界と紙上の境界を別々にたどり、高さの往復数を照合した。全284種類について RowPanels の座標条件を確認した。4種類の入力で倍率を1、面数の7乗、2の面数乗、10の30乗、10の100乗とした20例では、全頂点対から直径の二乗を求め、全辺から最短辺長の二乗を求めた。出力の stretch_checks に各例の値を記録する。幾何の検査には Python の assert を使うため、最適化オプション -O を外して実行する。

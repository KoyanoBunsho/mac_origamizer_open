# 折り線図を作らずに必要な紙の面積を調べる

[Demaine・Tachi（2017）第2節](https://erikdemaine.org/papers/Origamizer_SoCG2017/paper.pdf#page=4)の条件を満たす静的な折り状態について、紙面積の下限値 $A^*$ を調べる。目標面、切断、許容誤差を固定し、紙の形は任意の凸多角形とする。正方形に限定しても面積の下界は使える。最適値の達成や予算内での実現を示すには、得られた凸展開が正方形になるかを別途調べる必要がある。

## 入力と判定

リポジトリのルートで実行する。面積判定と角錐の生成は Python 3.10 以上の標準ライブラリで動作する。

```bash
python3 -m mac_origamizer.origamizer_value samples/corner-value.json --budget 3.63617
python3 -m mac_origamizer.origamizer_value --pyramid 5 | python3 -m mac_origamizer.origamizer_value -
```

[最初の例](../samples/corner-value.json)では単位正方形3枚が直角に集まる。表面積は3で、余剰面積は $81\pi/400$ 以上となる。指定した予算では `NO`、予算を4に変更すると `UNKNOWN` になる。2番目の例では五角錐を生成して判定し、最適値を有理数と5個の平方根の和で返す。

JSON のキーは Python 関数 `mac_origamizer.origamizer_value.compute` の引数と同じである。

| キー | 意味 |
|---|---|
| `vertices` | 三次元座標の配列。整数、または `"0.1"` や `"1/10"` のような文字列を使う。Python では `Fraction` も使える |
| `faces` | 0始まりの頂点番号を各面の周に沿って並べた配列。最初の頂点は末尾に繰り返さない |
| `epsilon` | 正の許容誤差。単位は入力座標と同じ |
| `cuts` | 元の辺を表す頂点番号対の配列。元の境界辺は省略できる。切断後に円板となるように指定する |
| `cut_copies` | 切断済み円板で同じ空間頂点のコピーに異なる番号を割り当てた場合は `true`。両端点が分かれない1辺の切断は元のメッシュと `cuts` を使う |
| `budget` | 任意の有理数の面積予算。コマンドラインの `--budget` が優先される |

面は同一平面上にあり内角がすべて180度未満の凸多角形で、元の曲面は自己交差がなく、面が共有辺または共有頂点で整合的に接続していることを仮定する。`compute` では個々の面、切断後の連結性、頂点まわりの接続と境界、Euler 標数を検査する。任意の入力に対する面間の自己交差検査は含まない。Bunny の検証スクリプトでは切断前の三角形間の交差も有理数で検査する。

| 出力の `status` | 証明できたこと |
|---|---|
| `EXACT` | 直接凸展開で表面積 $A$ を達成する。`optimum` に厳密な値を出力する |
| `STRICT_GAP` | $A^*>A$。最適値は未確定。余剰面積の数値下界が0にとどまる場合もある |
| `UNKNOWN` | $A^*=A$ かどうかは判定できない |

予算 $B$ を与えると `decision` が $A^*\le B$ の判定を示す。`YES` は達成可能な凸展開で予算内に収まる場合、`NO` は下限値が予算を厳密に上回る場合、それ以外は `UNKNOWN` となる。下界が予算と一致しただけでは可否を決められない。

`surface_area` は表面積の式、`surface_area_interval` は有理区間、`added_area_lower` と `total_area_lower` はそれぞれ余剰面積と総面積の有理下界である。`defect_vertices` は切断後の角度条件違反を示し、元の頂点番号の後ろに追加コピーの番号が続く。`failed_midpoint_checks` は中点と指定境界の距離が許容誤差以下の内部辺である。中点検査は十分条件なので、失敗した辺でも他の点で離隔が成り立つ可能性がある。

## Stanford Bunny の再現

Bunny の切断処理には NumPy と SciPy を使う。必要な場合は `python3 -m pip install -e '.[tachi]'` で導入する。

```bash
mkdir -p build/value
python3 -m scripts.verify_value --root-face 1200 --prune 51 \
  --epsilon 1/10000 --epsilon 1/1000 --epsilon 1/100 \
  --details build/value --budget 0.05659 > build/value/bunny-summary.json
```

同梱の4,968三角形の OBJ について、外接直方体が交わる32,746組を検査し、共有頂点と共有辺以外の交差がないことを確認した。元の境界42辺を残して98辺を切り、切断後は2,604頂点、内部辺7,333本、境界辺238本となった。表面積は約0.05646863305である。許容誤差は OBJ の座標単位で与え、比較用の予算は初回の下界計算後に選んだ。

| 許容誤差 | 中点検査を通らない辺 | 正曲率の候補 | 採用した球 | 総面積の下界（切り捨て） | 予算 0.05659 |
|---:|---:|---:|---:|---:|---|
| 0.0001 | 0 | 1,332 | 587 | 0.05659638528 | NO |
| 0.001 | 37 | 1,332 | 589 | 0.05659485296 | NO |
| 0.01 | 1,375 | 1,134 | 514 | 0.05657169808 | UNKNOWN |

いずれも `STRICT_GAP` である。切断を変更した場合の下界は再計算する。`--details` は許容誤差の指定順に `bunny-0.json` などを保存する。各ファイルの `cuts` は元の境界辺も含む。`positive_curvature_bounds` のうち `vertex` が `disjoint_vertices` に含まれる項だけを使う。これらの球は `radius_lower` を半径としたとき内部が交わらず、`gain_lower` の総和が `disjoint_added_area_at_least` になる。採択は貪欲法であり、下界の最大化は保証しない。`_approx` の値は表示用で、判定には有理数と根号の式を使う。

## 直方体の全切断と証明原稿

```bash
python3 -m scripts.verify_value --all-boxes
python3 -m pytest -q tests/test_origamizer_value.py
mkdir -p build/value
lualatex -output-directory=build/value docs/origamizer-value.tex
lualatex -output-directory=build/value docs/origamizer-value.tex
```

元の6面を保った直方体で最短辺長を $s$ とすると、$0<\varepsilon\le s/10$ ではどの元の辺に沿って円板に切っても余剰面積が $s^2/20$ 以上になる。全域木384通りと、内部頂点を残す864通りを合わせて、立方体と辺長2、3、5の直方体でそれぞれ1,248通りを検査する。数値検査と独立な証明は[原稿](origamizer-value.tex)の第3節にある。第4節で示す出力長の下界は、最適値を根とする整数多項式の非零項を列挙する形式に適用される。一般の予算判定の計算量はこれだけでは決まらない。

import Origamizer.Encoding
import Origamizer.Patches
import Origamizer.Boundary
import Origamizer.Relative
import Origamizer.Certificate
import Origamizer.Exposure

/-! Main entry points. These statements use the actual power-of-two
rounding rule. See docs/origamizer-grid.md for the scope of the models. -/

namespace Origamizer

theorem grid_decision (g : Grid) :
    g.HC ↔ opt (relaxed (standard g)) ≤ (standard g).budget :=
  relaxed_decision (standard g)

theorem grid_approximation (g : Grid) {v : ℝ}
    (hl : opt (relaxed (standard g)) / (1+(standard g).rho) ≤ v)
    (hu : v ≤ (1+(standard g).rho)*opt (relaxed (standard g))) :
    g.HC ↔ v < (standard g).budget :=
  relaxed_decode (standard g) hl hu

end Origamizer

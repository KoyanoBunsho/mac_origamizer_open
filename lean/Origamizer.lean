import Origamizer.Encoding
import Origamizer.Patches
import Origamizer.Boundary
import Origamizer.Relative
import Origamizer.Certificate
import Origamizer.Exposure
import Origamizer.TargetWalk

/-! Main entry points. The projection theorem is below. For the rigid
lower panels use lower_decision. Ribbon.Plan.construct builds the
spatial map for a specified route. Ribbon.relative_decision applies
to Ribbon.boundarySheets. See docs/origamizer-grid.md for the hypotheses. -/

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

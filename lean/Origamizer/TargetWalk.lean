import Origamizer.Interior

/-! Synchronized boundary parametrizations. Only the target geometry
appears in the input. No correspondence or a priori error estimate
is imposed on either loop. -/
namespace Origamizer
open Set
noncomputable section

namespace BoundaryWalk
variable {c : Scale} {Q : Set Space} {a b d : Plane}

def visit (c : Scale) (a b : Plane) {d : Plane} (over : Path (b,c.H) (d,c.H)) :
    Path (a,c.H) (d,c.H) :=
  (((Path.segment (a,c.H) (a,0)).trans (Path.segment (a,0) (b,0))).trans
    (Path.segment (b,0) (b,c.H))).trans over

/-- The top edge of each long rectangle is glued to the rest of the
target. Its other three edges are traversed in this order. -/
structure Face (c : Scale) (Q : Set Space) (a b : Plane) {d : Plane}
    (over : Path (b,c.H) (d,c.H)) : Prop where
  down : segment ℝ (a,c.H) (a,(0:ℝ)) ⊆ Q
  base : segment ℝ (a,(0:ℝ)) (b,(0:ℝ)) ⊆ Q
  up : segment ℝ (b,(0:ℝ)) (b,c.H) ⊆ Q
  rest : range over ⊆ Q ∩ {p | c.H ≤ p.2}

theorem Face.wave {over : Path (b,c.H) (d,c.H)} (h : Face c Q a b over) :
    range (visit c a b over) ⊆ Q ∧ c.Wave (visit c a b over) := by
  constructor
  · simp only [visit,Path.trans_range,Path.range_segment,union_subset_iff]
    exact ⟨⟨⟨h.down,h.base⟩,h.up⟩,h.rest.trans inter_subset_left⟩
  refine .mk _ _ _ _ ?_ ?_ ?_ (fun t => (h.rest (mem_range_self t)).2)
  all_goals intro t; simp [Path.segment_apply,AffineMap.lineMap_apply_module,mul_comm]

inductive Trace (c : Scale) (Q : Set Space) :
    {a b : Plane} → ℕ → Path (a,c.H) (b,c.H) → Prop where
  | last {a b d : Plane} {over : Path (b,c.H) (d,c.H)}
      (f : Face c Q a b over) : Trace c Q 1 (visit c a b over)
  | more {a b d e : Plane} {over : Path (b,c.H) (d,c.H)} {n : ℕ}
      {rest : Path (d,c.H) (e,c.H)} (f : Face c Q a b over) (tail : Trace c Q (n+1) rest) :
      Trace c Q (n+2) ((visit c a b over).trans rest)

theorem Trace.waves {n : ℕ} {q : Path (a,c.H) (b,c.H)} (h : Trace c Q n q) :
    range q ⊆ Q ∧ c.Waves n q := by
  induction h with
  | last f => exact ⟨f.wave.1,.one f.wave.2⟩
  | more f _ ih =>
    exact ⟨by rw [Path.trans_range]; exact union_subset f.wave.1 ih.1,.more f.wave.2 ih.2⟩

end BoundaryWalk

namespace Ribbon
variable {c : Scale} {t : ℝ} {k : ℕ} {B : Plane} {Q T K : Set Space}
  {a : Plane} {q : Path (a,c.H) (a,c.H)}

/-- Simultaneous geometric conclusions for the same pentagon, the same
map and the explicit comb. Trace must be instantiated with the actual
oriented target boundary. No nonpenetration claim is made by this
theorem. -/
theorem Plan.construct (p : Plan c (origin c) B t k K)
    (w : Tower.widthOK c) (count : k ≤ c.g.sites.length) (len : t+c.w/2 < 3*c.W)
    (mesh : RowPanels c Q) (dense : Q ⊆ closure T) (hit : T ⊆ swept c K)
    (trace : BoundaryWalk.Trace c Q (c.g.sites.length+1) q) (hc : c.g.HC) :
    let m := height c t k
    ∃ f : Plane → Space,
      area (c.paper m) < c.yes ∧ LowerPanels c (c.paper m) f ∧ RigidOn (c.paper m) f ∧
      Q ⊆ f '' c.paper m ∧ f '' c.paper m ⊆ c.wholeBalls Q ∧
      IsOpen (c.retained m) ∧ IsPathConnected (c.retained m) ∧
      Contour.Simple (Contour.loop c m) ∧ range (Contour.loop c m) ⊆ c.paper m ∧
      Contour.inside (range (Contour.loop c m)) = c.retained m ∧
      T ⊆ f '' Contour.inside (range (Contour.loop c m)) ∧
      ∃ r, 0 < r ∧ r < c.eps ∧ ∀ u, spaceSq (f (Contour.loop c m u)) (q u) ≤ r^2 := by
  obtain ⟨f,b⟩ := p.build w count len (c.g.hc_to_hp hc)
  obtain ⟨cover,_,permitted⟩ := b.cover mesh dense hit
  obtain ⟨curve,inside,dist⟩ := Contour.distance b mesh dense hit trace.waves.2
    (fun u => trace.waves.1 (mem_range_self u))
  have identify := Contour.inside_eq b.space.1 b.space.2 curve
  exact ⟨f,c.upper_bound b.space.2,b.bottom,b.rigid,cover,permitted,c.retained_open _,
    c.retained_connected b.space.1,Contour.loop_simple b.space.1 b.space.2,curve,identify,
    by rwa [identify],dist⟩

/-- Feasible sheets in a model with a synchronized boundary. The cost
is still the area of the entire compact convex sheet. The loop can
be any simple loop with its inside contained in the sheet interior.
The definition makes no reference to our comb or to a route. It
does not impose global layer order or upper-panel visibility. -/
def boundarySheets (c : Scale) (Q T : Set Space) {z : Space} (target : Path z z) : Sheets :=
  {P | ∃ (f : Plane → Space) (x : Plane) (γ : Path x x),
    LowerPanels c P f ∧ RigidOn P f ∧ Q ⊆ f '' P ∧ f '' P ⊆ c.wholeBalls Q ∧
    Contour.Simple γ ∧ range γ ⊆ P ∧ Contour.inside (range γ) ⊆ interior P ∧
    T ⊆ f '' Contour.inside (range γ) ∧
    ∃ r, 0 < r ∧ r < c.eps ∧ ∀ u, spaceSq (f (γ u)) (target u) ≤ r^2}

theorem boundary_subset {z : Space} (target : Path z z) :
    boundarySheets c Q T target ⊆ geometricSheets c Q T := by
  rintro P ⟨f,_,_,pan,rig,all,balls,_,_,sub,cover,_⟩
  refine ⟨f,pan,rig,all,cover.trans (image_mono sub),?_⟩
  intro x hx
  obtain ⟨a,ha,ball,_⟩ := balls (mem_image_of_mem f hx)
  exact ⟨_,ha,ball.le⟩

/-- Every intermediate feasibility test has the same decision gap.
The two inclusions go in opposite directions. For the upper bound
we use the actual comb, for the lower bound only the lower panels. -/
theorem Plan.boundary_gap (p : Plan c (origin c) B t k K)
    (w : Tower.widthOK c) (count : k ≤ c.g.sites.length) (len : t+c.w/2 < 3*c.W)
    (mesh : RowPanels c Q) (dense : Q ⊆ closure T) (hit : T ⊆ swept c K)
    (trace : BoundaryWalk.Trace c Q (c.g.sites.length+1) q)
    {S : Sheets} (accept : boundarySheets c Q T q ⊆ S)
    (require : S ⊆ geometricSheets c Q T) : SpatialGap c S := by
  constructor
  · intro P hp
    exact (p.spatial w count len mesh dense hit).sound P (require hp)
  intro path
  obtain ⟨f,cost,pan,rig,all,balls,_,_,simple,sub,eq,cover,dist⟩ :=
    p.construct w count len mesh dense hit trace (c.g.hp_to_hc path)
  exact ⟨_,accept ⟨f,_,Contour.loop c _,pan,rig,all,balls,simple,sub,
    by rw [eq]; exact c.inside_paper _,cover,dist⟩,cost⟩

/-- No parameter of this decision result refers to a choice of paper
or a Hamiltonian path. The target must pass the route and mesh tests. -/
theorem relative_decision (g : Grid) (j : ℕ) (hj : 1 ≤ j)
    {d δ : ℝ} (hd : 0 ≤ d) (hd' : 0 < δ) (hJ : 1/δ ≤ (j:ℝ))
    (plan : Plan (stretched g j hj) (origin (stretched g j hj)) B t k K)
    (count : k ≤ g.sites.length)
    (len : t+(stretched g j hj).w/2 < 3*(stretched g j hj).W)
    (mesh : RowPanels (stretched g j hj) Q) (dense : Q ⊆ closure T)
    (hit : T ⊆ swept (stretched g j hj) K)
    {z : Plane} {target : Path (z,(stretched g j hj).H) (z,(stretched g j hj).H)}
    (trace : BoundaryWalk.Trace (stretched g j hj) Q (g.sites.length+1) target)
    (diam : ∀ x ∈ Q, ∀ y ∈ Q, spaceSq x y ≤ d^2) :
    let c := stretched g j hj
    let S := boundarySheets c Q T target
    (0 < c.eps/d ∧ c.eps/d < δ) ∧
    (g.HC ↔ infArea S ≤ ENNReal.ofReal c.budget) ∧
    (g.HC ↔ ∃ P ∈ S, area P ≤ c.budget) ∧
    ∀ v : ℝ, 0 ≤ v → infArea S ≤ ENNReal.ofReal ((1+c.rho)*v) →
      ENNReal.ofReal v ≤ ENNReal.ofReal (1+c.rho) * infArea S →
      (g.HC ↔ v < c.budget) := by
  have h := plan.boundary_gap (Tower.scaled g j hj) count len mesh dense hit trace
    Subset.rfl (boundary_subset target)
  have ht := mesh.height hd diam
  exact ⟨⟨((stretched g j hj).relative ht).1,(stretched g j hj).requested ht hd' hJ⟩,
    h.decision.1,h.decision.2,fun _ hv => h.decode hv⟩

end Ribbon
end
end Origamizer

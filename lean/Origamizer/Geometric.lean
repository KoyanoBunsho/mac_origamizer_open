import Origamizer.Plan

/-! Geometric consequence of an ordered route, before imposing layer
order and the two parametrized boundary curves. All the hypotheses of
Plan.decision concern the target and horizontal route, not a paper map. -/
namespace Origamizer
open Set
noncomputable section

variable {c : Scale} {P : Set Plane} {f : Plane → Space} {Q T : Set Space}

theorem LowerFaces.continuous (h : LowerFaces c P f) : ContinuousOn f P := by
  have l : LipschitzOnWith 2 f P := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have con := h.short x hx y hy
    let r := dist x y
    have hr : 0 ≤ r := dist_nonneg
    have h₁ : |x.1-y.1| ≤ r := by simp [r,Prod.dist_eq,Real.dist_eq]
    have h₂ : |x.2-y.2| ≤ r := by simp [r,Prod.dist_eq,Real.dist_eq]
    have a : (x.1-y.1)^2 ≤ r^2 := sq_le_sq.mpr (h₁.trans (le_abs_self _))
    have b : (x.2-y.2)^2 ≤ r^2 := sq_le_sq.mpr (h₂.trans (le_abs_self _))
    have x1 := sq_nonneg ((f x).1.1-(f y).1.1)
    have x2 := sq_nonneg ((f x).1.2-(f y).1.2)
    have x3 := sq_nonneg ((f x).2-(f y).2)
    unfold spaceSq dist2 at con
    change dist (f x) (f y) ≤ (↑(2 : NNReal) : ℝ)*r
    norm_num only [Prod.dist_eq,Real.dist_eq,NNReal.coe_ofNat,max_le_iff]
    split_ands <;> apply le_of_sq_le_sq _ (by positivity) <;> rw [sq_abs] <;> nlinarith
  exact l.continuousOn

/-- The target may have edges with no *interior* lift. They still
have paper preimages since the full image is compact. -/
theorem LowerFaces.close (h : LowerFaces c P f) (dense : Q ⊆ closure T)
    (hit : T ⊆ f '' P) : Q ⊆ f '' P :=
  dense.trans (closure_minimal hit (h.comp.image_of_continuousOn h.continuous).isClosed)

/-- The model here imposes rigid lower panels, coverage of the full
target, coverage of T by the interior, and a distance bound on all
the paper. Upper visibility, nonpenetration and matching the boundary
are additional obligations for the full problem. -/
def geometricSheets (c : Scale) (Q T : Set Space) : Sheets :=
  {P | ∃ f, LowerPanels c P f ∧ RigidOn P f ∧ Q ⊆ f '' P ∧
    T ⊆ f '' interior P ∧ Near P f Q c.eps}

namespace Ribbon
variable {m t : ℝ} {k : ℕ} {B : Plane} {K : Set Space}

theorem Built.cover (b : Built c m K f) (mesh : RowPanels c Q)
    (dense : Q ⊆ closure T) (hit : T ⊆ swept c K) :
    Q ⊆ f '' c.paper m ∧ T ⊆ f '' c.retained m ∧ f '' c.paper m ⊆ c.wholeBalls Q := by
  have ti : T ⊆ f '' c.retained m :=
    (LiftAt.cover b.space.1 b.space.2 (T := T) (fun x hx => b.lifts x (hit hx))).cover
  have sub : c.retained m ⊆ c.paper m := (c.inside_paper m).trans interior_subset
  exact ⟨b.lower.close dense (ti.trans (image_mono sub)),ti,mesh.permitted b.envelope⟩

theorem Plan.spatial (p : Plan c (origin c) B t k K) (w : Tower.widthOK c)
    (count : k ≤ c.g.sites.length) (len : t+c.w/2 < 3*c.W)
    (mesh : RowPanels c Q) (dense : Q ⊆ closure T) (hit : T ⊆ swept c K) :
    SpatialGap c (geometricSheets c Q T) := by
  constructor
  · rintro P ⟨F,pan,⟨parts⟩,_⟩
    exact ⟨F,pan.project parts⟩
  intro hp
  obtain ⟨F,b⟩ := p.build w count len hp
  obtain ⟨all,lifts,offset⟩ := b.cover mesh dense hit
  refine ⟨_,⟨F,b.bottom,b.rigid,all,lifts.trans (image_mono (c.inside_paper _)),?_⟩,
    c.upper_bound b.space.2⟩
  intro x hx
  obtain ⟨a,ha,ball,_⟩ := offset (mem_image_of_mem F hx)
  exact ⟨_,ha,le_of_lt ball⟩

/-- No folded state, YES oracle or layer certificate in the premises. -/
theorem Plan.decision (p : Plan c (origin c) B t k K) (w : Tower.widthOK c)
    (count : k ≤ c.g.sites.length) (len : t+c.w/2 < 3*c.W)
    (mesh : RowPanels c Q) (dense : Q ⊆ closure T) (hit : T ⊆ swept c K) :
    (c.g.HC ↔ infArea (geometricSheets c Q T) ≤ ENNReal.ofReal c.budget) ∧
    (c.g.HC ↔ ∃ P ∈ geometricSheets c Q T, area P ≤ c.budget) :=
  (p.spatial w count len mesh dense hit).decision

/-- Establish the geometric part of a certificate with the constructed
map. The two paths and actual contact records remain explicit inputs. -/
theorem Built.check (b : Built c m K f) (mesh : RowPanels c Q)
    (dense : Q ⊆ closure T) (hit : T ⊆ swept c K)
    {ι σ : Type} (g : ι → Plane → Space) (panels : ∀ i, Panel (c.paper m) (g i))
    (check : ∀ i, ∀ x ∈ (panels i).vertices, f x = g i x)
    (links : σ → Layers.Edges) (words : ∀ i, Layers.Section (links i))
    {a d : Space} {p : Path a a} {q : Path d d}
    (hp : c.Waves k p) (hq : c.Waves k q)
    (bp : ∀ t, p t ∈ f '' c.paper m) (bq : ∀ t, q t ∈ Q) :
    area (c.paper m) < c.yes ∧ (∀ i, Layers.Safe (links i)) ∧
    (∀ i, ∀ x ∈ convexHull ℝ (panels i).vertices, f x = g i x) ∧
    Q ⊆ f '' c.paper m ∧ IsPathConnected (c.retained m) ∧
    T ⊆ f '' c.retained m ∧ f '' c.paper m ⊆ c.wholeBalls Q ∧
    ∃ r, 0 < r ∧ r < c.eps ∧ ∀ t, spaceSq (p t) (q t) ≤ r^2 := by
  obtain ⟨all,ti,offset⟩ := b.cover mesh dense hit
  have env : ∀ y ∈ f '' c.paper m, c.envelope y := by
    rintro _ ⟨_,hx,rfl⟩
    exact b.envelope _ hx
  exact ⟨c.upper_bound b.space.2,fun i => (words i).safe,
    fun i x hx => (corners b.bottom.convex b.lower.short (panels i).rigid
      (panels i).inSheet (check i) x hx).2,all,c.retained_connected b.space.1,ti,offset,
    Scale.loop_bound hp hq (fun t => env _ (bp t)) (fun t => env _ (all (bq t)))⟩

end Ribbon
end
end Origamizer

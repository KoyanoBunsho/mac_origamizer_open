import Origamizer.Order
import Origamizer.Relative

/-! Local data to global estimates. The indexing of the contact links,
parametrizations and exposed panel lifts must come from the actual map.
This file does not identify arbitrary families of links with a surface. -/
open Set
namespace Origamizer
noncomputable section

/-- Four types of coordinate witnesses. In the routed case an endpoint
of the packed strip may need an alternative lift into the paper interior. -/
inductive LiftAt (c : Scale) (m : ℝ) (f : Plane → Space) (q : Space) : Prop where
  | lower {x v : ℝ} (hx : 0 < x) (hx' : x ≤ c.W) (hv : 0 < v) (hv' : v ≤ c.H+1)
      (image : f (x,v) = q)
  | column {x v shift : ℝ} (i : Fin c.g.sites.length)
      (hv : 0 < v) (hv' : v ≤ c.H+1) (hl : 0 ≤ shift)
      (hr : shift ≤ 8*c.n*c.w) (hx : |x-c.center i.val shift| ≤ c.w/16)
      (image : f (x,v) = q)
  | lead {x v : ℝ} (hx : 0 < x) (hx' : x ≤ 2*c.w)
      (hv : c.H < v) (hv' : v < c.H+m) (image : f (x,v) = q)
  | routed {x v : ℝ} {k : ℕ} {times : ℕ → ℝ}
      (ht : Stage.high times (k+1) c.w) (hx : 0 ≤ x) (hx' : x ≤ c.w)
      (hv : c.H < v) (hv' : v < c.H+m)
      (image : ∀ u, Stage.trace times (k+1) c.w u x → (u,v) ∈ c.paper m → f (u,v) = q)

variable {c : Scale} {m : ℝ} {f : Plane → Space} {T Q : Set Space}

theorem LiftAt.cover (hm : c.U ≤ m) (hm' : m ≤ c.M)
    (h : ∀ q ∈ T, LiftAt c m f q) : c.Lifts m f T := by
  intro q hq
  cases h q hq with
  | lower hx hx' hv hv' e =>
    exact ⟨_,c.inside_paper m (c.reference_face hm hv hv' hx hx'),e,Or.inr (Or.inl hx')⟩
  | column i hv hv' hl hr hx e =>
    exact ⟨_,c.inside_paper m (c.long_faces hm hv hv' i hl hr hx),e,
      Or.inr (Or.inr ⟨i,_,hl,hr,hx⟩)⟩
  | @lead x v hx hx' hv hv' e =>
    have h₁ := c.positive.2.2.2
    have h₂ := c.positive.2.1
    have h₃ : 0 < c.U := by have := c.positive.1; unfold Scale.U; positivity
    obtain ⟨ha,hb⟩ := c.headroom
    have hp : (x,v) ∈ c.retained m :=
      ⟨hx,by dsimp; linarith [c.boundsD.1],by dsimp; linarith,hv',
        by dsimp; nlinarith,Or.inl hv⟩
    exact ⟨_,c.inside_paper m hp,e,Or.inl hv⟩
  | routed ht hx hx' hv hv' image =>
    obtain ⟨htr,hp⟩ := c.back_lift ht hx hx' hv hv' hm'
    have hi := c.inside_paper m hp
    exact ⟨_,hi,image _ htr (interior_subset hi),Or.inl hv⟩

/-- A rigid target copy specified by a set of paper corners. -/
structure Panel (P : Set Plane) (g : Plane → Space) where
  vertices : Set Plane
  inSheet : vertices ⊆ P
  rigid : ∀ x y, spaceSq (g x) (g y) = dist2 x y

/-- Simultaneous conclusions. No global distance, safety, area or
interior coverage bound occurs in the hypotheses. -/
theorem check_witness {ι σ : Type} {a b : Space} {p : Path a a} {q : Path b b} {k : ℕ}
    (mesh : RowPanels c Q) (hm : c.U ≤ m) (hm' : m ≤ c.M)
    (rig : RigidCover (c.paper m) f)
    (g : ι → Plane → Space) (panels : ∀ i, Panel (c.paper m) (g i))
    (target : Q = ⋃ i, g i '' convexHull ℝ (panels i).vertices)
    (check : ∀ i, ∀ v ∈ (panels i).vertices, f v = g i v)
    (links : σ → Layers.Edges) (words : ∀ i, Layers.Section (links i))
    (lifts : ∀ y ∈ T, LiftAt c m f y)
    (env : ∀ x ∈ c.paper m, c.envelope (f x))
    (hp : c.Waves k p) (hq : c.Waves k q)
    (bp : ∀ t, p t ∈ f '' c.paper m) (bq : ∀ t, q t ∈ Q) :
    area (c.paper m) < c.yes ∧ (∀ i, Layers.Safe (links i)) ∧
    (∀ i, ∀ x ∈ convexHull ℝ (panels i).vertices, f x = g i x) ∧
    Q ⊆ f '' c.paper m ∧ IsPathConnected (c.retained m) ∧
    T ⊆ f '' c.retained m ∧ f '' c.paper m ⊆ c.wholeBalls Q ∧
    ∃ r, 0 < r ∧ r < c.eps ∧ ∀ t, spaceSq (p t) (q t) ≤ r^2 := by
  have cv := c.convex_paper m
  have full := fun i => corners cv (rig.short cv) (panels i).rigid (panels i).inSheet (check i)
  have cover : Q ⊆ f '' c.paper m := by
    rw [target]
    apply iUnion_subset
    rintro i _ ⟨x,hx,rfl⟩
    exact ⟨x,full i _ hx⟩
  exact ⟨c.upper_bound hm',fun i => (words i).safe,fun i x hx => (full i x hx).2,
    cover,comb_estimates mesh hm (LiftAt.cover hm hm' lifts) env hp hq bp
      (fun t => cover (bq t))⟩

end
end Origamizer

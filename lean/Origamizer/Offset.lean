import Origamizer.Spatial
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Order.Interval.Set.Infinite

/-! A geometric sufficient condition for entire balls to belong to the
tuck-side offset. All coordinates are real. Use the Euclidean sum of
squares, not the maximum metric on products, for the physical ball. -/
open Set
namespace Origamizer
noncomputable section

def ball3 (o : Space) (r : ℝ) := {p | spaceSq p o < r^2}

private theorem mix_sq (x y z a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    (a*x+b*y-z)^2 ≤ a*(x-z)^2+b*(y-z)^2 := by
  rw [show b = 1-a by linarith]
  have ht := mul_nonneg (mul_nonneg ha (show 0 ≤ 1-a by linarith)) (sq_nonneg (x-y))
  linarith

theorem convex_ball3 (o : Space) (r : ℝ) : Convex ℝ (ball3 o r) := by
  intro x hx y hy a b ha hb hab
  change spaceSq x o < r^2 at hx
  change spaceSq y o < r^2 at hy
  change spaceSq _ o < r^2
  have he : a*spaceSq x o+b*spaceSq y o < r^2 := by
    have e : a*r^2+b*r^2 = r^2 := by rw [← add_mul,hab,one_mul]
    rcases ha.eq_or_lt with h|h
    · rw [← h,show b=1 by linarith,zero_mul,one_mul,zero_add]; exact hy
    exact lt_of_lt_of_eq (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h)
      (mul_le_mul_of_nonneg_left hy.le hb)) e
  simp only [spaceSq,dist2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] at he ⊢
  linarith [mix_sq x.1.1 y.1.1 o.1.1 a b ha hb hab,
    mix_sq x.1.2 y.1.2 o.1.2 a b ha hb hab, mix_sq x.2 y.2 o.2 a b ha hb hab]

/-- The generated faces lie in finitely many vertical coordinate planes.
At the chosen equator only the horizontal row segments are present. -/
structure Walls (Q : Set Space) (x₀ h : ℝ) : Prop where
  closed : IsClosed Q
  left : ∀ p ∈ Q, x₀ ≤ p.1.1
  axes : ∃ X Y : Set ℝ, X.Finite ∧ Y.Finite ∧
    (∀ p ∈ Q, p.1.1 ∈ X ∨ p.1.2 ∈ Y) ∧ (∀ p ∈ Q, p.2 = h → p.1.2 ∈ Y)

private theorem perturb (X : Set ℝ) (hx : X.Finite) (u r : ℝ) (hr : 0 < r) :
    ∃ x ∉ X, dist x u < r := by
  have hn : ¬ Ioo u (u+r) ⊆ X :=
    fun h => Ioo_infinite (show u < u+r by linarith) (hx.subset h)
  obtain ⟨x,hx',he⟩ := Set.not_subset.mp hn
  exact ⟨x,he,by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx'.1,hx'.2]⟩

private theorem link {U Q : Set Space} {p q : Space} (hu : Convex ℝ U)
    (hp : p ∈ U) (hq : q ∈ U)
    (avoid : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 → a • p+b • q ∉ Q) :
    JoinedIn (U \ Q) p q := by
  have hl := left_mem_segment ℝ p q
  have hr := right_mem_segment ℝ p q
  have hseg := (convex_segment p q (𝕜 := ℝ)).isPathConnected ⟨p,hl⟩
  apply (hseg.joinedIn _ hl _ hr).mono
  rw [segment_subset_iff]
  exact fun a b ha hb e => ⟨hu hp hq ha hb e,avoid a b ha hb e⟩

/-- Construct paths via a generic vertical line, the equator and a common
point strictly to the left of the target. No assumption about the order
of the grid rows, connectedness or the number of branches is needed. -/
theorem Walls.escape {Q : Set Space} {x₀ h r : ℝ} (w : Walls Q x₀ h) (hr : 0 < r) :
    IsPathConnected (ball3 ((x₀,0),h) r \ Q) := by
  let o : Space := ((x₀,0),h)
  let U := ball3 o r
  let base : Space := ((x₀-r/2,0),h)
  have hu : Convex ℝ U := convex_ball3 _ _
  have hb : base ∈ U := by
    unfold U ball3 base o
    simp [spaceSq,dist2]; nlinarith
  have hq : base ∉ Q := by
    intro hmem
    have := w.left _ hmem
    change x₀ ≤ x₀-r/2 at this
    linarith
  refine ⟨base,⟨hb,hq⟩,?_⟩
  intro p hp
  have ho : IsOpen U := isOpen_lt (by unfold spaceSq dist2; fun_prop) continuous_const
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp (ho.sdiff w.closed) p hp
  obtain ⟨X,Y,hX,hY,planes,equator⟩ := w.axes
  obtain ⟨x,hx,hdx⟩ := perturb X hX p.1.1 s hs
  obtain ⟨y,hy,hdy⟩ := perturb Y hY p.1.2 s hs
  let q : Space := ((x,y),p.2)
  have hq' : q ∈ Metric.ball p s := by
    simp only [Metric.mem_ball,q,Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨⟨hdx,hdy⟩,hs⟩
  have hcenter := Metric.mem_ball_self (x := p) hs
  have first := (((convex_ball p s).isPathConnected ⟨p,hcenter⟩).joinedIn
    p hcenter q hq').mono hsub
  have hqu : q ∈ U := (hsub hq').1
  let v : Space := ((x,y),h)
  let z : Space := ((x₀,y),h)
  have hv : v ∈ U := by
    simp only [U,ball3,mem_setOf_eq,v,q,o,spaceSq,dist2] at hqu ⊢
    nlinarith [sq_nonneg (p.2-h)]
  have hz : z ∈ U := by
    simp only [U,ball3,mem_setOf_eq,v,z,o,spaceSq,dist2] at hv ⊢
    nlinarith [sq_nonneg (x-x₀)]
  have second : JoinedIn (U \ Q) q v := by
    apply link hu hqu hv
    intro a b _ _ e hmem
    have := planes _ hmem
    simp only [q,v,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,← add_mul,e,one_mul] at this
    exact this.elim hx hy
  have third : JoinedIn (U \ Q) v z := by
    apply link hu hv hz
    intro a b _ _ e hmem
    have eq : (a • v+b • z).2 = h := by simp [v,z,← add_mul,e]
    have := equator _ hmem eq
    apply hy
    simpa [v,z,← add_mul,e] using this
  have last : JoinedIn (U \ Q) z base := by
    apply link hu hz hb
    intro a b _ hbe e hmem
    rcases hbe.eq_or_lt with hzero|hpos
    · rw [← hzero,show a=1 by linarith,one_smul,zero_smul,add_zero] at hmem
      exact hy (equator z hmem rfl)
    have := w.left _ hmem
    simp only [z,base,Prod.fst_add,Prod.smul_fst,smul_eq_mul] at this
    nlinarith [mul_pos hpos hr,congrArg (fun s => s*x₀) e]
  exact (first.trans (second.trans (third.trans last))).symm

def closedBall3 (o : Space) (r : ℝ) := {p | spaceSq p o ≤ r^2}

theorem convex_closedBall3 (o : Space) (r : ℝ) : Convex ℝ (closedBall3 o r) := by
  intro x hx y hy a b ha hb hab
  change spaceSq x o ≤ r^2 at hx
  change spaceSq y o ≤ r^2 at hy
  change spaceSq _ o ≤ r^2
  have he : a*spaceSq x o+b*spaceSq y o ≤ r^2 := by
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb))
    rw [← add_mul,hab,one_mul]
  simp only [spaceSq,dist2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] at he ⊢
  linarith [mix_sq x.1.1 y.1.1 o.1.1 a b ha hb hab,
    mix_sq x.1.2 y.1.2 o.1.2 a b ha hb hab, mix_sq x.2 y.2 o.2 a b ha hb hab]

/-- No ambiguity about including the bounding sphere. Move inward in a
neighborhood disjoint from the closed target and use the open-ball path. -/
theorem Walls.escape_closed {Q : Set Space} {x₀ h r : ℝ} (w : Walls Q x₀ h) (hr : 0 < r) :
    IsPathConnected (closedBall3 ((x₀,0),h) r \ Q) := by
  let o : Space := ((x₀,0),h)
  have sub : ball3 o r ⊆ closedBall3 o r := fun p h => (show spaceSq p o < r^2 from h).le
  have large : ball3 o r \ Q ⊆ closedBall3 o r \ Q :=
    fun _ h => ⟨sub h.1,h.2⟩
  have hc := w.escape hr
  obtain ⟨b,hb,_⟩ := hc
  refine ⟨b,large hb,?_⟩
  intro p hp
  obtain ⟨s,hs,avoid⟩ := Metric.isOpen_iff.mp w.closed.isOpen_compl p hp.2
  obtain ⟨q,hq,hclose⟩ := Metric.mem_closure_iff.mp
    (segment_subset_closure_openSegment (left_mem_segment ℝ p o)) s hs
  have hi : q ∈ ball3 o r := by
    obtain ⟨a,d,ha,hd,he,rfl⟩ := hq
    have e : spaceSq (a • p + d • o) o = a^2 * spaceSq p o := by
      simp only [spaceSq,dist2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul]
      rw [show d = 1-a by linarith]
      ring
    change spaceSq _ o < r^2
    rw [e]
    have hle : spaceSq p o ≤ r^2 := hp.1
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
    exact mul_lt_of_lt_one_left (by positivity) (by nlinarith)
  have ball : q ∈ Metric.ball p s := Metric.mem_ball.mpr (by rwa [dist_comm])
  apply ((w.escape hr).joinedIn _ hb _ ⟨hi,avoid ball⟩ |>.mono large).trans
  apply link (convex_closedBall3 o r) (sub hi) hp.1
  intro a d ha hd e
  exact avoid ((convex_ball p s) ball (Metric.mem_ball_self hs) ha hd e)

end
end Origamizer

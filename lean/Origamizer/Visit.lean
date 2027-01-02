import Origamizer.Cells

namespace Origamizer.Track
open Set
noncomputable section
variable {p q r : Site} {w a b m : ℝ} {f g : ℝ → Plane}

theorem Strokes.cut (h : Strokes f a b) (l : a ≤ m) (r : m ≤ b) : Strokes f a m := by
  induction h with
  | straight iso => exact .straight fun x hx y hy => iso x ⟨hx.1,hx.2.trans r⟩ y ⟨hy.1,hy.2.trans r⟩
  | @join a d b h₁ h₂ first _ i j =>
    rcases le_total m d with le|ge
    · exact i l le
    exact .join h₁ ge first (j ge r)

/-- Two closed arcs with the same endpoint, including the shared parameter. -/
theorem stitch (left : Strokes f a m) (right : Strokes g m b)
    (hl : a ≤ m) (hr : m ≤ b) (at_m : f m = g m) :
    ∃ h, Strokes h a b ∧ EqOn f h (Icc a m) ∧ EqOn g h (Icc m b) := by
  let h := fun x => if x ≤ m then f x else g x
  have l : EqOn f h (Icc a m) := fun x hx => (if_pos hx.2).symm
  have r : EqOn g h (Icc m b) := by
    intro x hx
    rcases hx.1.eq_or_lt with he|he
    · subst x; simp [h,at_m]
    exact (if_neg (not_le.mpr he)).symm
  exact ⟨h,.join hl hr (left.congr l) (right.congr r),l,r⟩

structure Visit (w : ℝ) (p q r : Site) (a m b : ℝ) (f : ℝ → Plane) : Prop where
  spanL : m = a + half w (rise q p)
  spanR : b = m + half w (rise q r)
  path : Strokes f a b
  start : f a = mid p q
  finish : f b = mid q r
  simple : InjOn f (Icc a b)
  inside : ∀ x ∈ Ioo a b, Inside q (f x)
  crossing : ∃ d, Sign d ∧ ∀ u : ℝ, |u| ≤ 3*w →
    f (m+u) = ((q.1:ℝ)+d*u,(q.2:ℝ))

theorem visit (hw : Small w) (h : adj q p) (h' : adj q r) (d : p ≠ r) (a : ℝ) :
    ∃ m b f, Visit w p q r a m b f := by
  obtain ⟨σ,hs,fp,fr⟩ := choose_sides h h' d
  let u := rise q p
  let v := rise q r
  let m := a + half w u
  let b := m + half w v
  have hu : Axis u := axis h
  have hv : Axis v := axis h'
  have lm : a ≤ m := by unfold m; linarith [(half_bounds hw u).1]
  have mb : m ≤ b := by unfold b; linarith [(half_bounds hw v).1]
  have l := (arm_strokes q hw hs hu).range lm (fun x => m-x) (by intros; ring)
    (.inr ⟨by unfold m; ring,by ring,by intros; linarith⟩) (fun x => ⟨m-x,by ring⟩)
  have t := (arm_strokes q hw hs.neg hv).range mb (fun x => x-m) (by intros; ring)
    (.inl ⟨by ring,by unfold b; ring,by intros; linarith⟩) (fun x => ⟨x+m,by ring⟩)
  have zero : m-m ≤ 3*w := by linarith [hw.1]
  obtain ⟨f,hf,left,right⟩ := stitch l t lm mb (by
    rw [core q σ u zero,core q (-σ) v zero]; simp)
  have leftEq : ∀ x, a ≤ x → x ≤ m → f x = arm q w σ u (m-x) :=
    fun x lo hi => (left (show x ∈ Icc a m from ⟨lo,hi⟩)).symm
  have rightEq : ∀ x, m ≤ x → x ≤ b → f x = arm q w (-σ) v (x-m) :=
    fun x lo hi => (right (show x ∈ Icc m b from ⟨lo,hi⟩)).symm
  refine ⟨m,b,f,rfl,rfl,hf,?_,?_,?_,?_,?_⟩
  · rw [leftEq a le_rfl lm,show m-a=half w u by unfold m; ring]
    exact port hw h fp
  · rw [rightEq b mb le_rfl,show b-m=half w v by unfold b; ring,mid_symm]
    exact port hw h' fr
  · rintro x ⟨xl,xr⟩ y ⟨yl,yr⟩ e
    rcases le_total x m with hx|hx <;> rcases le_total y m with hy|hy
    · rw [leftEq x xl hx,leftEq y yl hy] at e
      linarith [unique q hw hs (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) e]
    · rw [leftEq x xl hx,rightEq y hy yr] at e
      obtain ⟨i,j⟩ := opposite q hw hs hu hv (different h h' d)
        (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) e
      linarith
    · rw [rightEq x hx xr,leftEq y yl hy] at e
      obtain ⟨i,j⟩ := opposite q hw hs hu hv (different h h' d)
        (sub_nonneg.mpr hy) (sub_nonneg.mpr hx) e.symm
      linarith
    · rw [rightEq x hx xr,rightEq y hy yr] at e
      linarith [unique q hw hs.neg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) e]
  · rintro x ⟨xl,xr⟩
    rcases le_total x m with hx|hx
    · rw [leftEq x xl.le hx]
      exact inner q hw hs hu (sub_nonneg.mpr hx) (by unfold m; linarith)
    · rw [rightEq x hx xr.le]
      exact inner q hw hs.neg hv (sub_nonneg.mpr hx) (by unfold b at xr; linarith)
  refine ⟨-σ,hs.neg,?_⟩
  intro x hx
  have lx := (abs_le.mp hx).1
  have rx := (abs_le.mp hx).2
  have ws := hw.2
  rcases le_total (m+x) m with le|ge
  · have l₁ : a ≤ m+x := by unfold m; linarith [(half_bounds hw u).1]
    rw [leftEq _ l₁ le,core q σ u (by linarith)]
    apply Prod.ext <;> dsimp
    ring
  · have r₁ : m+x ≤ b := by unfold b; linarith [(half_bounds hw v).1]
    rw [rightEq _ ge r₁,core q (-σ) v (by linarith)]
    simp

end
end Origamizer.Track

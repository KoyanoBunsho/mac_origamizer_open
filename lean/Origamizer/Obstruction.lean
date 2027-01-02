import Origamizer.Small

/-! A limitation of the target itself, independent of any chosen YES map.
A section through the middle of the paper must cross a half-integral row.
All points of Q below H lie on integral rows. -/
open Set
namespace Origamizer
noncomputable section

variable {c : Scale} {P : Set Plane} {f : Plane → Space} {Q : Set Space} {e : ℝ}

def Rows (c : Scale) (Q : Set Space) : Prop :=
  ∀ q ∈ Q, q.2 < c.H → ∃ k : ℤ, q.1.2 = k

def Near (P : Set Plane) (f : Plane → Space) (Q : Set Space) (e : ℝ) : Prop :=
  ∀ p ∈ P, ∃ q ∈ Q, spaceSq (f p) q ≤ e^2

theorem LowerFaces.crossing (h : LowerFaces c P f) (ha : area P ≤ c.no) :
    ∃ p ∈ P, (f p).1.2 = 1/2 ∧ (f p).2 < c.H-1/2 := by
  obtain ⟨hd,hm,_,_,hw⟩ := c.margins
  have hm' : c.H/2 ∈ Ioo c.delta (c.H-c.delta) := ⟨by linarith,by linarith⟩
  have hy : c.H/2 ∈ Icc 0 c.H := ⟨by linarith,by linarith⟩
  obtain ⟨x,hx,he,hwx⟩ := h.project.section_hits ha hm' (q := leaf) (by simp [Grid.sites])
  have hstop := (h.project.bounds ha hx).2.1
  have onSheet : ∀ u ∈ Icc c.W x, (u,c.H/2) ∈ P :=
    fun u hu => h.toFrame.inside hx u hu.1 hu.2 hy
  have base : (c.W,c.H/2) ∈ rect c.W c.H := ⟨⟨h.w.le,le_rfl⟩,hy⟩
  let Y := fun u : ℝ => (f (u,c.H/2)).1.2
  have hc : ContinuousOn Y (Icc c.W x) := by
    apply LipschitzOnWith.continuousOn (K := 1)
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hs := h.short _ (onSheet u hu) _ (onSheet v hv)
    simp only [spaceSq,dist2,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,add_zero] at hs
    simp only [Y,Real.dist_eq,NNReal.coe_one,one_mul]
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    linarith [sq_nonneg ((f (u,c.H/2)).1.1-(f (v,c.H/2)).1.1),
      sq_nonneg ((f (u,c.H/2)).2-(f (v,c.H/2)).2)]
  have hleft : Y c.W = 0 := by unfold Y; rw [h.reference _ base]
  have hright : Y x = 1 := by
    change (f (x,c.H/2)).1 = pos leaf at he
    simp [Y,he,pos,leaf]
  obtain ⟨u,hu,half⟩ := intermediate_value_Icc hwx hc
    (show (1:ℝ)/2 ∈ Icc (Y c.W) (Y x) from ⟨by linarith,by linarith⟩)
  refine ⟨_,onSheet _ hu,half,?_⟩
  have hs := h.short _ (onSheet u hu) _ (h.base base)
  rw [h.reference _ base] at hs
  simp only [spaceSq,dist2,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero,sub_zero] at hs
  have hb : u-c.W < c.H/2-1/2 := by linarith [hu.2,h.w,c.n5]
  by_contra! hl
  have hsq : (u-c.W)^2 < ((f (u,c.H/2)).2-c.H/2)^2 := by
    have h₀ := sub_nonneg.mpr hu.1
    exact pow_lt_pow_left₀ (by linarith) h₀ (by norm_num)
  linarith [sq_nonneg ((f (u,c.H/2)).1.1 - -(1/2)),
    sq_nonneg ((f (u,c.H/2)).1.2)]

/-- Tuck-side restrictions only make this necessary bound stronger. -/
theorem LowerFaces.tolerance_floor (h : LowerFaces c P f) (ha : area P ≤ c.no)
    (rows : Rows c Q) (he : 0 ≤ e) (near : Near P f Q e) : 1/2 ≤ e := by
  obtain ⟨p,hp,hy,hz⟩ := h.crossing ha
  obtain ⟨q,hq,hclose⟩ := near _ hp
  by_contra! hsmall
  have hs : e^2 < (1/2 : ℝ)^2 := by gcongr
  unfold spaceSq dist2 at hclose
  have hx := sq_nonneg ((f p).1.1-q.1.1)
  have hh : q.2 < c.H := by
    by_contra! hh
    nlinarith [sq_nonneg ((f p).1.2-q.1.2)]
  obtain ⟨k,hk⟩ := rows q hq hh
  rw [hy,hk] at hclose
  have hd : (1/2:ℝ)^2 ≤ (1/2-(k:ℝ))^2 := by
    rcases le_or_gt k 0 with h|h
    · have : (k:ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith
    · have : (1:ℝ) ≤ k := by exact_mod_cast h
      nlinarith
  linarith [sq_nonneg ((f p).2-q.2)]

theorem LowerFaces.edge_ratio (h : LowerFaces c P f) (ha : area P ≤ c.no)
    (rows : Rows c Q) (he : 0 ≤ e) (near : Near P f Q e)
    {s : ℝ} (hs : 0 < s) (he' : s ≤ c.w/8) : 16384*c.N ≤ e/s := by
  have hn := c.positive.1.trans_le c.lo
  calc
    _ = (1/2)/(c.w/8) := by unfold Scale.w; field_simp; ring
    _ ≤ (1/2)/s := div_le_div_of_nonneg_left (by norm_num) hs he'
    _ ≤ _ := div_le_div_of_nonneg_right (h.tolerance_floor ha rows he near) hs.le

/-- The positive budget margin rules out an infimum at B even when no
minimizer exists. The family must be nonempty for real-valued sInf. -/
theorem small_error_excludes_budget {F : Sheets} (hne : F.Nonempty)
    (rows : Rows c Q) (he : 0 ≤ e) (hs : e < 1/2)
    (realize : ∀ P ∈ F, ∃ f, LowerFaces c P f ∧ Near P f Q e) :
    c.budget < opt F := by
  apply lt_of_lt_of_le c.gap.2
  apply le_csInf (hne.image area)
  rintro _ ⟨P,hp,rfl⟩
  obtain ⟨f,hf,hn⟩ := realize _ hp
  by_contra! ha
  exact (not_le.mpr hs) (hf.tolerance_floor ha.le rows he hn)

end
end Origamizer

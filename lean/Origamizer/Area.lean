import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Area estimates for a compact convex sheet containing a reference rectangle.
We use only the inner half of each triangular overhang. This gives a factor
four instead of two in the projection bound and avoids integration of slopes. -/
open Set MeasureTheory
namespace Origamizer
noncomputable section

abbrev Plane := ℝ × ℝ
def rect (W H : ℝ) : Set Plane := Icc 0 W ×ˢ Icc 0 H
def area (P : Set Plane) := volume.real P

theorem area_rect {W H : ℝ} (hw : 0 ≤ W) (hh : 0 ≤ H) :
    area (rect W H) = W*H := by
  rw [area, rect, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Icc, Real.volume_real_Icc]
  simp [hw,hh]

structure Frame (P : Set Plane) (W H : ℝ) : Prop where
  comp : IsCompact P
  conv : Convex ℝ P
  base : rect W H ⊆ P
  w : 0 < W
  h : 0 < H

namespace Frame
variable {P : Set Plane} {W H : ℝ} (f : Frame P W H)
include f

theorem extra {a b k : ℝ} (hab : a ≤ b) (hk : 0 ≤ k)
    (band : ∀ y ∈ Ioo a b, ∃ x : ℝ, ∀ u ∈ Ioo x (x+k), (u,y) ∈ P \ rect W H) :
    k*(b-a) ≤ area P - W*H := by
  let R := rect W H
  have hm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hp := f.comp.measurableSet.diff hm
  have hle : volume (Ioo 0 k ×ˢ Ioo a b) ≤ volume (P \ R) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_Ioo.prod measurableSet_Ioo),
      Measure.prod_apply_symm hp]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ Ioo a b
    · obtain ⟨x,hx⟩ := band y hy
      calc
        _ ≤ volume (Ioo 0 k) := measure_mono (fun u hu => hu.1)
        _ = volume (Ioo x (x+k)) := by rw [Real.volume_Ioo, Real.volume_Ioo]; ring_nf
        _ ≤ _ := measure_mono hx
    · have hz : (fun x : ℝ => (x,y)) ⁻¹' (Ioo 0 k ×ˢ Ioo a b) = ∅ :=
        Set.eq_empty_of_forall_notMem (fun x h => hy h.2)
      simp [hz]
  have hr := ENNReal.toReal_mono ((measure_mono diff_subset).trans_lt (lt_top_iff_ne_top.mpr f.comp.measure_ne_top) |>.ne) hle
  change volume.real (Ioo 0 k ×ˢ Ioo a b) ≤ volume.real (P \ rect W H) at hr
  rw [measureReal_diff f.base hm f.comp.measure_ne_top, Measure.volume_eq_prod,
    measureReal_prod_prod, Real.volume_real_Ioo, Real.volume_real_Ioo, sub_zero,
    max_eq_left hk, max_eq_left (sub_nonneg.mpr hab)] at hr
  rw [← area_rect f.w.le f.h.le]
  unfold area
  rw [Measure.volume_eq_prod]
  exact hr

theorem swap : Frame (Prod.swap ⁻¹' P) H W ∧ area (Prod.swap ⁻¹' P) = area P := by
  refine ⟨⟨?_,?_,fun _ h => f.base ⟨h.2,h.1⟩, f.h, f.w⟩, ?_⟩
  · exact (Homeomorph.prodComm ℝ ℝ).isCompact_preimage.mpr f.comp
  · intro x hx y hy a b ha hb e
    exact f.conv (show x.swap ∈ P from hx) (show y.swap ∈ P from hy) ha hb e
  · unfold area Measure.real
    rw [Measure.volume_eq_prod, ← Measure.map_apply measurable_swap f.comp.measurableSet,
      Measure.prod_swap]

private theorem spread {u v e r : ℝ} (p : (u,v) ∈ P) (he : e ∈ Icc 0 H)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hy : (1-r)*e + r*v ∉ Icc 0 H) :
    ∃ x : ℝ, ∀ z ∈ Ioo x (x+W/2), (z,(1-r)*e+r*v) ∈ P \ rect W H := by
  refine ⟨r*u, fun z hz => ⟨?_, fun h => hy h.2⟩⟩
  have h0 : 0 < 1-r := by linarith
  have hb : (z-r*u)/(1-r) ∈ Icc 0 W := by
    refine ⟨div_nonneg (by linarith [hz.1]) h0.le, (div_le_iff₀ h0).mpr ?_⟩
    nlinarith [hz.2,f.w]
  have h := f.conv (f.base (show ((z-r*u)/(1-r),e) ∈ rect W H from ⟨hb,he⟩))
    p h0.le hr (by ring)
  convert h using 1
  ext <;> simp
  rw [mul_div_cancel₀ _ h0.ne', sub_add_cancel]

theorem vertical {u v : ℝ} (p : (u,v) ∈ P) :
    -4*(area P-W*H) ≤ W*v ∧ W*(v-H) ≤ 4*(area P-W*H) := by
  have hpos := f.w
  have hbase : W*H ≤ area P := by
    rw [← area_rect f.w.le f.h.le]
    exact measureReal_mono f.base f.comp.measure_ne_top
  constructor
  · by_cases hv : v < 0
    · have h := f.extra (show v/2 ≤ 0 by linarith) (half_pos f.w).le (by
        intro y hy
        obtain ⟨ha,hb⟩ := hy
        have hr : 0 ≤ y/v := div_nonneg_of_nonpos hb.le hv.le
        have hr' : y/v ≤ 1/2 := (div_le_iff_of_neg hv).mpr (by linarith)
        have eq : (1-y/v)*0 + y/v*v = y := by rw [div_mul_cancel₀ _ hv.ne]; ring
        have h := f.spread p ⟨le_rfl, f.h.le⟩ hr hr' (by rw [eq]; intro he; linarith [he.1])
        rwa [eq] at h)
      linarith
    · nlinarith
  · by_cases hv : H < v
    · have h := f.extra (show H ≤ (v+H)/2 by linarith) (half_pos f.w).le (by
        intro y hy
        obtain ⟨ha,hb⟩ := hy
        have hn : 0 < v-H := by linarith
        let r := (y-H)/(v-H)
        have hr : 0 ≤ r := div_nonneg (by linarith) hn.le
        have hr' : r ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
        have eq : (1-r)*H + r*v = y := by
          have ht : r*(v-H) = y-H := div_mul_cancel₀ _ hn.ne'
          linarith
        have h := f.spread p ⟨f.h.le,le_rfl⟩ hr hr' (by rw [eq]; intro he; linarith [he.2])
        rwa [eq] at h)
      linarith
    · nlinarith

theorem inside {x y : ℝ} (p : (x,y) ∈ P) (u : ℝ) (hu : W ≤ u) (hu' : u ≤ x)
    (hy : y ∈ Icc 0 H) : (u,y) ∈ P := by
  by_cases he : x = W
  · rwa [show u=x by linarith]
  have h : 0 < x-W := sub_pos.mpr (lt_of_le_of_ne (hu.trans hu') (Ne.symm he))
  let r := (u-W)/(x-W)
  have hr : 0 ≤ r := div_nonneg (by linarith) h.le
  have hr' : r ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  have a := f.conv (f.base (show (W,y) ∈ rect W H from ⟨⟨f.w.le,le_rfl⟩,hy⟩))
    p (sub_nonneg.mpr hr') hr (by ring)
  have ht : r*(x-W) = u-W := div_mul_cancel₀ _ h.ne'
  convert a using 1
  ext <;> simp <;> linarith
end Frame
end
end Origamizer

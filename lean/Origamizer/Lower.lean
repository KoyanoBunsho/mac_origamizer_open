import Origamizer.Area
import Origamizer.Route
import Origamizer.Scale

/-! A relaxation of folding. Only horizontal coordinates of the image are
used. For a NO instance the lower bound holds for *every* map satisfying
these requirements, regardless of the rest of the crease pattern. -/
open Set
namespace Origamizer
noncomputable section

def dist2 (p q : Plane) := (p.1-q.1)^2 + (p.2-q.2)^2
def pos (a : Site) : Plane := (a.1,a.2)

structure Projection (c : Scale) (P : Set Plane) (f : Plane → Plane) : Prop
    extends Frame P c.W c.H where
  short : ∀ p ∈ P, ∀ q ∈ P, dist2 (f p) (f q) ≤ dist2 p q
  fixed : ∀ p ∈ rect c.W c.H, f p = (p.1-c.W-1/2,0)
  spine : ∀ q ∈ c.g.sites, ∃ a ∈ P, ∃ b ∈ P, dist2 a b = c.H^2 ∧
    ∀ p ∈ segment ℝ a b, f p = pos q

namespace Projection
variable {c : Scale} {P : Set Plane} {f : Plane → Plane}
  (h : Projection c P f) (hc : area P ≤ c.no)
include h hc

theorem bounds {x y : ℝ} (hp : (x,y) ∈ P) :
    -4*c.n < x ∧ x < c.W+4*c.n ∧ -c.delta/2 < y ∧ y < c.H+c.delta/2 := by
  obtain ⟨_,hw,_,hh⟩ := c.positive
  have he : area P - c.W*c.H < c.n*c.H := by unfold Scale.no at hc; linarith
  obtain ⟨hv,hv'⟩ := h.toFrame.vertical hp
  obtain ⟨hs,eq⟩ := h.toFrame.swap
  have hm := c.margins.2.2.2.1
  obtain ⟨hu,hu'⟩ := hs.vertical (u := y) (v := x) hp
  rw [eq] at hu hu'
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_left _ hh.le; linarith
  · apply lt_of_mul_lt_mul_left _ hh.le; linarith
  · apply lt_of_mul_lt_mul_left _ hw.le; linarith
  · apply lt_of_mul_lt_mul_left _ hw.le; linarith

private theorem between {a b : Plane} (ha : a ∈ P) (hb : b ∈ P) (hl : dist2 a b = c.H^2)
    {y : ℝ} (hy : y ∈ Ioo c.delta (c.H-c.delta)) (ord : a.2 ≤ b.2) :
    ∃ x, (x,y) ∈ segment ℝ a b := by
  obtain ⟨a1,a2,a3,a4⟩ := h.bounds hc ha
  obtain ⟨b1,b2,b3,b4⟩ := h.bounds hc hb
  obtain ⟨hd,hm,_,_,hx⟩ := c.margins
  unfold dist2 at hl
  have horizontal : (a.1-b.1)^2 < (c.delta/2)^2 := by
    have l : -c.delta/2 < a.1-b.1 := by linarith
    have r : a.1-b.1 < c.delta/2 := by linarith
    nlinarith [mul_pos (sub_pos.mpr l) (sub_pos.mpr r)]
  have vertical : c.H-c.delta/2 < b.2-a.2 := by
    by_contra! hle
    have hy2 : (b.2-a.2)^2 ≤ (c.H-c.delta/2)^2 := by
      gcongr
      linarith
    nlinarith [mul_pos hd (show 0 < c.H-c.delta/2 by linarith)]
  obtain ⟨low,high⟩ := hy
  have hdif : 0 < b.2-a.2 := by linarith
  let r := (y-a.2)/(b.2-a.2)
  have hr : 0 ≤ r := div_nonneg (by linarith) hdif.le
  have hr' : r ≤ 1 := (div_le_iff₀ hdif).mpr (by linarith)
  have ht : r*(b.2-a.2) = y-a.2 := div_mul_cancel₀ _ hdif.ne'
  refine ⟨(1-r)*a.1+r*b.1, 1-r,r,sub_nonneg.mpr hr',hr,by ring,?_⟩
  ext <;> simp
  linarith

theorem section_hits {y : ℝ} (hy : y ∈ Ioo c.delta (c.H-c.delta))
    {q : Site} (hq : q ∈ c.g.sites) :
    ∃ x, (x,y) ∈ P ∧ f (x,y) = pos q ∧ c.W ≤ x := by
  obtain ⟨a,ha,b,hb,hl,hf⟩ := h.spine q hq
  have hex : ∃ x, (x,y) ∈ segment ℝ a b := by
    rcases le_total a.2 b.2 with hab|hba
    · exact h.between hc ha hb hl hy hab
    · rw [segment_symm]
      apply h.between hc hb ha _ hy hba
      unfold dist2 at *; linarith
  obtain ⟨x,hx⟩ := hex
  have hp := h.conv.segment_subset ha hb hx
  have he := hf _ hx
  refine ⟨x,hp,he,?_⟩
  have hδ := c.margins.1
  have hy0 : y ∈ Icc 0 c.H := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hq' : 0 ≤ (q.1 : ℝ) ∨ q = leaf := by
    simp [Grid.sites] at hq
    rcases hq with hq|hq|hq
    · simp [hq,s]
    · left
      have := c.g.normalized q hq
      exact_mod_cast (show (0 : ℤ) ≤ q.1 by omega)
    · exact Or.inr hq
  by_contra! hlt
  by_cases hz : 0 ≤ x
  · have e := (h.fixed (x,y) ⟨⟨hz,hlt.le⟩,hy0⟩).symm.trans he
    rcases hq' with hh|rfl
    · have : x-c.W-1/2 = q.1 := congrArg Prod.fst e
      linarith
    · norm_num [pos,leaf] at e
  · have z : ((0:ℝ),y) ∈ rect c.W c.H := ⟨⟨le_rfl,h.w.le⟩,hy0⟩
    have e := h.short _ hp _ (h.base z)
    rw [he,h.fixed _ z] at e
    simp only [dist2,pos,sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      add_zero,sub_zero] at e
    have hq1 : -1 ≤ (q.1 : ℝ) := by rcases hq' with hh|rfl <;> first | linarith | norm_num [leaf]
    have hx0 := (h.bounds hc hp).1
    have ht : -x < q.1 - ((0:ℝ)-c.W-1/2) := by linarith [c.sizeW.2.1,c.n5]
    nlinarith [sq_nonneg (q.2 : ℝ)]

theorem span (hno : ¬ c.g.HC) {y : ℝ} (hy : y ∈ Ioo c.delta (c.H-c.delta)) :
    ∀ x ∈ Ioo c.W (c.W+(c.n-1/10)), (x,y) ∈ P \ rect c.W c.H := by
  classical
  have hits := fun q hq => h.section_hits hc hy (q := q) hq
  choose! u hu using hits
  have hδ := c.margins.1
  have hy0 : y ∈ Icc 0 c.H := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have z : (c.W,y) ∈ rect c.W c.H := ⟨⟨h.w.le,le_rfl⟩,hy0⟩
  have hs : ∀ a ∈ c.g.sites, (startSq a : ℝ) ≤ 4*(u a-c.W)^2 := by
    intro a ha
    have hdist := h.short _ (hu a ha).1 _ (h.base z)
    rw [(hu a ha).2.1,h.fixed _ z] at hdist
    simp only [dist2,pos] at hdist
    unfold startSq
    push_cast
    linarith
  have hd : ∀ a ∈ c.g.sites, ∀ b ∈ c.g.sites,
      (sq a b : ℝ) ≤ (u a-c.W-(u b-c.W))^2 := by
    intro a ha b hb
    have hdist := h.short _ (hu a ha).1 _ (hu b hb).1
    rw [(hu a ha).2.1,(hu b hb).2.1] at hdist
    simp only [dist2,pos] at hdist
    unfold sq
    push_cast
    linarith
  obtain ⟨a,ha,hmax⟩ := c.g.width hno (fun a => u a-c.W)
    (fun a ha => sub_nonneg.mpr (hu a ha).2.2) hs hd
  change c.n - 1/10 ≤ u a-c.W at hmax
  intro x hx
  refine ⟨h.toFrame.inside (hu a ha).1 x hx.1.le (by linarith [hx.2]) hy0,?_⟩
  exact fun he => (not_le.mpr hx.1) he.1.2

omit hc in
theorem lower_bound (hno : ¬ c.g.HC) : c.no < area P := by
  by_contra! he
  obtain ⟨hd,hm,hid,_,_⟩ := c.margins
  have q := h.toFrame.extra (show c.delta ≤ c.H-c.delta by linarith)
    (show 0 ≤ c.n-1/10 by linarith [c.n5]) (fun y hy => ⟨c.W,h.span he hno hy⟩)
  unfold Scale.no at he
  linarith [h.h]

end Projection
end
end Origamizer

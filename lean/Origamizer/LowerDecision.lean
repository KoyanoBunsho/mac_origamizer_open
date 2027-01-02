import Origamizer.Landing

/-! A decision theorem for the three-dimensional lower rectangles.
This target omits the upper connector. Its witnesses are injective
piecewise rigid embeddings, not general self-contacting folded states. -/
open Set MeasureTheory
namespace Origamizer
noncomputable section

variable {c : Scale} {m : ℝ} {P : Set Plane}
namespace Track
variable {f : ℝ → Plane} {F : Plane → Space}

theorem Base.support (h : Base c f) {x z : ℝ} (hx : x ∈ Icc 0 (c.W+c.D))
    (hz : z ∈ Icc 0 (c.H+c.U)) : c.envelope (f x,z) := by
  have hw := (small c).1
  have hW := c.positive.2.1
  have hn := c.n5
  have ztop : z ≤ c.H+c.cap := by unfold Scale.cap; linarith [hz.2]
  by_cases side : x ≤ c.W
  · rw [h.fixed x ⟨hx.1,side⟩]
    simp only [Scale.envelope,reference,Scale.x0]
    exact ⟨by linarith [hx.1],by linarith,by linarith,by linarith,hz.1,ztop⟩
  obtain ⟨rig⟩ := h.rigid c.U
  have zero : (0:ℝ) ∈ Icc 0 (c.H+1) := ⟨le_rfl,by linarith [c.positive.2.2.2]⟩
  have hW' : c.W ∈ Icc 0 (c.W+c.D) := ⟨hW.le,by linarith [c.boundsD.1]⟩
  have short := rig.short (c.convex_paper _) _ (c.bottom_band le_rfl hx zero)
    _ (c.bottom_band le_rfl hW' zero)
  simp only [spaceSq,extrude,dist2,h.fixed c.W ⟨hW.le,le_rfl⟩,reference] at short
  have dx : (x-c.W)^2 < c.n^2 := by
    apply pow_lt_pow_left₀ (by linarith [hx.2,c.boundsD.2.1]) (by linarith) (by decide)
  have xl : |(f x).1+1/2| ≤ c.n := by
    apply le_of_sq_le_sq _ c.positive.1.le
    rw [sq_abs]
    linarith [sq_nonneg (f x).2]
  have yl : |(f x).2| ≤ c.n := by
    apply le_of_sq_le_sq _ c.positive.1.le
    rw [sq_abs]
    linarith [sq_nonneg ((f x).1+1/2)]
  rw [abs_le] at xl yl
  simp only [Scale.envelope,Scale.x0]
  exact ⟨by linarith [c.sizeW.2.1],by linarith,by linarith,by linarith,hz.1,ztop⟩

/-- A horizontal point of a descending or ascending branch has exactly
one possible backing point in the lower strip at each height. -/
theorem Base.backing (h : Base c f) (q : Site) (hq : q ∈ c.g.sites) :
    ∃ (i : Fin c.g.sites.length) (s d : ℝ), 0 ≤ s ∧ s ≤ 8*c.n*c.w ∧ Sign d ∧
      ∀ u : ℝ, |u| ≤ c.w/2 → ∀ x ∈ Icc 0 (c.W+c.D),
      (f x = ((q.1:ℝ)+u,(q.2:ℝ)) ↔ x = c.center i.val s + d*u) := by
  obtain ⟨i,s,d,l,r,sign,eq⟩ := h.panels q hq
  refine ⟨i,s,d,l,r,sign,?_⟩
  intro u hu x hx
  have abs : |d*u| = |u| := by rcases sign with rfl|rfl <;> simp
  have sq : d*(d*u) = u := by rcases sign with rfl|rfl <;> simp
  obtain ⟨ht,hit⟩ := eq (d*u) (by rw [abs]; linarith [c.pitch.1])
  rw [sq] at hit
  exact ⟨fun e => h.simple hx ht (e.trans hit.symm),fun e => e.symm ▸ hit⟩

end Track

/-- Only the reference and the long rectangles are prescribed. There
is no preferred direction for the column copies in the definition. -/
def lowerSheets (c : Scale) : Sheets := {P | ∃ F : Plane → Space,
    LowerPanels c P F ∧ Nonempty (RigidCover P F) ∧ InjOn F P}

theorem lower_exists (c : Scale) (hc : c.g.HC) :
    c.paper c.U ∈ lowerSheets c ∧ area (c.paper c.U) < c.yes ∧
    ∃ F, (∀ q, Track.low c q → q ∈ F '' c.retained c.U) ∧
      ∀ p ∈ c.paper c.U, c.envelope (F p) := by
  obtain ⟨f,h⟩ := Track.build (c.g.hc_to_hp hc)
  have hm : c.U ≤ c.M := by
    have hU := Track.cutoff c
    unfold Scale.M
    nlinarith [c.n5,c.positive.2.1]
  have eq : Track.Agrees c c.U f (Track.extrude f) := fun _ _ _ => rfl
  have lifts := LiftAt.cover (T := {q | Track.low c q}) le_rfl hm
    (fun _ hq => h.low_lift le_rfl eq hq)
  exact ⟨⟨_,h.lowerPanels le_rfl eq,h.rigid _,h.embedding _⟩,c.upper_bound hm,
    Track.extrude f,fun _ hq => lifts.cover hq,fun _ hp => h.support hp.1.1 hp.1.2⟩

/-- Extended infimum, including +∞ if no sheet is feasible. -/
def infArea (S : Sheets) := sInf (volume '' S)

theorem raw_area (hp : IsCompact P) : volume P = ENNReal.ofReal (area P) :=
  (ENNReal.ofReal_toReal hp.measure_ne_top).symm

theorem lower_no (hn : ¬ c.g.HC) (hp : P ∈ lowerSheets c) : c.no < area P := by
  obtain ⟨_,pan,⟨rig⟩,_⟩ := hp
  exact (pan.project rig).lower_bound hn

/-- The same separation proof works for any geometric feasible set
between the lower-panel test and our concrete YES construction. -/
structure SpatialGap (c : Scale) (S : Sheets) : Prop where
  sound : ∀ P ∈ S, ∃ F, LowerFaces c P F
  complete : c.g.HP → ∃ P ∈ S, area P < c.yes

namespace SpatialGap
variable {S : Sheets} (gap : SpatialGap c S)
include gap

theorem bounds :
    (c.g.HC → infArea S ≤ ENNReal.ofReal c.yes) ∧
    (¬ c.g.HC → ENNReal.ofReal c.no ≤ infArea S) := by
  constructor
  · intro hc
    obtain ⟨P,p,ha⟩ := gap.complete (c.g.hc_to_hp hc)
    obtain ⟨_,pan⟩ := gap.sound _ p
    exact (sInf_le (mem_image_of_mem volume p)).trans
      ((raw_area pan.comp).trans_le (ENNReal.ofReal_le_ofReal ha.le))
  · intro hn
    apply le_sInf
    rintro _ ⟨P,hp,rfl⟩
    obtain ⟨_,pan⟩ := gap.sound _ hp
    have h := pan.lower_bound hn
    rw [raw_area pan.comp]
    exact ENNReal.ofReal_le_ofReal h.le

theorem decision :
    (c.g.HC ↔ infArea S ≤ ENNReal.ofReal c.budget) ∧
    (c.g.HC ↔ ∃ P ∈ S, area P ≤ c.budget) := by
  obtain ⟨yl,nh⟩ := c.gap
  have pos : 0 < c.no := by
    unfold Scale.no
    exact mul_pos c.positive.2.2.2 (by linarith [c.positive.2.1,c.n5])
  constructor
  · refine ⟨fun hy => (gap.bounds.1 hy).trans (ENNReal.ofReal_le_ofReal yl.le),?_⟩
    intro small
    by_contra hn
    exact (not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff pos).mpr nh))
      ((gap.bounds.2 hn).trans small)
  constructor
  · intro hc
    obtain ⟨_,hp,h⟩ := gap.complete (c.g.hc_to_hp hc)
    exact ⟨_,hp,(h.trans yl).le⟩
  rintro ⟨_,hp,ha⟩
  by_contra hn
  obtain ⟨_,pan⟩ := gap.sound _ hp
  exact (not_le.mpr (nh.trans (pan.lower_bound hn))) ha

/-- Decoding a multiplicative estimate works also when the optimum is
not attained. A finite two-sided estimate itself rules out +∞. -/
theorem decode {v : ℝ} (hv : 0 ≤ v)
    (lo : infArea S ≤ ENNReal.ofReal ((1+c.rho)*v))
    (hi : ENNReal.ofReal v ≤ ENNReal.ofReal (1+c.rho) * infArea S) :
    c.g.HC ↔ v < c.budget := by
  obtain ⟨hr,_,hl,hu⟩ := c.approximation
  have k : 0 < 1+c.rho := by linarith
  have y : 0 < c.yes := by
    unfold Scale.yes
    exact mul_pos c.positive.2.2.2 (by linarith [c.positive.2.1,c.n5])
  constructor
  · intro hc
    have eq := hi.trans (mul_le_mul_right (gap.bounds.1 hc) _)
    rw [← ENNReal.ofReal_mul k.le] at eq
    exact ((ENNReal.ofReal_le_ofReal_iff (mul_pos k y).le).mp eq).trans_lt hl
  intro small
  by_contra hn
  have e := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg k.le hv)).mp
    ((gap.bounds.2 hn).trans lo)
  exact (not_lt.mpr e) ((mul_lt_mul_of_pos_left small k).trans hu)

end SpatialGap

theorem lower_gap (c : Scale) : SpatialGap c (lowerSheets c) := by
  constructor
  · rintro _ ⟨_,pan,⟨rig⟩,_⟩
    exact ⟨_,pan.project rig⟩
  · intro path
    obtain ⟨hp,h,_⟩ := lower_exists c (c.g.hp_to_hc path)
    exact ⟨_,hp,h⟩

theorem lower_decision (c : Scale) :
    (c.g.HC ↔ infArea (lowerSheets c) ≤ ENNReal.ofReal c.budget) ∧
    (c.g.HC ↔ ∃ P ∈ lowerSheets c, area P ≤ c.budget) := (lower_gap c).decision

theorem lower_decode (c : Scale) {v : ℝ} (hv : 0 ≤ v)
    (lo : infArea (lowerSheets c) ≤ ENNReal.ofReal ((1+c.rho)*v))
    (hi : ENNReal.ofReal v ≤ ENNReal.ofReal (1+c.rho) * infArea (lowerSheets c)) :
    c.g.HC ↔ v < c.budget := (lower_gap c).decode hv lo hi

end
end Origamizer

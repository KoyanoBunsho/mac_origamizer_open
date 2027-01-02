import Origamizer.Guide
import Origamizer.Paper

/-! Threshold separation, including nonattained infima and two-sided value
estimates. Feasibility of a full folded state is an explicit hypothesis
in the transfer result, never an axiom or part of the definition of HC. -/
open Set MeasureTheory
namespace Origamizer
noncomputable section
abbrev Sheets := Set (Set Plane)
def opt (F : Sheets) : ℝ := sInf (area '' F)

structure Gap (c : Scale) (F : Sheets) : Prop where
  exists_sheet : F.Nonempty
  sound : ∀ P ∈ F, ∃ f, Projection c P f
  complete : c.g.HP → ∃ P ∈ F, area P ≤ c.yes

namespace Gap
variable {c : Scale} {F : Sheets} (h : Gap c F)
include h

theorem hi (hyes : c.g.HC) : opt F ≤ c.yes := by
  obtain ⟨P,hp,ha⟩ := h.complete (c.g.hc_to_hp hyes)
  have hb : BddBelow (area '' F) := by
    refine ⟨0,?_⟩
    rintro _ ⟨p,_,rfl⟩
    exact ENNReal.toReal_nonneg
  exact le_trans (csInf_le hb ⟨P,hp,rfl⟩) ha

theorem lo (hno : ¬ c.g.HC) : c.no ≤ opt F := by
  apply le_csInf (h.exists_sheet.image area)
  rintro _ ⟨P,hp,rfl⟩
  obtain ⟨f,hf⟩ := h.sound P hp
  exact (hf.lower_bound hno).le

theorem decision : c.g.HC ↔ opt F ≤ c.budget := by
  constructor
  · exact fun hy => (h.hi hy).trans c.gap.1.le
  · intro hb
    by_contra hn
    exact (not_le.mpr c.gap.2) ((h.lo hn).trans hb)

theorem attained : c.g.HC ↔ ∃ P ∈ F, area P ≤ c.budget := by
  constructor
  · intro hy
    obtain ⟨P,hp,ha⟩ := h.complete (c.g.hc_to_hp hy)
    exact ⟨P,hp,ha.trans c.gap.1.le⟩
  · rintro ⟨P,hp,ha⟩
    obtain ⟨f,hf⟩ := h.sound P hp
    by_contra hn
    exact (not_le.mpr (c.gap.2.trans (hf.lower_bound hn))) ha

theorem decode {v : ℝ} (hl : opt F / (1+c.rho) ≤ v)
    (hu : v ≤ (1+c.rho)*opt F) : c.g.HC ↔ v < c.budget := by
  obtain ⟨hr,_,h₁,h₂⟩ := c.approximation
  have hr' : 0 < 1+c.rho := by linarith
  constructor
  · intro hc
    exact hu.trans_lt ((mul_le_mul_of_nonneg_left (h.hi hc) hr'.le).trans_lt h₁)
  · intro hv
    by_contra hn
    have hv' := (div_le_iff₀ hr').mp hl
    have ht := mul_lt_mul_of_pos_left hv hr'
    linarith [h.lo hn]

end Gap

def relaxed (c : Scale) : Sheets := {P | ∃ f, Projection c P f}

private theorem speed (a : Site) (xs : List Site) :
    ∃ d : ℝ, 0 < d ∧ (a :: xs).IsChain (Guide.Steps d) := by
  induction xs generalizing a with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons b xs ih =>
    obtain ⟨d,hd,hc⟩ := ih b
    let e := dist2 (pos a) (pos b)
    let v := max d (1+e)
    have hv : d ≤ v := le_max_left _ _
    have he : 1+e ≤ v := le_max_right _ _
    refine ⟨v,hd.trans_le hv,List.isChain_cons_cons.mpr ⟨?_,?_⟩⟩
    · change e ≤ v^2; nlinarith [sq_nonneg (v-1)]
    · exact hc.imp (by intro p q h; unfold Guide.Steps at *; nlinarith)

theorem relaxed_gap (c : Scale) : Gap c (relaxed c) := by
  constructor
  · obtain ⟨d,hd,hc⟩ := speed s (c.g.rest ++ [leaf])
    obtain ⟨f,hf⟩ := Guide.rectangle c _ (List.Perm.refl _) hd hc
    exact ⟨_,f,hf⟩
  · exact fun _ hp => hp
  · rintro ⟨xs,hp,hpath⟩
    obtain ⟨f,hf⟩ := Guide.rectangle c xs hp zero_lt_one (hpath.imp (fun _ _ h => Guide.unit h))
    refine ⟨_,⟨f,hf⟩,?_⟩
    obtain ⟨_,hw,_,hh⟩ := c.positive
    have hl : c.n = (xs.length : ℝ)+1 := by unfold Scale.n; rw [← hp.length_eq]; simp
    rw [area_rect (by positivity) hh.le]
    unfold Scale.yes
    rw [hl]; linarith

theorem relaxed_decision (c : Scale) : c.g.HC ↔ opt (relaxed c) ≤ c.budget :=
  (relaxed_gap c).decision

theorem relaxed_decode (c : Scale) {v : ℝ}
    (hl : opt (relaxed c) / (1+c.rho) ≤ v)
    (hu : v ≤ (1+c.rho)*opt (relaxed c)) : c.g.HC ↔ v < c.budget :=
  (relaxed_gap c).decode hl hu

/-- Interface for the full paper problem. It is essential to prove the last
premise for the actual target, including nonpenetration and watertightness.
The local patch lemmas alone do not give this premise. -/
theorem transfer (c : Scale) (F : Sheets) (hne : F.Nonempty)
    (project : ∀ P ∈ F, ∃ f, Projection c P f)
    (fold : c.g.HP → ∃ m ≤ c.M, c.paper m ∈ F) : Gap c F := by
  refine ⟨hne,project,?_⟩
  intro hp
  obtain ⟨m,hm,hp'⟩ := fold hp
  exact ⟨_,hp',(c.upper_bound hm).le⟩

end
end Origamizer

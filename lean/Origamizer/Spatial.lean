import Origamizer.Decision

/-! Relating spatial distance contraction to the projection lower bound.
It suffices to know the images and paper distances of the two endpoints
of each long centreline. The entire centreline is then forced. -/
open Set
namespace Origamizer
noncomputable section

abbrev Space := Plane × ℝ
def spaceSq (a b : Space) := dist2 a.1 b.1 + (a.2-b.2)^2

/-- Necessary data after normalizing the seamless reference face.
No layer-order or covering requirement is built into this relaxation. -/
structure LowerFaces (c : Scale) (P : Set Plane) (f : Plane → Space) : Prop
    extends Frame P c.W c.H where
  short : ∀ p ∈ P, ∀ q ∈ P, spaceSq (f p) (f q) ≤ dist2 p q
  reference : ∀ p ∈ rect c.W c.H, f p = ((p.1-c.W-1/2,0),p.2)
  ends : ∀ q ∈ c.g.sites, ∃ a ∈ P, ∃ b ∈ P, dist2 a b = c.H^2 ∧
    f a = (pos q,0) ∧ f b = (pos q,c.H)

private theorem segment_scale {a b : Plane} {u v : ℝ} (he : u+v = 1) :
    dist2 (u • a + v • b) a = v^2 * dist2 a b ∧
    dist2 (u • a + v • b) b = u^2 * dist2 a b := by
  simp only [dist2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show u = 1-v by linarith]
  constructor <;> ring

theorem LowerFaces.project {c : Scale} {P : Set Plane} {f : Plane → Space}
    (h : LowerFaces c P f) : Projection c P (fun p => (f p).1) := by
  refine ⟨h.toFrame,?_,?_,?_⟩
  · intro p hp q hq
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h.short _ hp _ hq)
  · intro p hp; rw [h.reference p hp]
  intro q hq
  obtain ⟨a,ha,b,hb,hlen,fa,fb⟩ := h.ends q hq
  refine ⟨a,ha,b,hb,hlen,?_⟩
  rintro _ ⟨u,v,hu,hv,he,rfl⟩
  let p := u • a + v • b
  have hp : p ∈ P := h.conv ha hb hu hv he
  obtain ⟨sa,sb⟩ := segment_scale (a := a) (b := b) he
  have h₁ := h.short p hp a ha
  have h₂ := h.short p hp b hb
  rw [fa,spaceSq,sa,hlen] at h₁
  rw [fb,spaceSq,sb,hlen] at h₂
  simp only [sub_zero] at h₁ h₂
  have hz : dist2 (f p).1 (pos q) ≤ 0 := by
    rcases le_total (v*c.H) (f p).2 with hl|hl
    · have hh := mul_nonneg hv h.h.le
      have hs : (v*c.H)^2 ≤ (f p).2^2 := by gcongr
      linarith
    · have hh := mul_nonneg hu h.h.le
      have ht : u*c.H ≤ c.H-(f p).2 := by linarith [congrArg (fun z => z*c.H) he]
      have hs : (u*c.H)^2 ≤ (c.H-(f p).2)^2 := by gcongr
      linarith
  change (f p).1 = pos q
  unfold dist2 at hz
  apply Prod.ext
  · nlinarith [sq_nonneg ((f p).1.2-(pos q).2)]
  · nlinarith [sq_nonneg ((f p).1.1-(pos q).1)]

theorem LowerFaces.lower_bound {c : Scale} {P : Set Plane} {f : Plane → Space}
    (h : LowerFaces c P f) (hn : ¬ c.g.HC) : c.no < area P :=
  h.project.lower_bound hn

/-- Additional requirements can encode an actual target. The complete
folding theorem needs the two existence premises for those requirements. -/
def sheets (c : Scale) (requirements : Set Plane → (Plane → Space) → Prop) : Sheets :=
  {P | ∃ f, LowerFaces c P f ∧ requirements P f}

theorem spatial_transfer (c : Scale) (requirements : Set Plane → (Plane → Space) → Prop)
    (exists_fold : (sheets c requirements).Nonempty)
    (construct : c.g.HP → ∃ m ≤ c.M, ∃ f, LowerFaces c (c.paper m) f ∧
      requirements (c.paper m) f) : Gap c (sheets c requirements) := by
  apply transfer c _ exists_fold
  · rintro P ⟨f,hf,_⟩
    exact ⟨_,hf.project⟩
  · exact construct

end
end Origamizer

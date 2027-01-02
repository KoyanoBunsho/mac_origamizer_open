import Origamizer.Contour

/-! A polygonal loop is simple if equal values at distinct ordered
parameters are possible only at the first and last parameter. -/
namespace Origamizer.Contour
open Set Function
noncomputable section
variable {a b d : Plane} {p : Path a b} {q : Path b d}

def Simple (p : Path a b) := ∀ s t : unitInterval, s < t → p s = p t → s = 0 ∧ t = 1

theorem Simple.inj (h : Simple p) (ne : a ≠ b) : Injective p := by
  have no : ∀ s t, s < t → p s ≠ p t := by
    intro s t lt e
    obtain ⟨rfl,rfl⟩ := h s t lt e
    exact ne (by simpa using e)
  intro s t e
  exact le_antisymm (not_lt.mp (fun h => no _ _ h e.symm)) (not_lt.mp (fun h => no _ _ h e))

theorem stitch (hp : Injective p) (hq : Injective q)
    (meet : ∀ z ∈ range p, z ∈ range q → z = b ∨ z = a ∧ z = d) :
    Simple (p.trans q) := by
  intro s t st eq
  change (s:ℝ) < t at st
  have val : ∀ {x y : unitInterval}, x = y → x.val = y.val := fun h => congrArg Subtype.val h
  rw [Path.trans_apply,Path.trans_apply] at eq
  split_ifs at eq with u v v
  · have h := val (hp eq)
    dsimp at h; linarith
  · rcases meet _ (mem_range_self _) ⟨_,eq.symm⟩ with e|⟨e,r⟩
    · have h := val (hq (eq.symm.trans (e.trans q.source.symm)))
      simp at h; linarith
    · have h := val (hp (e.trans p.source.symm))
      have j := val (hq (eq.symm.trans (r.trans q.target.symm)))
      simp at h j
      exact ⟨h, Subtype.ext (show (t:ℝ) = 1 by linarith)⟩
  · linarith
  · have h := val (hq eq)
    dsimp at h; linarith

theorem splice (hp : Injective p) (hq : Injective q) (ne : a ≠ d)
    (meet : ∀ z ∈ range p, z ∈ range q → z = b) : Injective (p.trans q) :=
  (stitch hp hq (fun z h k => .inl (meet z h k))).inj ne

theorem edge (h : a ≠ b) : Injective (Path.segment a b) := by
  intro s t eq
  rw [Path.segment_apply,Path.segment_apply] at eq
  exact Subtype.ext (AffineMap.lineMap_injective ℝ h eq)

variable {x y u v z : ℝ}

theorem graph_iff {f : ℝ → ℝ}
    (lin : ∀ a b, a+b = 1 → f (a*x+b*y) = a*f x+b*f y) (xy : x ≤ y) :
    (u,v) ∈ range (Path.segment (x,f x) (y,f y)) ↔ x ≤ u ∧ u ≤ y ∧ v = f u := by
  rw [Path.range_segment]
  constructor
  · rintro ⟨a,b,ha,hb,he,e⟩
    simp only [Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨by nlinarith [congrArg (· * x) he],by nlinarith [congrArg (· * y) he],(lin a b he).symm⟩
  rintro ⟨l,r,rfl⟩
  obtain ⟨a,b,ha,hb,he,hu⟩ := (Icc_subset_segment (𝕜 := ℝ) (show u ∈ Icc x y from ⟨l,r⟩))
  simp only [smul_eq_mul] at hu
  exact ⟨a,b,ha,hb,he,Prod.ext hu (by simp [← hu,lin a b he])⟩

theorem horiz (xy : x ≤ y) :
    (u,v) ∈ range (Path.segment (x,z) (y,z)) ↔ x ≤ u ∧ u ≤ y ∧ v = z :=
  graph_iff (f := fun _ => z) (by intro a b he; dsimp; rw [← add_mul,he,one_mul]) xy

theorem vert (xy : x ≤ y) :
    (u,v) ∈ range (Path.segment (z,x) (z,y)) ↔ u = z ∧ x ≤ v ∧ v ≤ y := by
  rw [Path.range_segment]
  constructor
  · rintro ⟨a,b,ha,hb,he,e⟩
    simp only [Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨by rw [← add_mul,he,one_mul],by nlinarith [congrArg (· * x) he],by nlinarith [congrArg (· * y) he]⟩
  rintro ⟨rfl,l,r⟩
  obtain ⟨a,b,ha,hb,he,hv⟩ := Icc_subset_segment (𝕜 := ℝ) (show v ∈ Icc x y from ⟨l,r⟩)
  exact ⟨a,b,ha,hb,he,Prod.ext (by simp; rw [← add_mul,he,one_mul]) hv⟩

theorem reverse {a b : Plane} :
    range (Path.segment a b) = range (Path.segment b a) := by
  rw [Path.range_segment,Path.range_segment,segment_symm]

end
end Origamizer.Contour

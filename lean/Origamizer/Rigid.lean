import Origamizer.Spatial

/-! No global shortness premise is needed for a finite closed cover by
rigid pieces. An entire convex panel can be certified at its corners. -/
open Set
namespace Origamizer
noncomputable section

/-- Monotone propagation on each of finitely many closed cells of a
segment. Cells need not be intervals and no generic position is used. -/
theorem along_cover {ι : Type} [Finite ι] (cell : ι → Set ℝ)
    (closed : ∀ i, IsClosed (cell i))
    (cover : ∀ t ∈ Icc (0:ℝ) 1, ∃ i, t ∈ cell i)
    (good : ℝ → Prop) (start : good 0)
    (step : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, t ∈ cell i → good t →
      ∀ s ∈ Icc (0:ℝ) 1, s ∈ cell i → t < s → good s) : good 1 := by
  let A := {i : ι | ∃ t ∈ Icc (0:ℝ) 1, t ∈ cell i ∧ good t}
  let U := ⋃ i : A, cell i.val
  have hu : IsClosed U := isClosed_iUnion_of_finite (fun i => closed i.val)
  have h0 : 0 ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨i,hi⟩ := cover _ h0
  have hne : (Icc (0:ℝ) 1 ∩ U).Nonempty :=
    ⟨0,h0,mem_iUnion.mpr ⟨⟨i,0,h0,hi,start⟩,hi⟩⟩
  obtain ⟨t,⟨ht,hU⟩,mx⟩ := (isCompact_Icc.inter_right hu).exists_isGreatest hne
  have gt : good t := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hU
    obtain ⟨s,hs,hjs,gs⟩ := j.property
    rcases (mx (show s ∈ Icc (0:ℝ) 1 ∩ U from ⟨hs,mem_iUnion.mpr ⟨j,hjs⟩⟩)).eq_or_lt with e|e
    · rwa [← e]
    · exact step j.val s hs hjs gs t ht hj e
  rcases ht.2.eq_or_lt with e|e
  · rwa [← e]
  let V := ⋃ i : {i : ι // t ∉ cell i}, cell i.val
  have hv : IsClosed V := isClosed_iUnion_of_finite (fun i => closed i.val)
  have out : t ∈ Vᶜ := fun h => by
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact j.property hj
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hv.isOpen_compl _ out
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min e (show t < t+r by linarith))
  have hss : s ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans hs.le,(lt_min_iff.mp hs').1.le⟩
  obtain ⟨j,hj⟩ := cover s hss
  have hjt : t ∈ cell j := by
    by_contra h
    have hsV : s ∈ V := mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩
    exact sub (show s ∈ Metric.ball t r by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hs)]
      linarith [(lt_min_iff.mp hs').2]) hsV
  exact (not_le.mpr hs (mx ⟨hss,mem_iUnion.mpr ⟨⟨j,t,ht,hjt,gt⟩,hj⟩⟩)).elim

private theorem combine {a b c : Space} {t s D : ℝ} (ht : 0 < t) (hs : t < s)
    (h : spaceSq a b ≤ t^2*D) (h' : spaceSq b c ≤ (s-t)^2*D) :
    spaceSq a c ≤ s^2*D := by
  have pos : 0 < s := ht.trans hs
  apply le_of_mul_le_mul_left _ (mul_pos ht (sub_pos.mpr hs))
  have x := mul_le_mul_of_nonneg_left h (mul_pos pos (sub_pos.mpr hs)).le
  have y := mul_le_mul_of_nonneg_left h' (mul_pos pos ht).le
  unfold spaceSq dist2 at *
  linarith only [x,y,sq_nonneg ((s-t)*(a.1.1-b.1.1)-t*(b.1.1-c.1.1)),
    sq_nonneg ((s-t)*(a.1.2-b.1.2)-t*(b.1.2-c.1.2)),
    sq_nonneg ((s-t)*(a.2-b.2)-t*(b.2-c.2))]

structure RigidCover (P : Set Plane) (f : Plane → Space) where
  size : ℕ
  piece : Fin size → Set Plane
  closed : ∀ i, IsClosed (piece i)
  cover : ∀ x ∈ P, ∃ i, x ∈ piece i
  rigid : ∀ i, ∀ x ∈ piece i, ∀ y ∈ piece i, spaceSq (f x) (f y) = dist2 x y

variable {P : Set Plane} {f : Plane → Space}

theorem RigidCover.short (h : RigidCover P f) (cv : Convex ℝ P) :
    ∀ x ∈ P, ∀ y ∈ P, spaceSq (f x) (f y) ≤ dist2 x y := by
  intro x hx y hy
  let g := fun t : ℝ => (1-t) • x + t • y
  have eq : ∀ t s, dist2 (g t) (g s) = (s-t)^2*dist2 x y := by
    intro t s
    simp [dist2,g]; ring
  let C := fun i => g ⁻¹' h.piece i
  have hc : ∀ i, IsClosed (C i) := fun i => (h.closed i).preimage (by unfold g; fun_prop)
  have all : ∀ t ∈ Icc (0:ℝ) 1, ∃ i, t ∈ C i := fun t ht =>
    h.cover _ (cv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring))
  let good := fun t : ℝ => spaceSq (f (g 0)) (f (g t)) ≤ t^2*dist2 x y
  suffices good 1 by simpa [good,g] using this
  apply along_cover C hc all good (by simp [good,spaceSq,dist2])
  intro i t ht hti h₀ s _ hsi hts
  have e := (h.rigid i (g t) hti (g s) hsi).trans (eq t s)
  rcases ht.1.eq_or_lt with hzero|hp
  · subst t
    simpa [good] using e.le
  exact combine hp hts h₀ e.le

theorem RigidCover.lowerFaces {c : Scale} (h : RigidCover P f)
    (frame : Frame P c.W c.H)
    (ref : ∀ p ∈ rect c.W c.H, f p = ((p.1-c.W-1/2,0),p.2))
    (ends : ∀ q ∈ c.g.sites, ∃ a ∈ P, ∃ b ∈ P, dist2 a b = c.H^2 ∧
      f a = (pos q,0) ∧ f b = (pos q,c.H)) : LowerFaces c P f :=
  ⟨frame,h.short frame.conv,ref,ends⟩

private theorem eq_of_sq {x y : Space} (h : spaceSq x y ≤ 0) : x = y := by
  unfold spaceSq dist2 at h
  have h₁ := sq_nonneg (x.1.1-y.1.1)
  have h₂ := sq_nonneg (x.1.2-y.1.2)
  have h₃ := sq_nonneg (x.2-y.2)
  exact Prod.ext (Prod.ext (by nlinarith) (by nlinarith)) (by nlinarith)

private theorem variance (p x y : Space) {a b : ℝ} (e : a+b=1) :
    spaceSq p (a • x + b • y) =
      a*spaceSq p x + b*spaceSq p y - a*b*spaceSq x y := by
  simp only [spaceSq,dist2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show a = 1-b by linarith]
  ring

/-- Checking all vertices of a panel suffices, even when the original
crease subdivision is finer than the stated panel. This is metric only:
the outermost-layer test is separate. -/
theorem corners {g : Plane → Space} (cv : Convex ℝ P)
    (short : ∀ x ∈ P, ∀ y ∈ P, spaceSq (f x) (f y) ≤ dist2 x y)
    (rigid : ∀ x y, spaceSq (g x) (g y) = dist2 x y)
    {S : Set Plane} (sub : S ⊆ P) (matchV : ∀ x ∈ S, f x = g x) :
    ∀ x ∈ convexHull ℝ S, x ∈ P ∧ f x = g x := by
  let T := {p | p ∈ P ∧ f p = g p}
  suffices Convex ℝ T from convexHull_min (fun p hp => ⟨sub hp,matchV p hp⟩) this
  rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩ a b ha hb e
  let z := a • x + b • y
  have hz : z ∈ P := cv hx hy ha hb e
  have sum : a*dist2 z x + b*dist2 z y - a*b*dist2 x y = 0 := by
    simp only [z,dist2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rw [show a=1-b by linarith]; ring
  have h₁ : f z = a • g x + b • g y := by
    apply eq_of_sq
    rw [variance _ _ _ e,rigid,← ex,← ey]
    linarith only [sum,mul_le_mul_of_nonneg_left (short z hz x hx) ha,
      mul_le_mul_of_nonneg_left (short z hz y hy) hb]
  have h₂ : g z = a • g x + b • g y := by
    apply eq_of_sq
    rw [variance _ _ _ e,rigid,rigid,rigid,sum]
  exact ⟨hz,h₁.trans h₂.symm⟩

end
end Origamizer

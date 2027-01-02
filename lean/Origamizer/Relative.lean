import Origamizer.Obstruction
import Origamizer.Comb
import Origamizer.Sync

/-! Interfaces between the target mesh, estimates and folding data. -/
open Set
namespace Origamizer
noncomputable section

variable {c : Scale} {Q : Set Space}

/-- Geometric hypotheses testable face by face on a finite mesh.
The first family contains the lower vertical strips. -/
structure RowPanels (c : Scale) (Q : Set Space) : Prop where
  closed : IsClosed Q
  left : ∀ p ∈ Q, c.x0 ≤ p.1.1
  anchors : ∀ h ∈ Icc 0 c.H, c.anchor h ∈ Q
  planes : ∃ X : Set ℝ, ∃ I : Set ℤ, X.Finite ∧ I.Finite ∧
    ∀ p ∈ Q, (∃ k ∈ I, p.1.2 = k) ∨ (p.1.1 ∈ X ∧ c.H < p.2)

theorem RowPanels.rows (a : RowPanels c Q) : Rows c Q := by
  obtain ⟨_,_,_,_,s⟩ := a.planes
  intro p hp h
  rcases s p hp with ⟨k,_,e⟩|⟨_,hh⟩
  · exact ⟨k,e⟩
  · exact (not_lt.mpr h.le hh).elim

theorem RowPanels.walls (a : RowPanels c Q) {h : ℝ} (hh : h ≤ c.H) : Walls Q c.x0 h := by
  obtain ⟨X,I,hx,hi,s⟩ := a.planes
  refine ⟨a.closed,a.left,X,(fun k : ℤ => (k:ℝ)) '' I,hx,hi.image _,?_,?_⟩
  · intro p hp
    rcases s p hp with ⟨k,hk,e⟩|⟨hk,_⟩
    · exact Or.inr ⟨k,hk,e.symm⟩
    · exact Or.inl hk
  · intro p hp he
    rcases s p hp with ⟨k,hk,e⟩|⟨_,hle⟩
    · exact ⟨k,hk,e.symm⟩
    · linarith

theorem RowPanels.height (a : RowPanels c Q) {d : ℝ} (hd : 0 ≤ d)
    (bound : ∀ p ∈ Q, ∀ q ∈ Q, spaceSq p q ≤ d^2) : c.H ≤ d := by
  have hh := c.positive.2.2.2.le
  have h := bound _ (a.anchors 0 ⟨le_rfl,hh⟩) _ (a.anchors c.H ⟨hh,le_rfl⟩)
  simp [Scale.anchor,spaceSq,dist2] at h
  exact le_of_sq_le_sq h hd

theorem RowPanels.permitted (a : RowPanels c Q) {P : Set Plane} {f : Plane → Space}
    (env : ∀ p ∈ P, c.envelope (f p)) : f '' P ⊆ c.wholeBalls Q := by
  rintro _ ⟨p,hp,rfl⟩
  exact c.offset a.anchors (fun _ hh => a.walls hh.2) (env _ hp)

/-- The interior here is intrinsic to the target, so it is passed
explicitly. Points on interior seams must have lifts too. -/
def Scale.Lifts (c : Scale) (m : ℝ) (f : Plane → Space) (T : Set Space) : Prop :=
  ∀ q ∈ T, ∃ p ∈ interior (c.paper m), f p = q ∧
    (c.H < p.2 ∨ p.1 ≤ c.W ∨ ∃ (i : Fin c.g.sites.length) (s : ℝ),
      0 ≤ s ∧ s ≤ 8*c.n*c.w ∧ |p.1 - c.center i.val s| ≤ c.w/16)

theorem Scale.Lifts.cover {m : ℝ} {f : Plane → Space} {T : Set Space}
    (h : c.Lifts m f T) : T ⊆ f '' c.retained m := by
  intro q hq
  obtain ⟨p,hp,he,hp'⟩ := h q hq
  refine ⟨p,c.retain hp ?_,he⟩
  rcases hp' with h'|h'|⟨i,s,hl,hr,hx⟩
  · exact Or.inl h'
  · exact Or.inr (fun i => Or.inl (h'.trans_lt (c.slots i).1))
  · exact Or.inr (c.clearance i hl hr hx).2.2

/-- Consequences conditional on the availability of actual interior lifts,
an image bound and common wave parametrizations. No layer-order assertion. -/
theorem comb_estimates {m : ℝ} {f : Plane → Space} {T : Set Space}
    {a b : Space} {p : Path a a} {q : Path b b} {k : ℕ}
    (mesh : RowPanels c Q) (hm : c.U ≤ m) (lifts : c.Lifts m f T)
    (env : ∀ x ∈ c.paper m, c.envelope (f x))
    (hp : c.Waves k p) (hq : c.Waves k q)
    (bp : ∀ t, p t ∈ f '' c.paper m) (bq : ∀ t, q t ∈ f '' c.paper m) :
    IsPathConnected (c.retained m) ∧ T ⊆ f '' c.retained m ∧
    f '' c.paper m ⊆ c.wholeBalls Q ∧
    ∃ r, 0 < r ∧ r < c.eps ∧ ∀ t, spaceSq (p t) (q t) ≤ r^2 := by
  have inside : ∀ y ∈ f '' c.paper m, c.envelope y := by
    rintro _ ⟨x,hx,rfl⟩
    exact env x hx
  exact ⟨c.retained_connected hm,lifts.cover,mesh.permitted env,
    Scale.loop_bound hp hq (fun t => inside _ (bp t)) (fun t => inside _ (bq t))⟩

theorem relative_grid (g : Grid) (J : ℕ) (hj : 1 ≤ J)
    {d δ : ℝ} (hd : 0 ≤ d) (hd' : 0 < δ) (hJ : 1/δ ≤ (J:ℝ))
    (mesh : RowPanels (stretched g J hj) Q)
    (bound : ∀ p ∈ Q, ∀ q ∈ Q, spaceSq p q ≤ d^2) :
    let b := stretched g J hj
    (0 < b.eps/d ∧ b.eps/d < δ) ∧ (g.HC ↔ opt (relaxed b) ≤ b.budget) ∧
    ∀ v, opt (relaxed b) / (1+b.rho) ≤ v → v ≤ (1+b.rho)*opt (relaxed b) →
      (g.HC ↔ v < b.budget) := by
  let b := stretched g J hj
  have h := mesh.height hd bound
  exact ⟨⟨(b.relative h).1,b.requested h hd' hJ⟩,relaxed_decision b,
    fun _ hl hu => relaxed_decode b hl hu⟩

/-- Scale-invariant obstruction even if only the infimum is requested. -/
theorem ratio_floor_of_opt {F : Sheets} {e s : ℝ} (hne : F.Nonempty)
    (mesh : RowPanels c Q) (he : 0 ≤ e)
    (realize : ∀ P ∈ F, ∃ f, LowerFaces c P f ∧ Near P f Q e)
    (hb : opt F ≤ c.budget) (hs : 0 < s) (he' : s ≤ c.w/8) :
    16384*c.N ≤ e/s := by
  have h : (1:ℝ)/2 ≤ e := le_of_not_gt fun hlt =>
    not_lt_of_ge hb (small_error_excludes_budget hne mesh.rows he hlt realize)
  have hn := c.positive.1.trans_le c.lo
  calc
    _ = (1/2)/(c.w/8) := by unfold Scale.w; field_simp; ring
    _ ≤ (1/2)/s := div_le_div_of_nonneg_left (by norm_num) hs he'
    _ ≤ _ := div_le_div_of_nonneg_right h hs.le

end
end Origamizer

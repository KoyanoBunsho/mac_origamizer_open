import Origamizer.Rim

namespace Origamizer.Contour
open Set Function
noncomputable section
variable {c : Scale} {m u v x y z : ℝ}

def bay (c : Scale) (x y : ℝ) : Path (x,c.H) (y,c.H) :=
  ((Path.segment (x,c.H) (x,0)).trans (Path.segment (x,0) (y,0))).trans
    (Path.segment (y,0) (y,c.H))

theorem bay_iff (xy : x < y) : (u,v) ∈ range (bay c x y) ↔
    (u = x ∧ 0 ≤ v ∧ v ≤ c.H) ∨ (x ≤ u ∧ u ≤ y ∧ v = 0) ∨
    (u = y ∧ 0 ≤ v ∧ v ≤ c.H) := by
  simp only [bay,Path.trans_range,mem_union,
    reverse (a := (x,c.H)) (b := (x,0)),vert c.positive.2.2.2.le,horiz xy.le,or_assoc]

theorem bay_inj (c : Scale) (xy : x < y) : Injective (bay c x y) := by
  have hh := c.positive.2.2.2
  refine splice (splice (edge ?_) (edge ?_) ?_ ?_) (edge ?_) ?_ ?_
  all_goals try solve | simp only [ne_eq,Prod.mk.injEq]; grind
  all_goals
    rintro ⟨u,v⟩ f g
    simp only [Path.trans_range,mem_union,reverse (a := (x,c.H)) (b := (x,0)),
      vert hh.le,horiz xy.le,Prod.mk.injEq] at *
    grind

theorem across (c : Scale) (xy : x < y) (yz : y < z) :
    Injective ((bay c x y).trans (Path.segment _ (z,c.H))) := by
  have hh := c.positive.2.2.2
  apply splice (bay_inj c xy) (edge (by simp [yz.ne])) (by simp [(xy.trans yz).ne])
  rintro ⟨u,v⟩ f g
  rw [bay_iff xy] at f
  rw [horiz yz.le] at g
  rw [Prod.mk.injEq]
  grind

/-- At and below height H, only the final endpoint of a positive
tail can return to the left of the tail's initial abscissa. -/
theorem walk_simple (l : c.U ≤ m) (h : m ≤ c.M) (n i : ℕ)
    (size : i+n = c.g.sites.length)
    (hx : 0 ≤ x) (hr : x < c.W+c.D) (hl : x < c.left i) :
    Simple (walk c m n i x) ∧
      ∀ u v, (u,v) ∈ range (walk c m n i x) →
        x ≤ u ∨ c.H < v ∨ u = 0 ∧ v = c.H := by
  have hh := c.positive.2.2.2
  induction n generalizing i x with
  | zero =>
    rw [walk]
    change Simple ((bay c x _).trans (rim c m)) ∧
      ∀ u v, (u,v) ∈ range ((bay c x _).trans (rim c m)) → _
    constructor
    · apply stitch (bay_inj c hr) (rim_inj l h)
      rintro ⟨u,v⟩ f g
      rw [bay_iff hr] at f
      have := rim_top l h g
      simp only [Prod.mk.injEq]
      grind
    intro u v p
    rw [Path.trans_range,mem_union,bay_iff hr] at p
    rcases p with p|p
    · grind
    have := rim_top l h p
    grind
  | succ n ih =>
    have f : i < c.g.sites.length := by omega
    obtain ⟨a,b,d,e⟩ := c.slots ⟨i,f⟩
    have pr : 0 < c.right i := (c.positive.2.1.trans a).trans b
    obtain ⟨sim,loc⟩ := ih (i+1) (by omega) pr.le d e
    rw [walk]
    change Simple (((bay c x _).trans _).trans _) ∧
      ∀ u v, (u,v) ∈ range (((bay c x _).trans _).trans _) → _
    constructor
    · apply stitch (across c hl b) (sim.inj (by simp [pr.ne']))
      rintro ⟨u,v⟩ p q
      have := loc _ _ q
      rw [Path.trans_range,mem_union,bay_iff hl,horiz b.le] at p
      simp only [Prod.mk.injEq]
      grind
    intro u v p
    rw [Path.trans_range,mem_union,Path.trans_range,mem_union,bay_iff hl,horiz b.le] at p
    rcases p with p|p
    · grind
    have := loc _ _ p
    grind

theorem loop_simple (l : c.U ≤ m) (h : m ≤ c.M) : Simple (loop c m) := by
  have hw := c.positive.2.1
  exact (walk_simple l h _ 0 (by simp) le_rfl (add_pos hw c.boundsD.1)
    (by unfold Scale.left; simp; linarith)).1

end
end Origamizer.Contour

import Origamizer.Jordan

/-! Incidence of the polygon with the edges of the slots. These
statements concern the initial paper, before applying any fold. -/
namespace Origamizer.Contour
open Set
noncomputable section
variable {c : Scale} {m u v x : ℝ}

theorem avoids_rim (l : c.U ≤ m) (h : m ≤ c.M)
    (inP : (u,v) ∈ c.retained m) : (u,v) ∉ range (rim c m) := by
  rintro p
  obtain ⟨a,b,d,e,f,_⟩ := inP
  change v < cut c u at f
  dsimp at a b d e
  rcases (rim_iff l h).mp p with r|r|r|r <;> grind

theorem avoids_walk (l : c.U ≤ m) (h : m ≤ c.M)
    (inP : (u,v) ∈ c.retained m) (n i : ℕ) (size : i+n = c.g.sites.length)
    (hr : x < c.W+c.D) (hl : x < c.left i) (hx : x = 0 ∨ ¬ c.clear x) :
    (u,v) ∉ range (walk c m n i x) := by
  have no : (u,v) ∉ range (rim c m) := avoids_rim l h inP
  obtain ⟨a,b,d,_,_,f⟩ := inP
  dsimp at a b d f
  induction n generalizing i x with
  | zero =>
    rw [walk]
    change (u,v) ∉ range ((bay c x _).trans (rim c m))
    rw [Path.trans_range,mem_union,bay_iff hr]
    grind
  | succ n ih =>
    have j : i < c.g.sites.length := by omega
    obtain ⟨_,s,t,e⟩ := c.slots ⟨i,j⟩
    have r : ¬ c.clear (c.right i) := by
      intro clear
      have := clear ⟨i,j⟩
      grind
    have next := ih (i+1) (by omega) t e (.inr r)
    have out : c.H < v ∨ u < c.left i ∨ c.right i < u :=
      f.imp_right (fun clear => clear ⟨i,j⟩)
    rw [walk]
    change (u,v) ∉ range (((bay c x _).trans _).trans _)
    rw [Path.trans_range,mem_union,Path.trans_range,mem_union,bay_iff hl,horiz s.le]
    grind

/-- The remaining slot walls and their upper ends, the ground
segments, and the two vertical ends of the bottom strip. -/
def border (c : Scale) (i : ℕ) (x u v : ℝ) : Prop :=
  0 ≤ v ∧ v ≤ c.H ∧
    (u = x ∨ u = c.W+c.D ∨
    (v = 0 ∧ x ≤ u ∧ u ≤ c.W+c.D ∧
      ∀ j : Fin c.g.sites.length, u ≤ c.left j.val ∨ c.right j.val ≤ u) ∨
    ∃ j : Fin c.g.sites.length, i ≤ j.val ∧ c.left j.val ≤ u ∧ u ≤ c.right j.val ∧
      (u = c.left j.val ∨ u = c.right j.val ∨ v = c.H))

theorem hits_walk (n i : ℕ) (size : i+n = c.g.sites.length)
    (hr : x < c.W+c.D) (hl : x < c.left i)
    (p : (u,v) ∈ range (rim c m) ∨ border c i x u v) :
    (u,v) ∈ range (walk c m n i x) := by
  induction n generalizing i x with
  | zero =>
    rw [walk]
    change (u,v) ∈ range ((bay c x _).trans (rim c m))
    rw [Path.trans_range,mem_union,bay_iff hr]
    rcases p with p|⟨a,b,r|r|r|⟨j,hj,_⟩⟩
    · exact .inr p
    · exact .inl (.inl ⟨r,a,b⟩)
    · exact .inl (.inr (.inr ⟨r,a,b⟩))
    · exact .inl (.inr (.inl ⟨r.2.1,r.2.2.1,r.1⟩))
    · omega
  | succ n ih =>
    have j : i < c.g.sites.length := by omega
    obtain ⟨_,s,t,e⟩ := c.slots ⟨i,j⟩
    have next := ih (i+1) (by omega) t e
    rw [walk]
    change (u,v) ∈ range (((bay c x _).trans _).trans _)
    rw [Path.trans_range,mem_union,Path.trans_range,mem_union,bay_iff hl,horiz s.le]
    rcases p with p|⟨a,b,r|r|r|⟨k,hk,L,R,y⟩⟩
    · exact .inr (next (.inl p))
    · exact .inl (.inl (.inl ⟨r,a,b⟩))
    · exact .inr (next (.inr ⟨a,b,.inr (.inl r)⟩))
    · rcases r.2.2.2 ⟨i,j⟩ with p|p
      · exact .inl (.inl (.inr (.inl ⟨r.2.1,p,r.1⟩)))
      exact .inr (next (.inr ⟨a,b,.inr (.inr (.inl ⟨r.1,p,r.2.2⟩))⟩))
    rcases hk.eq_or_lt with he|he
    · rw [← he] at L R y
      rcases y with y|y|y
      · exact .inl (.inl (.inr (.inr ⟨y,a,b⟩)))
      · exact .inr (next (.inr ⟨a,b,.inl y⟩))
      exact .inl (.inr ⟨L,R,y⟩)
    exact .inr (next (.inr ⟨a,b,.inr (.inr (.inr ⟨k,he,L,R,y⟩))⟩))

end
end Origamizer.Contour

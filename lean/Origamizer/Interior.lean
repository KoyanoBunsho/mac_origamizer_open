import Origamizer.Inside

/-! The retained open set is exactly the points in bounded components
of the complement of the polygonal loop. -/
namespace Origamizer.Contour
open Set
noncomputable section
variable {c : Scale} {m x u v : ℝ}

theorem slot_open (l : c.U ≤ m) (h : m ≤ c.M) (j : Fin c.g.sites.length)
    (a : c.left j.val < u) (b : u < c.right j.val) (low : v < c.H)
    (n i : ℕ) (size : i+n = c.g.sites.length) (ji : i ≤ j.val) (hl : x < c.left i) :
    (u,v) ∉ range (walk c m n i x) := by
  have pos := ((c.positive.2.1.trans (c.slots j).1).trans a).ne'
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    have step : i < c.g.sites.length := by omega
    obtain ⟨g,s,t,e⟩ := c.slots ⟨i,step⟩
    have le : c.left i ≤ c.left j.val := by
      rcases ji.eq_or_lt with eq|lt
      · exact le_of_eq (congrArg c.left eq)
      exact (s.trans (c.ordered lt)).le
    have next : (u,v) ∉ range (walk c m n (i+1) (c.right i)) := by
      rcases ji.eq_or_lt with eq|lt
      · have loc := (walk_simple l h n (i+1) (by omega)
          ((c.positive.2.1.trans g).trans s).le t e).2
        intro hit
        have := loc _ _ hit
        grind
      exact ih (i+1) (by omega) lt e
    rw [walk]
    change (u,v) ∉ range (((bay c x _).trans _).trans _)
    rw [Path.trans_range,mem_union,Path.trans_range,mem_union,bay_iff hl,horiz s.le]
    grind

def inside (C : Set Plane) : Set Plane :=
  {p | p ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ p)}

/-- A bounded component cannot contain an entire vertical half-line. -/
theorem bracket {C : Set Plane} (p : (u,v) ∈ inside C) :
    (∃ a ≤ v, (u,a) ∈ C) ∧ (∃ b ≥ v, (u,b) ∈ C) := by
  obtain ⟨R,hR⟩ := Metric.isBounded_iff.mp p.2
  have hp := mem_connectedComponentIn (show (u,v) ∈ Cᶜ from p.1)
  have bound : ∀ y : ℝ, (u,y) ∈ connectedComponentIn Cᶜ (u,v) → |v-y| ≤ R := by
    intro y hy
    have := hR hp hy
    rw [Prod.dist_eq] at this
    exact (show |v-y| = dist v y from (Real.dist_eq v y).symm).trans_le ((le_max_right _ _).trans this)
  have hr : 0 ≤ R := by simpa using bound _ hp
  constructor
  · by_contra! no
    have cv : Convex ℝ ({u} ×ˢ Iic v : Set Plane) := (convex_singleton _).prod (convex_Iic _)
    have sub : ({u} ×ˢ Iic v : Set Plane) ⊆ Cᶜ := by
      rintro ⟨x,y⟩ ⟨(rfl : x = u),hy⟩
      exact no y hy
    have mem : (u,v) ∈ ({u} ×ˢ Iic v : Set Plane) := ⟨rfl,show v ≤ v from le_rfl⟩
    have incl := (cv.isPreconnected.subset_connectedComponentIn mem sub)
    have := (abs_le.mp (bound (v-R-1) (incl ⟨rfl,show v-R-1 ≤ v by linarith⟩))).2
    linarith
  · by_contra! no
    have cv : Convex ℝ ({u} ×ˢ Ici v : Set Plane) := (convex_singleton _).prod (convex_Ici _)
    have sub : ({u} ×ˢ Ici v : Set Plane) ⊆ Cᶜ := by
      rintro ⟨x,y⟩ ⟨(rfl : x = u),hy⟩
      exact no y hy
    have mem : (u,v) ∈ ({u} ×ˢ Ici v : Set Plane) := ⟨rfl,show v ≤ v from le_rfl⟩
    have incl := (cv.isPreconnected.subset_connectedComponentIn mem sub)
    have := (abs_le.mp (bound (v+R+1) (incl ⟨rfl,show v ≤ v+R+1 by linarith⟩))).1
    linarith

theorem inside_eq (l : c.U ≤ m) (h : m ≤ c.M)
    (paper : range (loop c m) ⊆ c.paper m) :
    inside (range (loop c m)) = c.retained m := by
  apply Subset.antisymm
  · rintro ⟨u,v⟩ p
    obtain ⟨⟨a,ha,pa⟩,⟨b,hb,pb⟩⟩ := bracket p
    have line : (u,v) ∈ range (Path.segment (u,a) (u,b)) :=
      (vert (ha.trans hb)).mpr ⟨rfl,ha,hb⟩
    rw [Path.range_segment] at line
    have inP := (c.convex_paper _).segment_subset (paper pa) (paper pb) line
    by_contra out
    apply p.1
    apply hits l h inP out
    intro j
    by_contra! slot
    exact slot_open l h j slot.2.1 slot.2.2 (ha.trans_lt slot.1) _ 0
      (by simp) (Nat.zero_le _) (by unfold Scale.left; simp; linarith [c.positive.2.1]) pa
  intro p hp
  exact ⟨misses l h hp,by rw [component l h hp]; exact bounded _ _⟩

end
end Origamizer.Contour

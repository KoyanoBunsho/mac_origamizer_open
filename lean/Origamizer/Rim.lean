import Origamizer.Simple

namespace Origamizer.Contour
open Set Function
noncomputable section
variable {c : Scale} {m u v x y z : ℝ}

def cut (c : Scale) (x : ℝ) := c.H+c.U+c.W*(c.W-x)

theorem corners (l : c.U ≤ m) (h : m ≤ c.M) :
    0 < knee c m ∧ knee c m < c.W+c.D ∧
    c.H < c.H+c.U-c.W*c.D ∧ c.H+c.U-c.W*c.D < c.H+m ∧
    cut c (knee c m) = c.H+m ∧ cut c (c.W+c.D) = c.H+c.U-c.W*c.D := by
  have hw := c.positive.2.1
  have hd := c.boundsD.1
  have hr := c.boundsD.2.2
  have hu := Track.cutoff c
  have cap := c.headroom.1
  have e : c.W * (c.W - knee c m) = m-c.U := by
    unfold knee
    field_simp
    ring
  unfold cut
  split_ands <;> nlinarith

theorem slant (l : c.U ≤ m) (h : m ≤ c.M) :
    (u,v) ∈ range (Path.segment (c.W+c.D,c.H+c.U-c.W*c.D) (knee c m,c.H+m)) ↔
      knee c m ≤ u ∧ u ≤ c.W+c.D ∧ v = cut c u := by
  obtain ⟨_,kl,_,_,e,j⟩ := corners l h
  rw [reverse,← e,← j]
  refine graph_iff (f := cut c) ?_ kl.le
  intro a b hab
  unfold cut
  rw [show b = 1-a by linarith]
  ring

theorem rim_iff (l : c.U ≤ m) (h : m ≤ c.M) :
    (u,v) ∈ range (rim c m) ↔
      (u = c.W+c.D ∧ c.H ≤ v ∧ v ≤ c.H+c.U-c.W*c.D) ∨
      (knee c m ≤ u ∧ u ≤ c.W+c.D ∧ v = cut c u) ∨
      (0 ≤ u ∧ u ≤ knee c m ∧ v = c.H+m) ∨
      (u = 0 ∧ c.H ≤ v ∧ v ≤ c.H+m) := by
  obtain ⟨k,_,a,b,_,_⟩ := corners l h
  simp only [rim,Path.trans_range,mem_union,slant l h,vert a.le,
    reverse (a := (knee c m,c.H+m)) (b := ((0:ℝ),c.H+m)),horiz k.le,
    reverse (a := ((0:ℝ),c.H+m)) (b := ((0:ℝ),c.H)),vert (a.trans b).le,or_assoc]

theorem rim_inj (l : c.U ≤ m) (h : m ≤ c.M) : Injective (rim c m) := by
  obtain ⟨k,kr,a,b,e,j⟩ := corners l h
  have r := k.trans kr
  have high := a.trans b
  unfold rim
  dsimp only
  refine splice (splice (splice (edge ?_) (edge ?_) ?_ ?_) (edge ?_) ?_ ?_) (edge ?_) ?_ ?_
  all_goals try solve | simp only [ne_eq,Prod.mk.injEq]; grind
  all_goals
    rintro ⟨x,y⟩ f g
    simp only [Path.trans_range,mem_union,slant l h,vert a.le,
      reverse (a := (knee c m,c.H+m)) (b := ((0:ℝ),c.H+m)),horiz k.le,
      reverse (a := ((0:ℝ),c.H+m)) (b := ((0:ℝ),c.H)),vert high.le,Prod.mk.injEq] at *
  · grind
  · have hw := c.positive.2.1
    unfold cut at *
    rcases f with f|f
    · linarith
    obtain ⟨_,_,rfl⟩ := g
    exact ⟨le_antisymm (le_of_not_gt (fun t => by nlinarith)) f.1,rfl⟩
  · grind

theorem rim_top (l : c.U ≤ m) (h : m ≤ c.M) (p : (u,v) ∈ range (rim c m)) :
    c.H < v ∨ (u = c.W+c.D ∨ u = 0) ∧ v = c.H := by
  obtain ⟨_,_,a,b,_,j⟩ := corners l h
  rcases (rim_iff l h).mp p with r|r|r|r
  · grind
  · left
    have hw := c.positive.2.1
    unfold cut at *
    nlinarith [r.2.1,r.2.2]
  · grind
  · grind

end
end Origamizer.Contour

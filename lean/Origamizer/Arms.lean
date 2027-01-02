import Origamizer.Comb
import Origamizer.Spatial

/-! The two halves of a visit to a grid vertex. A vertical half
uses a 3-4-5 detour. The length parameter starts at the vertex.
All distances use the unscaled coordinates of the reduction. -/
namespace Origamizer.Track
open Set
noncomputable section

/-- A finite subdivision into closed intervals of unit speed. -/
inductive Strokes (f : ℝ → Plane) : ℝ → ℝ → Prop where
  | straight {a b : ℝ}
      (rigid : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist2 (f x) (f y) = (x-y)^2) :
      Strokes f a b
  | join {a b c : ℝ} (l : a ≤ b) (r : b ≤ c)
      (left : Strokes f a b) (right : Strokes f b c) : Strokes f a c

variable {a b w u v σ : ℝ} {f g : ℝ → Plane}

theorem Strokes.congr (h : Strokes f a b) (he : EqOn f g (Icc a b)) :
    Strokes g a b := by
  induction h with
  | straight h =>
    apply Strokes.straight
    intro x hx y hy
    rw [← he hx,← he hy,h x hx y hy]
  | join l r _ _ ih₁ ih₂ =>
    exact .join l r (ih₁ (he.mono (Icc_subset_Icc_right r)))
      (ih₂ (he.mono (Icc_subset_Icc_left l)))

theorem Strokes.range (h : Strokes f a b) {l r : ℝ} (hl : l ≤ r)
    (param : ℝ → ℝ) (iso : ∀ x y, (param x-param y)^2 = (x-y)^2)
    (ends : (param l = a ∧ param r = b ∧ ∀ x y, x ≤ y → param x ≤ param y) ∨
      (param l = b ∧ param r = a ∧ ∀ x y, x ≤ y → param y ≤ param x))
    (onto : ∀ z, ∃ x, param x = z) :
    Strokes (fun t => f (param t)) l r := by
  induction h generalizing l r with
  | @straight a b h =>
    have inRange : ∀ x ∈ Icc l r, param x ∈ Icc a b := by
      intro x hx
      rcases ends with ⟨e,d,m⟩|⟨e,d,m⟩ <;> rw [← e,← d] <;>
        first | exact ⟨m _ _ hx.1,m _ _ hx.2⟩ | exact ⟨m _ _ hx.2,m _ _ hx.1⟩
    apply Strokes.straight
    exact fun x hx y hy => (h _ (inRange x hx) _ (inRange y hy)).trans (iso x y)
  | @join a b c ha hc _ _ ih ih' =>
    obtain ⟨t,ht⟩ := onto b
    have unique : ∀ x y, param x = param y → x = y := by
      intro x y e
      have := iso x y
      rw [e] at this
      nlinarith
    rcases ends with ⟨e,d,m⟩|⟨e,d,m⟩
    · have ord : ∀ x y, param x ≤ param y → x ≤ y := by
        intro x y h
        by_contra! lt
        exact lt.ne (unique _ _ (le_antisymm (m _ _ lt.le) h))
      have h₁ := ord l t (by rw [e,ht]; exact ha)
      have h₂ := ord t r (by rw [ht,d]; exact hc)
      exact .join h₁ h₂ (ih h₁ (.inl ⟨e,ht,m⟩)) (ih' h₂ (.inl ⟨ht,d,m⟩))
    · have ord : ∀ x y, param y ≤ param x → x ≤ y := by
        intro x y h
        by_contra! lt
        exact lt.ne (unique _ _ (le_antisymm h (m _ _ lt.le)))
      have h₁ := ord l t (by rw [e,ht]; exact hc)
      have h₂ := ord t r (by rw [ht,d]; exact ha)
      exact .join h₁ h₂ (ih' h₁ (.inr ⟨e,ht,m⟩)) (ih h₂ (.inr ⟨ht,d,m⟩))

def Sign (s : ℝ) := s = 1 ∨ s = -1

def half (w v : ℝ) := if v = 0 then (1:ℝ)/2 else 1/2+4*w

def bend (w v t : ℝ) : Plane :=
  if v = 0 ∨ t ≤ 3*w then (t,0)
  else if t ≤ 8*w then ((8*w-t)*3/5,(t-3*w)*4/5)
  else (0,t-4*w)

def arm (q : Site) (w σ v t : ℝ) : Plane :=
  ((q.1:ℝ)+σ*(bend w v t).1,(q.2:ℝ)+v*(bend w v t).2)

def Small (w : ℝ) := 0 < w ∧ 8*w < 1/2
def Axis (v : ℝ) := v = 0 ∨ Sign v

theorem half_bounds (hw : Small w) (v : ℝ) : 1/2 ≤ half w v ∧ half w v ≤ 1/2+4*w := by
  unfold half Small at *
  split <;> constructor <;> linarith

theorem core (q : Site) (σ v : ℝ) (ht : u ≤ 3*w) :
    arm q w σ v u = ((q.1:ℝ)+σ*u, (q.2:ℝ)) := by
  simp [arm,bend,ht]

theorem arm_strokes (q : Site) (hw : Small w) (hs : Sign σ) (hv : Axis v) :
    Strokes (arm q w σ v) 0 (half w v) := by
  rcases hv with rfl|hv
  · apply Strokes.straight
    intro x _ y _
    rcases hs with rfl|rfl <;> simp [arm,bend,dist2]
    ring
  have hn : v ≠ 0 := by rcases hv with h|h <;> linarith
  have hb := (half_bounds hw v).1
  obtain ⟨hp,hq⟩ := hw
  refine .join (b := 3*w) (by linarith) (by linarith) (.straight ?_)
    (.join (b := 8*w) (by linarith) (by linarith) (.straight ?_) (.straight ?_))
  · intro x hx y hy
    rw [core q σ v hx.2,core q σ v hy.2]
    rcases hs with rfl|rfl <;> simp [dist2]
    ring
  · have diag : ∀ x ∈ Icc (3*w) (8*w), bend w v x = ((8*w-x)*3/5,(x-3*w)*4/5) := by
      rintro x ⟨l,r⟩
      unfold bend
      simp only [hn,false_or,if_pos r]
      split
      · ext <;> dsimp <;> linarith
      · rfl
    intro x hx y hy
    simp only [dist2,arm,diag x hx,diag y hy]
    rcases hs with rfl|rfl <;> rcases hv with rfl|rfl <;> ring
  · have tail : ∀ x ∈ Icc (8*w) (half w v), bend w v x = (0,x-4*w) := by
      rintro x ⟨l,r⟩
      unfold bend
      simp only [hn,false_or,if_neg (show ¬ x ≤ 3*w by linarith)]
      split
      · ext <;> dsimp <;> linarith
      · rfl
    intro x hx y hy
    simp only [dist2,arm,tail x hx,tail y hy]
    rcases hv with rfl|rfl <;> ring

def Box (q : Site) (p : Plane) :=
  (q.1:ℝ)-1/2 ≤ p.1 ∧ p.1 ≤ (q.1:ℝ)+1/2 ∧ (q.2:ℝ)-1/2 ≤ p.2 ∧ p.2 ≤ (q.2:ℝ)+1/2

def Inside (q : Site) (p : Plane) :=
  (q.1:ℝ)-1/2 < p.1 ∧ p.1 < (q.1:ℝ)+1/2 ∧ (q.2:ℝ)-1/2 < p.2 ∧ p.2 < (q.2:ℝ)+1/2

theorem Inside.closed {q : Site} {p : Plane} (h : Inside q p) : Box q p :=
  ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩

theorem inner (q : Site) (hw : Small w) (hs : Sign σ) (hv : Axis v)
    (hu : 0 ≤ u) (hu' : u < half w v) : Inside q (arm q w σ v u) := by
  obtain ⟨l,r⟩ := hw
  rcases hs with rfl|rfl <;> rcases hv with rfl|(rfl|rfl) <;>
    norm_num [arm,bend,half,Inside] at hu' ⊢ <;> (try split_ifs) <;> (try simp) <;> split_ands <;> linarith

/-- One can recover arclength from the unsigned pair of coordinates.
The two signed halves can touch only at their common centre. -/
private def recover (w : ℝ) (p : Plane) :=
  if p.2 = 0 then p.1 else if p.2 ≤ 4*w then 3*w+5*p.2/4 else p.2+4*w

private theorem shape (hw : Small w) (hu : 0 ≤ u) (v : ℝ) :
    let p := bend w v u
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ recover w p = u ∧
    (p.1 = 0 → u = 0 ∨ (v ≠ 0 ∧ 0 < p.2)) ∧ (v = 0 → p.2 = 0) := by
  have h := hw.1
  dsimp only [bend]
  split
  · simp [recover,hu]
  next hn =>
    obtain ⟨ne,lt⟩ := not_or.mp hn
    split
    · simp only [recover,ne,false_implies,and_true]
      split_ifs <;> split_ands <;> first | linarith | exact fun _ => Or.inr ⟨ne,by linarith⟩
    · simp only [recover,ne,false_implies,and_true]
      split_ifs <;> split_ands <;> first | linarith | exact fun _ => Or.inr ⟨ne,by linarith⟩

theorem unique (q : Site) (hw : Small w) (hs : Sign σ)
    {t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (e : arm q w σ v u = arm q w σ v t) : u = t := by
  obtain ⟨_,_,p,_,a⟩ := shape hw hu v
  obtain ⟨_,_,r,_,b⟩ := shape hw ht v
  have ex : bend w v u = bend w v t := by
    simp only [arm,Prod.mk.injEq,add_right_inj] at e
    apply Prod.ext
    · rcases hs with h|h <;> rw [h] at e <;> linarith [e.1]
    · by_cases hn : v = 0
      · exact (a hn).trans (b hn).symm
      exact mul_left_cancel₀ hn e.2
  rw [← p,← r,ex]

theorem opposite (q : Site) (hw : Small w) (hs : Sign σ) (hv : Axis v)
    {t z : ℝ} (hz : Axis z) (diff : v = z → v = 0)
    (hu : 0 ≤ u) (ht : 0 ≤ t)
    (e : arm q w σ v u = arm q w (-σ) z t) : u = 0 ∧ t = 0 := by
  obtain ⟨l,_,_,p,a⟩ := shape hw hu v
  obtain ⟨r,_,_,d,b⟩ := shape hw ht z
  simp only [arm,Prod.mk.injEq,add_right_inj] at e
  have both : (bend w v u).1 = 0 ∧ (bend w z t).1 = 0 := by
    rcases hs with h|h <;> rw [h] at e <;> constructor <;> linarith [e.1]
  have zero : (bend w v u).2 = 0 ∧ (bend w z t).2 = 0 := by
    have y := e.2
    obtain ⟨_,ly,_⟩ := shape hw hu v
    obtain ⟨_,ry,_⟩ := shape hw ht z
    have lhs : v = 0 → (bend w v u).2 = 0 ∧ (bend w z t).2 = 0 := by
      intro eq
      exact ⟨a eq,by by_cases hn : z = 0; exact b hn; rw [eq,zero_mul] at y; exact (mul_eq_zero.mp y.symm).resolve_left hn⟩
    have rhs : z = 0 → (bend w v u).2 = 0 ∧ (bend w z t).2 = 0 := by
      intro eq
      exact ⟨by by_cases hn : v = 0; exact a hn; rw [eq,zero_mul] at y; exact (mul_eq_zero.mp y).resolve_left hn,b eq⟩
    rcases hv with h|h
    · exact lhs h
    rcases hz with k|k
    · exact rhs k
    by_cases same : v = z
    · exact lhs (diff same)
    rcases h with rfl|rfl <;> rcases k with rfl|rfl <;>
      first | exact (same (by linarith)).elim | (constructor <;> linarith)
  exact ⟨(p both.1).resolve_right (fun h => h.2.ne' zero.1),
    (d both.2).resolve_right (fun h => h.2.ne' zero.2)⟩

end
end Origamizer.Track

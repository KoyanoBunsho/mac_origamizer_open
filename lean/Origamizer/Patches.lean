import Origamizer.Lower

/-! Exact local coordinates. All statements quantify over real points,
including the seams. Branch coordinates are in units of d. -/
namespace Origamizer
noncomputable section

namespace Stage
inductive Piece | I | R | O | J | K
open Piece

def domain (a : ℝ) (p : Piece) (z : Plane) : Prop :=
  -a ≤ z.1 ∧ z.1 ≤ a ∧ match p with
    | I => -4*a ≤ z.2 ∧ z.2 ≤ -2*a
    | R => -2*a ≤ z.2 ∧ z.2 ≤ 0 ∧ z.2 ≤ z.1
    | O => 0 ≤ z.2 ∧ 0 ≤ z.1
    | J => 0 ≤ z.2 ∧ -z.2 ≤ z.1 ∧ z.1 ≤ 0
    | K => z.1 ≤ z.2 ∧ z.1 ≤ -z.2

def act (a : ℝ) (p : Piece) (z : Plane) : Plane :=
  match p with
  | I => (z.1,z.2+4*a)
  | R => (z.1,-z.2)
  | O => z
  | J => (-z.1,z.2)
  | K => (z.2,-z.1)

theorem cover {a x t : ℝ} (hl : -a ≤ x) (hr : x ≤ a) (ht : -4*a ≤ t) :
    ∃ p, domain a p (x,t) := by
  by_cases hi : t ≤ -2*a
  · exact ⟨I,hl,hr,ht,hi⟩
  by_cases h : t ≤ 0
  · by_cases hx : t ≤ x
    · exact ⟨R,hl,hr,by linarith,h,hx⟩
    exact ⟨K,hl,hr,by linarith,by linarith⟩
  by_cases hx : 0 ≤ x
  · exact ⟨O,hl,hr,by linarith,hx⟩
  by_cases hj : -t ≤ x
  · exact ⟨J,hl,hr,by linarith,hj,by linarith⟩
  exact ⟨K,hl,hr,by linarith,by linarith⟩

theorem glue (a : ℝ) (p q : Piece) (z : Plane) (hp : domain a p z) (hq : domain a q z) :
    act a p z = act a q z := by
  cases p <;> cases q <;> simp [domain,act,Prod.ext_iff] at * <;>
    first | constructor <;> linarith | linarith

theorem rigid (a : ℝ) (p : Piece) (z z' : Plane) :
    dist2 (act a p z) (act a p z') = dist2 z z' := by
  cases p <;> simp [act,dist2] <;> ring

/-- The ascending column is seen through I up to b, then O. Here x
is measured from the physical left end, not the reflected xi-axis. -/
theorem column {a x y : ℝ} (hx : 0 ≤ x) (ha : x ≤ a) (hy : 0 ≤ y) :
    (y ≤ 2*a → domain a I (a-x,y-4*a) ∧ act a I (a-x,y-4*a) = (a-x,y)) ∧
    (2*a < y → domain a O (a-x,y) ∧ act a O (a-x,y) = (a-x,y) ∧
      ∀ p z, p = I ∨ p = R → domain a p z → act a p z ≠ (a-x,y)) := by
  constructor
  · intro hl
    simp [domain,act]
    split_ands <;> linarith
  · intro hl
    refine ⟨⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩,rfl,?_⟩
    intro p z h hp he
    rcases h with rfl|rfl <;> simp [domain,act] at * <;> linarith

theorem upper {a : ℝ} (ha : 0 < a) {p : Piece} {z : Plane}
    (hp : domain a p z) (hy : 2*a < (act a p z).2) : p = O ∨ p = J := by
  cases p <;> simp [domain,act] at * <;> linarith
end Stage

namespace Branch
inductive Piece | enter | down | up | exit
open Piece
def domain (r : ℝ) (p : Piece) (z : Plane) : Prop :=
  -8 ≤ z.2 ∧ z.2 ≤ 8 ∧ match p with
    | enter => z.1 ≤ -z.2
    | down => -z.2 ≤ z.1 ∧ z.1 ≤ r
    | up => r ≤ z.1 ∧ z.1 ≤ 2*r-z.2
    | exit => 2*r-z.2 ≤ z.1

def act (r : ℝ) (p : Piece) (z : Plane) : Plane :=
  match p with
  | enter => (8+z.1,8+z.2)
  | down => (8-z.2,8-z.1)
  | up => (8-z.2,8+z.1-2*r)
  | exit => (8+z.1-2*r,8-z.2)

theorem cover (r s a : ℝ) (hl : -8 ≤ a) (hr : a ≤ 8) :
    ∃ p, domain r p (s,a) := by
  by_cases h : s ≤ -a
  · exact ⟨enter,hl,hr,h⟩
  by_cases hd : s ≤ r
  · exact ⟨down,hl,hr,by linarith,hd⟩
  by_cases hu : s ≤ 2*r-a
  · exact ⟨up,hl,hr,by linarith,hu⟩
  exact ⟨exit,hl,hr,by linarith⟩

theorem glue {r : ℝ} (hr : 8 < r) (p q : Piece) (z : Plane)
    (hp : domain r p z) (hq : domain r q z) : act r p z = act r q z := by
  cases p <;> cases q <;> simp [domain,act] at * <;>
    first | constructor <;> linarith | linarith

theorem rigid (r : ℝ) (p : Piece) (z z' : Plane) :
    dist2 (act r p z) (act r p z') = dist2 z z' := by
  cases p <;> simp [act,dist2] <;> ring

theorem handedness (r s a : ℝ) : act r exit (s+2*r,a) = act r enter (s,-a) := by
  simp [act]; constructor <;> ring

def index : Piece → ℕ
  | enter => 0 | down => 1 | up => 2 | exit => 3

/-- Exclusive priority of the declared branch block at a target point. -/
def visible (r : ℝ) (p : Piece) (x y : ℝ) (source : Plane) :=
  domain r p source ∧ act r p source = (x,y) ∧
    ∀ q z, index q < index p → domain r q z → act r q z ≠ (x,y)

theorem incoming {r x y : ℝ} (lo : 0 ≤ y) (hi : y ≤ 16) (h : x+y ≤ 16) :
    visible r enter x y (x-8,y-8) := by
  simp [visible,domain,act,index]
  split_ands <;> linarith

theorem stem {r x y : ℝ} (lo : 7 ≤ x) (hi : x ≤ 9) (bot : 8-r ≤ y) (h : y < 0) :
    visible r down x y (8-y,8-x) := by
  refine ⟨?_,?_,?_⟩
  · simp [domain]; split_ands <;> linarith
  · simp [act]
  · intro q z hq hz he
    cases q <;> simp [index,domain,act] at *
    linarith

theorem trapezoid {r x y : ℝ} (hr : 8 < r) (lo : 3 ≤ y) (hi : y ≤ 5)
    (hx : x ≤ 16) (h : 16 < x+y) : visible r up x y (2*r+y-8,8-x) := by
  refine ⟨?_,?_,?_⟩
  · simp [domain]; split_ands <;> linarith
  · simp [act]
  · intro q z hq hz he
    cases q <;> simp [index,domain,act] at * <;> linarith

theorem outgoing {r x y : ℝ} (lo : 3 ≤ y) (hi : y ≤ 5) (hx : 16 < x) :
    visible r exit x y (2*r+x-8,8-y) := by
  refine ⟨?_,?_,?_⟩
  · simp [domain]; split_ands <;> linarith
  · simp [act]
  · intro q z hq hz he
    cases q <;> simp [index,domain,act] at * <;> linarith
end Branch
end
end Origamizer

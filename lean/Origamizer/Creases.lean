import Origamizer.Patches

/-! A crease must have two distinct common image points. We can test the
unoriented supporting lines without sampling any point of a fold. -/
namespace Origamizer
noncomputable section
namespace Stage
open Piece

def index : Piece → ℕ
  | I => 0 | R => 1 | O => 2 | J => 3 | K => 4

def seam (a : ℝ) (i j : ℕ) (z : Plane) : Prop :=
  (i = 0 ∧ j = 1 ∧ z.2 = 2*a) ∨
  (i = 1 ∧ j = 2 ∧ z.2 = 0 ∧ 0 ≤ z.1) ∨
  (i = 2 ∧ j = 3 ∧ z.1 = 0) ∨
  (i = 3 ∧ j = 4 ∧ z.1 = z.2) ∨
  (i = 1 ∧ j = 4 ∧ z.1 = -z.2 ∧ z.1 < 0)

/-- The apex has several labels, including pairs touching only there. -/
theorem seam_of_domain {a : ℝ} (ha : 0 < a) {p q : Piece} {u : Plane}
    (hp : domain a p u) (hq : domain a q u) (ho : index p < index q)
    (hne : act a p u ≠ (0,0)) :
    seam a (index p) (index q) (act a p u) := by
  cases p <;> cases q <;> norm_num [index,domain,act,Prod.ext_iff,seam] at *
  all_goals split_ands <;> first | linarith | (by_contra! h; apply hne <;> linarith)

theorem unique {a : ℝ} (ha : 0 < a) {i j k l : ℕ} {p q : Plane} (hne : p ≠ q)
    (hp : seam a i j p) (hq : seam a i j q)
    (hp' : seam a k l p) (hq' : seam a k l q) : i = k ∧ j = l := by
  have same : ∀ i j, seam a i j p → seam a i j q →
      (i=0 ∧ j=1 ∧ p.2=2*a ∧ q.2=2*a) ∨ (i=1 ∧ j=2 ∧ p.2=0 ∧ q.2=0) ∨
      (i=2 ∧ j=3 ∧ p.1=0 ∧ q.1=0) ∨ (i=3 ∧ j=4 ∧ p.1=p.2 ∧ q.1=q.2) ∨
      (i=1 ∧ j=4 ∧ p.1= -p.2 ∧ q.1= -q.2) := by
    intro i j h h'
    rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h,_⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h,_⟩ <;>
      norm_num [seam,h] at h' ⊢ <;> tauto
  rcases same _ _ hp hq with h|h|h|h|h <;> rcases same _ _ hp' hq' with e|e|e|e|e <;>
    first | (constructor <;> omega) | (exfalso; apply hne; ext <;> linarith)

/-- The long chord R--K skips O and J. Both have nonnegative image x. -/
theorem gap {a : ℝ} {i j : ℕ} {z : Plane} (h : seam a i j z) {p : Piece} {u : Plane}
    (hp : domain a p u) (he : act a p u = z) : index p ≤ i ∨ j ≤ index p := by
  rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_,hz⟩
  all_goals try omega
  subst z
  cases p <;> norm_num [index,domain,act] at * <;> linarith

theorem opposite {a : ℝ} {i j : ℕ} {z : Plane} (h : seam a i j z) :
    i < j ∧ j < 5 ∧ i % 2 ≠ j % 2 := by
  unfold seam at h; omega

/-- A new crease cannot coincide with an old width end in the input.
At an end, at most one point can belong to the same two pieces. -/
theorem end_singleton {a : ℝ} (ha : 0 < a) {p q : Piece} {x t s : ℝ}
    (edge : x = -a ∨ x = a) (ho : index p < index q)
    (h₁ : domain a p (x,t)) (h₂ : domain a q (x,t))
    (h₃ : domain a p (x,s)) (h₄ : domain a q (x,s)) : t = s := by
  cases p <;> cases q <;> norm_num [index,domain] at * <;>
    rcases edge with h|h <;> linarith
end Stage
namespace Branch
open Piece

def seam (r : ℝ) (i j : ℕ) (z : Plane) : Prop :=
  (i=0 ∧ j=1 ∧ z.1+z.2=16) ∨ (i=1 ∧ j=2 ∧ z.2=8-r) ∨ (i=2 ∧ j=3 ∧ z.1=z.2)

theorem seam_of_domain {r : ℝ} (hr : 8 < r) {p q : Piece} {u : Plane}
    (hp : domain r p u) (hq : domain r q u) (ho : index p < index q) :
    seam r (index p) (index q) (act r p u) := by
  cases p <;> cases q <;> norm_num [index,domain,act,seam] at * <;> linarith

theorem unique {r : ℝ} {i j k l : ℕ} {p q : Plane} (hne : p ≠ q)
    (hp : seam r i j p) (hq : seam r i j q)
    (hp' : seam r k l p) (hq' : seam r k l q) : i = k ∧ j = l := by
  rcases hp with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩ <;>
    rcases hp' with ⟨rfl,rfl,e⟩|⟨rfl,rfl,e⟩|⟨rfl,rfl,e⟩ <;>
    norm_num [seam] at hq hq' ⊢ <;> exfalso <;> apply hne <;> ext <;> linarith

theorem adjacent {r : ℝ} {i j : ℕ} {z : Plane} (h : seam r i j z) :
    j = i+1 ∧ j < 4 ∧ i % 2 ≠ j % 2 := by
  unfold seam at h; omega
theorem end_singleton {r : ℝ} (hr : 8 < r) {p q : Piece} {x t s : ℝ}
    (ho : index p < index q)
    (h₁ : domain r p (t,x)) (h₂ : domain r q (t,x))
    (h₃ : domain r p (s,x)) (h₄ : domain r q (s,x)) : t = s := by
  cases p <;> cases q <;> norm_num [index,domain] at * <;> linarith
end Branch

namespace Elbow

/-- Final diagonal from a straight ascending packet to the first row. -/
def turn (p : Plane) := if p.2 ≤ p.1 then p else p.swap

theorem rigid {p q : Plane} (h : (p.2 ≤ p.1 ∧ q.2 ≤ q.1) ∨ (p.1 ≤ p.2 ∧ q.1 ≤ q.2)) :
    dist2 (turn p) (turn q) = dist2 p q := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · simp [turn,a,b]
  · have aux : ∀ x : Plane, x.1 ≤ x.2 → turn x = x.swap := by
      intro x hx
      unfold turn; split
      · rename_i he; ext <;> simp <;> linarith
      · rfl
    rw [aux p a,aux q b]
    simp [dist2,add_comm]

theorem covers {x y : ℝ} (hy : y ≤ x) :
    turn (x,y) = (x,y) ∧ turn (y,x) = (x,y) := by
  simp only [turn,Prod.swap_prod_mk,if_pos hy,true_and]
  split
  · ext <;> dsimp <;> linarith
  · rfl

end Elbow
end
end Origamizer

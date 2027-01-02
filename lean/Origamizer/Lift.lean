import Origamizer.Creases
import Origamizer.Fiber
import Origamizer.Comb
import Origamizer.Spatial

/-! Exact fiber of the ascending packet above the halving stages. -/
open Set
namespace Origamizer
noncomputable section
namespace Stage
open Piece

/-- A ray already above the current stage has an unchanged residual
longitudinal parameter and folds its transverse coordinate exactly once. -/
theorem far {w X t x s : ℝ} (hw : 0 < w) (ht : 2*w < t)
    (hl : 0 ≤ X) (hr : X ≤ 2*w) :
    (∃ p, domain w p (w-X,t) ∧ act w p (w-X,t) = (w-x,s)) ↔
    x = w-|w-X| ∧ s=t := by
  constructor
  · rintro ⟨p,h,e⟩
    cases p <;> simp [domain,act] at h e <;>
      first | linarith | (rw [abs_of_nonneg (by linarith : 0 ≤ w-X)]; constructor <;> linarith) |
        (rw [abs_of_nonpos (by linarith : w-X ≤ 0)]; constructor <;> linarith)
  · rintro ⟨rfl,rfl⟩
    rcases le_total X w with h|h
    · refine ⟨O,?_⟩
      simp [domain,act,abs_of_nonneg (sub_nonneg.mpr h)]; split_ands <;> linarith
    · refine ⟨J,?_⟩
      simp [domain,act,abs_of_nonpos (sub_nonpos.mpr h)]; split_ands <;> linarith

/-- actual t for each stage, indexed from zero -/
def trace (times : ℕ → ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | 0, w, u, x => 0 ≤ u ∧ u ≤ w ∧ u=x
  | k+1, w, u, x => ∃ y, trace times k (2*w) u y ∧ 2*w < times k ∧
      ∃ p, domain w p (w-y,times k) ∧ act w p (w-y,times k) = (w-x,times k)

def high (times : ℕ → ℝ) : ℕ → ℝ → Prop
  | 0, _ => True
  | k+1, w => high times k (2*w) ∧ 2*w < times k

theorem trace_iff {times : ℕ → ℝ} (k : ℕ) {w u x : ℝ} (hw : 0 < w) (ht : high times k w) :
    trace times k w u x ↔ 0 ≤ u ∧ u ≤ (2:ℝ)^k*w ∧ x = Layers.pack k w u := by
  induction k generalizing w x with
  | zero => simp [trace,Layers.pack,eq_comm]
  | succ k ih =>
    rw [high] at ht
    have hw' : 0 < 2*w := by linarith
    have valid : ∀ y, trace times k (2*w) u y → 0 ≤ y ∧ y ≤ 2*w := by
      intro y hy
      cases k with
      | zero => simp only [trace] at hy; obtain ⟨a,b,rfl⟩ := hy; exact ⟨a,b⟩
      | succ k =>
        obtain ⟨v,_,h,p,hp,e⟩ := hy
        cases p <;> simp [domain,act] at hp e <;> constructor <;> linarith
    rw [trace,Layers.pack,pow_succ,mul_assoc]
    constructor
    · rintro ⟨y,hy,ht',hp⟩
      obtain ⟨lo,hi⟩ := valid y hy
      have eq := ((far hw ht' lo hi).mp hp).1
      obtain ⟨a,b,rfl⟩ := (ih hw' ht.1).mp hy
      exact ⟨a,b,eq⟩
    · rintro ⟨lo,hi,rfl⟩
      have hy := (ih hw' ht.1).mpr ⟨lo,hi,rfl⟩
      obtain ⟨h1,h2⟩ := valid _ hy
      exact ⟨_,hy,ht.2,(far hw ht.2 h1 h2).mpr ⟨rfl,rfl⟩⟩

theorem fiber {times : ℕ → ℝ} (k : ℕ) {w u x : ℝ} (hw : 0 < w) (ht : high times k w)
    (hx : 0 ≤ x) (hx' : x ≤ w) :
    trace times k w u x ↔ u ∈ Layers.layers k w x := by
  rw [trace_iff k hw ht,Layers.full_fiber k hx hx',eq_comm (a := x)]

end Stage

/-- Even at x=0 the opposite extreme supplies an interior point.
This applies at width creases and at branch intersections as well. -/
theorem Scale.back_lift (c : Scale) {k : ℕ} {times : ℕ → ℝ} {x v m : ℝ}
    (ht : Stage.high times (k+1) c.w) (hx : 0 ≤ x) (hx' : x ≤ c.w)
    (hv : c.H < v) (hv' : v < c.H+m) (hm : m ≤ c.M) :
    Stage.trace times (k+1) c.w (2*c.w-x) x ∧ (2*c.w-x,v) ∈ c.retained m := by
  have hw := c.pitch.1
  have H := c.positive.2.2.2
  have W := c.positive.2.1
  obtain ⟨hM,h2⟩ := c.headroom
  have U : 0 < c.U := by have := c.positive.1; unfold Scale.U; positivity
  constructor
  · rw [Stage.fiber _ hw ht hx hx']
    obtain ⟨l,he⟩ := Layers.outside k c.w x
    simp [he]
  · refine ⟨by dsimp; linarith,by dsimp; linarith [c.boundsD.1],by dsimp; linarith,
      hv',?_,Or.inl hv⟩
    change v < c.H+c.U+c.W*(c.W-(2*c.w-x))
    nlinarith

end
end Origamizer

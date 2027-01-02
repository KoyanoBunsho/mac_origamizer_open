import Origamizer.Widen

/-! A stack of actual piecewise isometries. Its exit coordinates
agree with the packet model and its lead has explicit right inverses. -/
namespace Origamizer.Stage
open Set Piece
noncomputable section

def width (k : ℕ) (w : ℝ) := (2:ℝ)^k*w

theorem width_succ (k : ℕ) (w : ℝ) : width (k+1) w = 2 * width k w := by
  unfold width; rw [pow_succ']; ring

theorem width_pos (k : ℕ) {w : ℝ} (hw : 0 < w) : w ≤ width k w :=
  le_mul_of_one_le_left hw.le (one_le_pow₀ (by norm_num))

def stack : ℕ → ℝ → ℝ → (Plane → Space) → Plane → Space
  | 0, _, _, F => F
  | k+1, w, h, F => stack k w (h+3*width k w) F ∘ step (width k w) h

variable {c : Scale} {w h t a x y : ℝ} {F : Plane → Space}

/-- Each fold consumes 4a of paper and reserves 3a of height. -/
theorem assemble (k : ℕ) (hw : 0 < w) (bound : width k w ≤ c.W)
    (floor : c.H ≤ h) (ceiling : h+3*(width k w-w) ≤ c.H+c.cap)
    (tip : Strip c w (h+3*(width k w-w)) t F) :
    Strip c (width k w) h (t+4*(width k w-w)) (stack k w h F) := by
  induction k generalizing h with
  | zero => simpa [width,stack] using tip
  | succ k ih =>
    rw [width_succ] at bound ceiling tip ⊢
    have ha := hw.trans_le (width_pos k hw)
    have he : h+3*(2*width k w-w) = h+3*width k w+3*(width k w-w) := by ring
    rw [he] at ceiling tip
    have inner := ih (h := h+3*width k w) (by linarith) (by linarith) ceiling tip
    rw [stack,show t+4*(2*width k w-w) = t+4*(width k w-w)+4*width k w by ring]
    exact widen inner ha bound floor (by linarith [width_pos k hw])

theorem high_step (ha : 0 < a) (xl : 0 ≤ x) (xr : x ≤ 2*a) (yhigh : h+2*a < y) :
    step a h (x,y+4*a) = (a-|a-x|,y) := by
  have hi : 2*a < y+4*a-h-4*a := by linarith
  obtain ⟨p,hp,he⟩ := (far (X := x) (x := a-|a-x|) ha hi xl xr).mpr ⟨rfl,rfl⟩
  have hd : domain a p (localAt a h (x,y+4*a)) := hp
  rw [step_eq hd]
  simp only [push,localAt,he,Prod.mk.injEq]
  constructor <;> ring

/-- The rank model recurses from the exit, the geometry from the entrance. -/
theorem pack_first (k : ℕ) (w x : ℝ) :
    Layers.pack k w (width k w-|width k w-x|) = Layers.pack (k+1) w x := by
  induction k generalizing w with
  | zero => simp [Layers.pack,width]
  | succ k ih =>
    have e : width (k+1) w = width k (2*w) := by unfold width; rw [pow_succ]; ring
    change w-|w-Layers.pack k (2*w) (width (k+1) w-|width (k+1) w-x|)| =
      w-|w-Layers.pack (k+1) (2*w) x|
    rw [e,ih (2*w)]

theorem forward (k : ℕ) (F : Plane → Space) (hw : 0 < w)
    (xl : 0 ≤ x) (xr : x ≤ width k w) (rise : h+3*(width k w-w) ≤ y) :
    stack k w h F (x,y+4*(width k w-w)) = F (Layers.pack k w x,y) := by
  induction k generalizing h x with
  | zero => simp [stack,width,Layers.pack]
  | succ k ih =>
    have ha := hw.trans_le (width_pos k hw)
    rw [width_succ] at xr rise ⊢
    have old : h+2*width k w < y+4*(width k w-w) := by linarith [width_pos k hw]
    rw [stack,Function.comp_apply,show y+4*(2*width k w-w) =
      y+4*(width k w-w)+4*width k w by ring,high_step ha xl xr old]
    have lo : 0 ≤ width k w-|width k w-x| := by
      rw [sub_nonneg,abs_le]; constructor <;> linarith
    have hi : width k w-|width k w-x| ≤ width k w := sub_le_self _ (abs_nonneg _)
    rw [ih lo hi (by linarith)]
    rw [pack_first]

/-- One affine piece per interval between successive visible switches.
The extra longitudinal coordinate is independent of x. -/
def feed : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, y => y
  | k+1, w, h, y =>
    if y ≤ h+2*width k w then y else feed k w (h+3*width k w) y + 4*width k w

theorem feed_bounds (k : ℕ) (hw : 0 < w) (h y : ℝ) :
    y ≤ feed k w h y ∧ feed k w h y ≤ y+4*(width k w-w) := by
  induction k generalizing h with
  | zero => simp [width,feed]
  | succ k ih =>
    have p := ih (h+3*width k w)
    rw [feed,width_succ]
    split <;> constructor <;> linarith [width_pos k hw]

theorem lead (k : ℕ) (hw : 0 < w) (xl : 0 ≤ x) (xr : x ≤ w)
    (fixed : ∀ p : Plane, p.2 ≤ h+3*(width k w-w) → F p = place c p)
    (hz : y ≤ h+3*(width k w-w)) :
    stack k w h F (x,feed k w h y) = place c (x,y) := by
  induction k generalizing h with
  | zero => exact fixed (x,y) hz
  | succ k ih =>
    rw [width_succ] at fixed hz
    have hw' := width_pos k hw
    have ha := hw.trans_le hw'
    have fixed' : ∀ p : Plane, p.2 ≤ h+3*width k w+3*(width k w-w) → F p = place c p :=
      fun p hp => fixed p (by linarith)
    rw [stack,Function.comp_apply,feed]
    split
    next lo =>
      have e : step (width k w) h (x,y) = (x,y) := by
        rcases le_total y h with a|a
        · exact start ha a
        have hit : domain (width k w) I (localAt (width k w) h (x,y)) :=
          ⟨by dsimp [localAt]; linarith,by dsimp [localAt]; linarith,
            by dsimp [localAt]; linarith,by dsimp [localAt]; linarith⟩
        rw [step_eq hit]; simp [push,localAt,act]
      have same : feed k w (h+3*width k w) y = y := by
        cases k with
        | zero => rfl
        | succ k =>
          rw [feed,if_pos (by linarith [width_pos k hw])]
      rw [e]
      simpa only [same] using ih fixed' (by linarith)
    next hi =>
      have u := (feed_bounds k hw (h+3*width k w) y).1
      rw [high_step ha xl (by linarith) (by linarith),abs_of_nonneg (by linarith : 0 ≤ width k w-x),
        sub_sub_cancel]
      exact ih fixed' (by linarith)

end
end Origamizer.Stage

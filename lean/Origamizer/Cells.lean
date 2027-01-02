import Origamizer.Arms

/-! Geometry of a unit grid cell. Distinct visits may share only a
port, and the port identifies a unique unordered pair of grid sites. -/
namespace Origamizer.Track
open Set
noncomputable section

variable {p q r : Site} {w σ v : ℝ}

def mid (p q : Site) : Plane :=
  (((p.1:ℝ)+q.1)/2,((p.2:ℝ)+q.2)/2)

theorem mid_symm (p q : Site) : mid p q = mid q p := by simp [mid,add_comm]

theorem Sign.neg (h : Sign σ) : Sign (-σ) := by
  rcases h with rfl|rfl <;> norm_num [Sign]

theorem unit_axis (h : adj q p) :
    ((p.1 = q.1+1 ∨ p.1 = q.1-1) ∧ p.2 = q.2) ∨
    (p.1 = q.1 ∧ (p.2 = q.2+1 ∨ p.2 = q.2-1)) := by
  unfold adj sq at h
  have x : -1 ≤ q.1-p.1 ∧ q.1-p.1 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (q.2-p.2)]
  have y : -1 ≤ q.2-p.2 ∧ q.2-p.2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (q.1-p.1)]
  by_cases h₁ : q.1=p.1
  · have : q.2 ≠ p.2 := by intro e; rw [h₁,e] at h; norm_num at h
    omega
  · have : 1 ≤ (q.1-p.1)^2 := by
      have : q.1-p.1 ≤ -1 ∨ 1 ≤ q.1-p.1 := by omega
      rcases this with a|a <;> nlinarith
    have : q.2=p.2 := by nlinarith
    omega

theorem mid_box (h : adj q p) : Box q (mid p q) := by
  unfold Box mid
  dsimp
  rcases unit_axis h with ⟨a|a,b⟩|⟨b,a|a⟩ <;> rw [a,b] <;> push_cast <;> constructor <;>
    first | linarith | (split_ands <;> linarith)

theorem mid_only (h : adj q p) (hr : Box r (mid p q)) : r = p ∨ r = q := by
  obtain ⟨a,b,c,d⟩ := hr
  simp only [mid] at a b c d
  have x : (r.1:ℝ)*2-1 ≤ (p.1:ℝ)+q.1 ∧ (p.1:ℝ)+q.1 ≤ (r.1:ℝ)*2+1 := by
    constructor <;> linarith
  have y : (r.2:ℝ)*2-1 ≤ (p.2:ℝ)+q.2 ∧ (p.2:ℝ)+q.2 ≤ (r.2:ℝ)*2+1 := by
    constructor <;> linarith
  have xi : r.1*2-1 ≤ p.1+q.1 ∧ p.1+q.1 ≤ r.1*2+1 := by exact_mod_cast x
  have yi : r.2*2-1 ≤ p.2+q.2 ∧ p.2+q.2 ≤ r.2*2+1 := by exact_mod_cast y
  have step := unit_axis h
  simp only [Prod.ext_iff]
  omega

theorem Inside.only {z : Plane} (hq : Inside q z) (hr : Box r z) : r = q := by
  have close : ∀ a b : ℤ, ∀ t : ℝ, (a:ℝ)-1/2 < t → t < (a:ℝ)+1/2 →
      (b:ℝ)-1/2 ≤ t → t ≤ (b:ℝ)+1/2 → b=a := by
    intro a b t l r x y
    have h₁ : a < b+1 := by exact_mod_cast (show (a:ℝ) < b+1 by linarith)
    have h₂ : b < a+1 := by exact_mod_cast (show (b:ℝ) < a+1 by linarith)
    omega
  exact Prod.ext (close _ _ _ hq.1 hq.2.1 hr.1 hr.2.1)
    (close _ _ _ hq.2.2.1 hq.2.2.2 hr.2.2.1 hr.2.2.2)

def rise (q p : Site) : ℝ := (p.2:ℝ)-q.2
def fits (q p : Site) (σ : ℝ) := p.1 = q.1 ∨ (p.1:ℝ)-q.1 = σ

theorem axis (h : adj q p) : Axis (rise q p) := by
  rcases unit_axis h with ⟨_,b⟩|⟨_,b|b⟩
  · left; simp [rise,b]
  · right; left; unfold rise; rw [b]; push_cast; ring
  · right; right; unfold rise; rw [b]; push_cast; ring

theorem choose_sides (h : adj q p) (h' : adj q r) (d : p ≠ r) :
    ∃ σ, Sign σ ∧ fits q p σ ∧ fits q r (-σ) := by
  have x := unit_axis h
  have y := unit_axis h'
  have options : (p.1 = q.1 ∨ p.1 = q.1+1) ∧ (r.1=q.1 ∨ r.1=q.1-1) ∨
      (p.1 = q.1 ∨ p.1 = q.1-1) ∧ (r.1=q.1 ∨ r.1=q.1+1) := by
    have sep : p.1 ≠ r.1 ∨ p.2 ≠ r.2 := by by_contra! he; exact d (Prod.ext he.1 he.2)
    omega
  rcases options with ⟨a,b⟩|⟨a,b⟩
  · refine ⟨1,.inl rfl,?_,?_⟩
    · rcases a with e|e
      · exact Or.inl e
      · right; rw [e]; push_cast; ring
    · rcases b with e|e
      · exact Or.inl e
      · right; rw [e]; push_cast; ring
  · refine ⟨-1,.inr rfl,?_,?_⟩
    · rcases a with e|e
      · exact Or.inl e
      · right; rw [e]; push_cast; ring
    · rcases b with e|e
      · exact Or.inl e
      · right; rw [e]; push_cast; ring

theorem different (h : adj q p) (h' : adj q r) (d : p ≠ r) :
    rise q p = rise q r → rise q p = 0 := by
  intro e
  unfold rise at *
  have y : p.2 = r.2 := by exact_mod_cast (sub_left_inj.mp e : (p.2:ℝ) = r.2)
  have sep : p.1 ≠ r.1 ∨ p.2 ≠ r.2 := by by_contra! he; exact d (Prod.ext he.1 he.2)
  have h₁ := unit_axis h
  have h₂ := unit_axis h'
  rw [show p.2=q.2 by omega, sub_self]

theorem port (hw : Small w) (h : adj q p) (hs : fits q p σ) :
    arm q w σ (rise q p) (half w (rise q p)) = mid p q := by
  have ⟨l,r⟩ := hw
  rcases unit_axis h with ⟨x,y⟩|⟨x,y⟩
  · have e := hs.resolve_left (by omega)
    simp [arm,bend,mid,half,rise,y,← e]
    ring
  · have ne : rise q p ≠ 0 := by
      unfold rise
      apply sub_ne_zero.mpr
      exact_mod_cast (show p.2 ≠ q.2 by omega)
    have b : 8*w < half w (rise q p) := by linarith [(half_bounds hw (rise q p)).1]
    unfold arm bend
    rw [if_neg (not_or.mpr ⟨ne,by linarith⟩),if_neg (not_le.mpr b)]
    rw [show half w (rise q p) = 1/2+4*w by unfold half; exact if_neg ne]
    simp only [rise,mid,x,Prod.mk.injEq]
    constructor <;> ring

end
end Origamizer.Track

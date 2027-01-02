import Origamizer.Scale
import Mathlib.Data.Nat.Log

/-! The actual rounding rule, number of halving stages, and bounds on the
scaled parameters. These are numerical bounds, not a running-time model. -/
namespace Origamizer
noncomputable section

def exponent (g : Grid) := Nat.clog 2 g.sites.length

def standard (g : Grid) : Scale where
  g := g
  J := 1
  stretch := le_rfl
  N := (2:ℝ)^exponent g
  lo := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) g.sites.length
  hi := by
    have hn : 1 < g.sites.length := by have := g.n_ge; omega
    have he : 0 < exponent g := Nat.clog_pos (by decide) hn
    have h : 2^(exponent g).pred < g.sites.length :=
      Nat.pow_pred_clog_lt_self (by decide) hn
    have heq : 2^exponent g = 2 * (2:ℕ)^(exponent g).pred := by
      rw [← pow_succ', show (exponent g).pred + 1 = exponent g from Nat.succ_pred_eq_of_pos he]
    have hw : 2^exponent g ≤ 2 * g.sites.length := by omega
    exact_mod_cast hw

def stretched (g : Grid) (J : ℕ) (h : 1 ≤ J) : Scale :=
  {standard g with J := J, stretch := h}

def stages (g : Grid) := 26 + exponent g * 3

theorem stage_count (g : Grid) :
    stages g ≤ 26+3*g.sites.length ∧
      (standard g).W = 2^stages g * (standard g).w := by
  have he : exponent g ≤ g.sites.length :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  constructor
  · unfold stages; omega
  · change 16384*((2:ℝ)^exponent g)^2 =
      2^(26+exponent g*3)*(1/(4096*2^exponent g))
    rw [pow_add,pow_mul]
    field_simp
    ring

namespace Scale
variable (c : Scale)

/-- Multiplier 10/d. -/
def factor := 655360*c.N

theorem growth :
    c.H ≤ 10^19*c.n^6*c.J ∧
    c.factor*(10*c.H) ≤ 10^27*c.n^7*c.J ∧
    c.factor^2*c.budget ≤ 10^38*c.n^10*c.J := by
  obtain ⟨hn,hw,hm,hh⟩ := c.positive
  have h5 := c.n5
  have hw' := c.sizeW.2.2
  have hN : 0 < c.N := hn.trans_le c.lo
  have hN' : c.N ≤ 2*c.n := c.hi
  have hF : 0 < c.factor := by unfold factor; positivity
  have hf : c.factor ≤ 1310720*c.n := by unfold factor; linarith
  have hu : c.U+20*c.W ≤ 8*65536*c.n^3 := by
    unfold U
    have hw1 : c.W*(4*c.n+20) ≤ 65536*c.n^2*(8*c.n) := by
      gcongr; linarith
    linarith
  have hM : c.M ≤ 10^8*c.n^4 := by
    have ht : 100*(c.n+1)*(c.U+20*c.W) ≤ 100*(6/5*c.n)*(8*65536*c.n^3) := by
      have hU : 0 < c.U := by unfold U; positivity
      gcongr; linarith
    unfold M
    linarith [show 0 < c.n^4 by positivity]
  have hj : (0:ℝ) < c.J := zero_lt_one.trans_le c.j1
  have hH : c.H ≤ 10^19*c.n^6*c.J := by
    unfold H
    apply mul_le_mul_of_nonneg_right _ hj.le
    calc
      _ ≤ 4096*(65536*c.n^2)*(10^8*c.n^4) := by gcongr
      _ ≤ _ := by linarith [show 0 < c.n^6 by positivity]
  refine ⟨hH,?_,?_⟩
  · calc
      _ ≤ 1310720*c.n*(10*(10^19*c.n^6*c.J)) := by gcongr
      _ ≤ _ := by linarith [show 0 < c.n^7*c.J by positivity]
  · have hq : 0 < c.W+c.n-3/10 := by linarith
    have hb : c.W+c.n-3/10 ≤ 65537*c.n^2 := by nlinarith
    unfold budget
    calc
      _ ≤ (1310720*c.n)^2*(10^19*c.n^6*c.J*(65537*c.n^2)) := by gcongr
      _ ≤ _ := by linarith [show 0 < c.n^10*c.J by positivity]

theorem scaled_budget : c.factor^2*c.budget =
    100*(65536*c.N*c.H)*(65536*c.N*(c.W+c.n-1/2))+
    20*(65536*c.N*c.H)*(65536*c.N) := by unfold factor budget; ring

theorem overhead {T sum : ℝ} (ht : 0 ≤ T) (ht' : T < 3*c.W)
    (hs : 0 ≤ sum) (hs' : sum ≤ c.W) :
    let z := c.U+10*c.W+c.w/2
    let m := z + 4*sum + T + 2*c.n*(z-1)
    c.U < m ∧ m < c.M := by
  have hn := c.n5
  have hw := c.sizeW.2.1
  have hN := c.positive.1.trans_le c.lo
  have hw' : c.w < 1 := by unfold w; field_simp; linarith [show c.n ≤ c.N from c.lo]
  have h₀ : 0 < c.w := by unfold w; positivity
  have hU : 0 < c.U := by unfold U; have := c.positive; obtain ⟨a,b,_⟩ := this; positivity
  dsimp only
  unfold M
  constructor <;> nlinarith

end Scale
end
end Origamizer

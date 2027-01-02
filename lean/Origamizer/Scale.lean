import Origamizer.Grid

/-! Unscaled lengths. N can be any real in [n, 2n]; dyadic structure is
required only by the fold construction. -/
namespace Origamizer
noncomputable section

structure Scale where
  g : Grid
  N : ℝ
  J : ℕ
  stretch : 1 ≤ J
  lo : g.sites.length ≤ N
  hi : N ≤ 2 * g.sites.length

namespace Scale
variable (c : Scale)
def n := (c.g.sites.length : ℝ)
def W := 16384*c.N^2
def w := 1/(4096*c.N)
def U := 4*c.W*c.n
def M := 100*(c.n+1)*(c.U+20*c.W)
def H := 4096*c.W*c.M*c.J
def eps := c.U+20*c.W
def delta := c.H/(100*c.n)
def D := c.n-1/2+16*c.n*c.w
def yes := c.H * (c.W+c.n-2/5)
def budget := c.H * (c.W+c.n-3/10)
def no := c.H * (c.W+c.n-1/5)
def rho := 1/(100*(c.W+c.n))

theorem n5 : 5 ≤ c.n := by unfold n; exact_mod_cast c.g.n_ge

theorem j1 : (1:ℝ) ≤ c.J := by exact_mod_cast c.stretch

theorem positive : 0 < c.n ∧ 0 < c.W ∧ 0 < c.M ∧ 0 < c.H := by
  have hn : 0 < c.n := by linarith [c.n5]
  have hN : 0 < c.N := lt_of_lt_of_le hn c.lo
  have hw : 0 < c.W := by unfold W; positivity
  have hm : 0 < c.M := by unfold M U; positivity
  have hj : (0:ℝ) < c.J := zero_lt_one.trans_le c.j1
  exact ⟨hn,hw,hm,by unfold H; positivity⟩

theorem height_min : 4096*c.W*c.M ≤ c.H := by
  obtain ⟨_,hw,hm,_⟩ := c.positive
  exact le_mul_of_one_le_right (by positivity) c.j1

theorem sizeW : 800*c.n^2 < c.W ∧ 8*c.n < c.W ∧ c.W ≤ 65536*c.n^2 := by
  have hl : c.n ≤ c.N := c.lo
  have hu : c.N ≤ 2*c.n := c.hi
  have hn := c.n5
  unfold W
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem margins :
    0 < c.delta ∧ 2*c.delta < c.H ∧ c.n*c.delta = c.H/100 ∧
    8*c.n*c.H < c.W*c.delta ∧ 2*(c.W+8*c.n) < c.delta := by
  obtain ⟨hn,hw,hm,hh⟩ := c.positive
  obtain ⟨hw',hw'',_⟩ := c.sizeW
  have hn' := c.n5
  have hd : 0 < c.delta := by unfold delta; positivity
  have hid : c.n*c.delta = c.H/100 := by unfold delta; field_simp
  have hm' : c.n < c.M := by
    unfold M U
    have hu : 0 < 4*c.W*c.n := by positivity
    nlinarith
  refine ⟨hd,by nlinarith,hid,?_,?_⟩
  · have := mul_lt_mul_of_pos_right hw' hd
    rw [show c.H = 100*c.n*c.delta by linarith]
    linarith
  · have ht := mul_lt_mul_of_pos_right hm' hw
    have hd' : 4096*c.W*c.M ≤ 100*c.n*c.delta := by linarith [c.height_min]
    apply lt_of_mul_lt_mul_left _ hn.le
    nlinarith

theorem paper_cap : (c.W+c.D)*(c.H+c.M) < c.yes := by
  obtain ⟨hn,hw,hm,hh⟩ := c.positive
  have hl : c.n ≤ c.N := c.lo
  have hN := hn.trans_le hl
  have he : c.D ≤ c.n-1/2+1/256 := by
    unfold D w
    field_simp
    linarith
  have h1 : (c.W+c.D)*c.M < 2*c.W*c.M := by
    apply mul_lt_mul_of_pos_right _ hm
    linarith [c.sizeW.2.1]
  have h2 := mul_le_mul_of_nonneg_right he hh.le
  have hH := c.height_min
  unfold yes
  linarith

theorem gap : c.yes < c.budget ∧ c.budget < c.no := by
  have hh := c.positive.2.2.2
  unfold yes budget no
  constructor <;> linarith

theorem approximation :
    0 < c.rho ∧ 1/c.rho ≤ 6553700*c.n^2 ∧
    (1+c.rho)*c.yes < c.budget ∧ (1+c.rho)*c.budget < c.no := by
  obtain ⟨hn,hw,_,hh⟩ := c.positive
  have hr : 0 < c.rho := by unfold rho; positivity
  have h : c.rho * (c.W+c.n) = 1/100 := by unfold rho; field_simp
  refine ⟨hr, ?_, ?_, ?_⟩
  · unfold rho
    rw [one_div_one_div]
    nlinarith [c.sizeW.2.2, c.n5]
  · unfold yes budget
    rw [← mul_assoc, mul_comm (1+c.rho), mul_assoc]
    apply mul_lt_mul_of_pos_left _ hh
    linarith
  · unfold budget no
    rw [← mul_assoc, mul_comm (1+c.rho), mul_assoc]
    apply mul_lt_mul_of_pos_left _ hh
    linarith

end Scale
end
end Origamizer

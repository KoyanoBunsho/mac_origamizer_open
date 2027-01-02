import Origamizer.Offset
import Origamizer.Encoding

/-! Uniform error estimates. None of the horizontal bounds depend on J. -/
open Set
namespace Origamizer
noncomputable section
namespace Scale
variable (c : Scale)

def x0 := -c.W-1/2
def cap := c.U+10*c.W+c.w
def envelope (p : Space) : Prop :=
  c.x0 ≤ p.1.1 ∧ p.1.1 ≤ 2*c.n ∧ -2*c.n ≤ p.1.2 ∧ p.1.2 ≤ 2*c.n ∧
  0 ≤ p.2 ∧ p.2 ≤ c.H+c.cap

theorem tolerance : 0 < c.eps ∧ 0 < c.eps-c.W ∧ 2*c.W+c.cap < c.eps-c.W := by
  obtain ⟨hn,hw,_,_⟩ := c.positive
  have hN := hn.trans_le c.lo
  have hw' : c.w < 1 := by unfold w; field_simp; linarith [show c.n ≤ c.N from c.lo,c.n5]
  have hu : 0 < c.U := by unfold U; positivity
  unfold eps cap
  refine ⟨by positivity,by linarith,by linarith [c.sizeW.2.1,c.n5]⟩

theorem eps_growth : c.factor*c.eps ≤ 10^12*c.n^4 := by
  have hl : c.N ≤ 2*c.n := c.hi
  have hn := c.n5
  have hw := c.positive.2.1
  have hf : c.factor ≤ 1310720*c.n := by unfold factor; linarith
  have hu : c.eps ≤ 8*65536*c.n^3 := by
    unfold eps U
    have h : c.W*(4*c.n+20) ≤ 65536*c.n^2*(8*c.n) :=
      mul_le_mul c.sizeW.2.2 (by linarith) (by linarith) (by positivity)
    linarith
  have h := mul_le_mul hf hu c.tolerance.1.le (by linarith)
  linarith [show 0 ≤ c.n^4 by positivity]

theorem ratio_eq : c.eps/c.H = 1/(409600*(c.n+1)*c.W*c.J) := by
  obtain ⟨hn,hw,_,_⟩ := c.positive
  have hj : (0:ℝ) < c.J := zero_lt_one.trans_le c.j1
  have he := c.tolerance.1
  change c.eps / (4096*c.W*(100*(c.n+1)*c.eps)*c.J) = _
  field_simp
  ring

theorem relative {diam : ℝ} (lower : c.H ≤ diam) :
    0 < c.eps/diam ∧ c.eps/diam < 1/(c.J : ℝ) := by
  obtain ⟨hn,hw,_,hh⟩ := c.positive
  have hj : (0:ℝ) < c.J := zero_lt_one.trans_le c.j1
  have he := c.tolerance.1
  refine ⟨div_pos he (hh.trans_le lower),?_⟩
  apply lt_of_le_of_lt (div_le_div_of_nonneg_left he.le hh lower)
  rw [c.ratio_eq]
  apply one_div_lt_one_div_of_lt hj
  exact lt_mul_of_one_lt_left hj (by nlinarith [c.sizeW.2.1,c.n5])

/-- With (a,k) = (F,k) or (2,F) this gives both promised
face-count restrictions. The instance's face count must be supplied. -/
theorem relative_power {diam : ℝ} (lower : c.H ≤ diam) {a k : ℕ}
    (ha : 0 < a) (hj : a^k ≤ c.J) : c.eps/diam < 1/(a:ℝ)^k := by
  apply (c.relative lower).2.trans_le
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj)

theorem requested {diam δ : ℝ} (lower : c.H ≤ diam) (hd : 0 < δ)
    (hj : 1/δ ≤ c.J) : c.eps/diam < δ := by
  apply (c.relative lower).2.trans_le
  rw [div_le_iff₀ (zero_lt_one.trans_le c.j1),mul_comm]
  exact (div_le_iff₀ hd).mp hj

/-- A short input edge already prevents a small tolerance relative to
the shortest edge, regardless of the height multiplier. -/
theorem local_obstruction {s : ℝ} (hs : 0 < s) (he : s ≤ c.w/8) :
    2^29*(4*c.n+20)*c.N^3 ≤ c.eps/s := by
  have hn := c.positive.1.trans_le c.lo
  calc
    _ = c.eps/(c.w/8) := by unfold eps U W w; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left c.tolerance.1.le hs he

theorem margins_exact : c.budget-c.yes = c.H/10 ∧ c.no-c.budget = c.H/10 := by
  unfold budget yes no
  constructor <;> ring

/-- Both low points at equal heights and arbitrary points in the upper strip
satisfy a common strict bound. The spare W is uniform in the parameters. -/
theorem distance {p q : Space} (hp : c.envelope p) (hq : c.envelope q)
    (sync : p.2 = q.2 ∨ c.H ≤ p.2 ∧ c.H ≤ q.2) :
    spaceSq p q < (c.eps-c.W)^2 := by
  obtain ⟨px,px',py,py',_,pz⟩ := hp
  obtain ⟨qx,qx',qy,qy',_,qz⟩ := hq
  obtain ⟨hn,hw,_,_⟩ := c.positive
  have hN := hn.trans_le c.lo
  have ht : 0 < c.cap := by unfold cap U w; positivity
  have hgap := c.tolerance.2.2
  have hw' := c.sizeW.2.1
  unfold x0 at px qx
  have h5 := c.n5
  have x : (p.1.1-q.1.1)^2 ≤ (3*c.W/2)^2 := by
    apply sq_le_sq'
    · linarith
    · linarith
  have y : (p.1.2-q.1.2)^2 ≤ (c.W/2)^2 := by apply sq_le_sq' <;> linarith
  have z : (p.2-q.2)^2 ≤ c.cap^2 := by
    apply sq_le_sq' <;> rcases sync with he|⟨he,hf⟩ <;> linarith
  have hsq : (2*c.W+c.cap)^2 < (c.eps-c.W)^2 := by gcongr
  unfold spaceSq dist2
  nlinarith [mul_pos hw ht]

def anchor (h : ℝ) : Space := ((c.x0,0),h)

theorem anchor_envelope {h : ℝ} (hh : h ∈ Icc 0 c.H) : c.envelope (c.anchor h) := by
  obtain ⟨hn,hw,_,_⟩ := c.positive
  have hN := hn.trans_le c.lo
  have ht : 0 < c.cap := by unfold cap U w; positivity
  simp only [envelope,anchor,x0]
  exact ⟨le_rfl,by linarith,by linarith,by linarith,hh.1,by linarith [hh.2]⟩

/-- A sufficient subset of the permitted offset, consisting of whole
non-separating balls about points of the actual target. -/
def wholeBalls (Q : Set Space) : Set Space :=
  {p | ∃ a ∈ Q, p ∈ ball3 a c.eps ∧ IsPathConnected (ball3 a c.eps \ Q)}

theorem offset {Q : Set Space} (anchors : ∀ h ∈ Icc 0 c.H, c.anchor h ∈ Q)
    (walls : ∀ h ∈ Icc 0 c.H, Walls Q c.x0 h) {p : Space} (hp : c.envelope p) :
    p ∈ c.wholeBalls Q := by
  let z := min p.2 c.H
  have hz : z ∈ Icc 0 c.H := ⟨le_min hp.2.2.2.2.1 c.positive.2.2.2.le,min_le_right _ _⟩
  refine ⟨_,anchors z hz,?_,(walls z hz).escape c.tolerance.1⟩
  have ht : p.2 = z ∨ c.H ≤ p.2 ∧ c.H ≤ z := by
    rcases le_total p.2 c.H with h|h
    · exact Or.inl (min_eq_left h).symm
    · exact Or.inr ⟨h,le_min h le_rfl⟩
  have he := c.distance hp (c.anchor_envelope hz) ht
  apply lt_trans he
  have := c.positive.2.1
  have := c.tolerance.2.1
  gcongr; linarith

end Scale
end
end Origamizer

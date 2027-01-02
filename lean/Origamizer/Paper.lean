import Origamizer.Area
import Origamizer.Scale
import Origamizer.Layers

open Set MeasureTheory
namespace Origamizer.Scale
noncomputable section
variable (c : Scale)

/-- The pentagon in the proposed witness. m = W, in unscaled units. -/
def paper (extra : ℝ) : Set Plane :=
  rect (c.W+c.D) (c.H+extra) ∩ {p | p.2 ≤ c.H+c.U+c.W*(c.W-p.1)}

theorem boundsD : 0 < c.D ∧ c.D < c.n ∧ 2 < c.U - c.W*c.D := by
  obtain ⟨hn,hw,_,_⟩ := c.positive
  have hN := hn.trans_le c.lo
  have hl : c.n ≤ c.N := c.lo
  have h₁ : c.D < c.n := by unfold D w; field_simp; linarith
  have h₂ : 0 < c.D := by
    unfold D w
    have ht : 0 < 16*c.n*(1/(4096*c.N)) := by positivity
    linarith [c.n5]
  have hs := c.sizeW.2.1
  have hn5 := c.n5
  refine ⟨h₂,h₁,?_⟩
  unfold U
  nlinarith

theorem headroom : c.M < c.W^2/2 ∧ 2*c.w < c.W/2 := by
  obtain ⟨hn,hw,_,_⟩ := c.positive
  have hl : c.n ≤ c.N := c.lo
  have hN := hn.trans_le hl
  have h5 := c.n5
  constructor
  · have ha : c.W ≥ 16384*c.n^2 := by unfold W; nlinarith
    have hb : 100*(c.n+1)*(4*c.n+20) < c.W/2 := by nlinarith
    unfold M U
    linarith [mul_lt_mul_of_pos_left hb hw]
  · have : c.w < 1 := by unfold w; field_simp; linarith
    linarith [c.sizeW.2.1]

theorem convex_paper (m : ℝ) : Convex ℝ (c.paper m) := by
  apply Convex.inter ((convex_Icc _ _).prod (convex_Icc _ _))
  intro x hx y hy a b ha hb e
  change x.2 ≤ _ at hx
  change y.2 ≤ _ at hy
  simp only [mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hh := mul_le_mul_of_nonneg_left hx ha
  have hk := mul_le_mul_of_nonneg_left hy hb
  have he := congrArg (fun r => r * (c.H+c.U+c.W^2)) e
  dsimp at he
  linarith

theorem compact_paper (m : ℝ) : IsCompact (c.paper m) := by
  apply (isCompact_Icc.prod isCompact_Icc).inter_right
  exact isClosed_le continuous_snd (by fun_prop)

theorem survives {m x y : ℝ} (hm : m ≤ c.M) (hx : 0 ≤ x) (hx' : x ≤ 2*c.w)
    (hy : 0 ≤ y) (hy' : y ≤ c.H+m) : (x,y) ∈ c.paper m := by
  obtain ⟨_,hw,_,_⟩ := c.positive
  have hU : 0 < c.U := by have := c.positive.1; unfold U; positivity
  obtain ⟨h1,h2⟩ := c.headroom
  refine ⟨⟨⟨hx,by linarith [c.boundsD.1]⟩,hy,hy'⟩,?_⟩
  change y ≤ c.H+c.U+c.W*(c.W-x)
  nlinarith

theorem preserved_layers {m x y : ℝ} (j : ℕ) (hm : m ≤ c.M) (hx : 0 ≤ x)
    (hx' : x ≤ c.w) (hy : 0 ≤ y) (hy' : y ≤ c.H+m) :
    ∃ l, (Layers.layers (j+1) c.w x).filter
        (fun u => by classical exact decide ((u,y) ∈ c.paper m)) = x :: (l ++ [2*c.w-x]) := by
  classical
  apply Layers.clipped j hx hx'
  intro u hu hu'
  exact decide_eq_true (c.survives hm hu hu' hy hy')

theorem upper_bound {m : ℝ} (hm : m ≤ c.M) : area (c.paper m) < c.yes := by
  have sub : c.paper m ⊆ rect (c.W+c.D) (c.H+c.M) :=
    fun _ h => ⟨h.1.1,h.1.2.1,h.1.2.2.trans (add_le_add_right hm _)⟩
  have hm' : area (c.paper m) ≤ area (rect (c.W+c.D) (c.H+c.M)) :=
    measureReal_mono sub (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  obtain ⟨_,hw,hM,hH⟩ := c.positive
  rw [area_rect (add_pos hw c.boundsD.1).le (add_pos hH hM).le] at hm'
  exact hm'.trans_lt c.paper_cap

end
end Origamizer.Scale

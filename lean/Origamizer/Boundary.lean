import Origamizer.Spatial

/-! Diameter control is separate from interior coverage. No particular
parametrization of the two boundary curves is required for the estimate. -/
open Set
namespace Origamizer
noncomputable section

theorem Scale.diameter_sq (c : Scale) :
    (c.W+c.D)^2+(c.H+c.M)^2 < (2*c.H)^2 := by
  obtain ⟨hn,hw,hm,hh⟩ := c.positive
  have hn' := c.n5
  have hw' := c.sizeW.2.1
  have hd := c.boundsD
  have hm' : 1 < c.M := by
    have hu : 0 < c.U := by unfold Scale.U; positivity
    unfold Scale.M
    nlinarith
  have h1 : 2*(c.W+c.D) < c.H := by nlinarith [c.height_min]
  have h2 : 2*c.M < c.H := by nlinarith [c.height_min]
  have ha : (c.W+c.D)^2 ≤ (c.H/2)^2 := by
    have := hd.1
    gcongr; linarith
  have hb : (c.H+c.M)^2 ≤ (3*c.H/2)^2 := by gcongr; linarith
  nlinarith

theorem Scale.paper_diameter (c : Scale) {m : ℝ} (hm : m ≤ c.M)
    {p q : Plane} (hp : p ∈ c.paper m) (hq : q ∈ c.paper m) :
    dist2 p q < (2*c.H)^2 := by
  apply lt_of_le_of_lt _ c.diameter_sq
  unfold dist2
  obtain ⟨⟨px,px'⟩,⟨py,py'⟩⟩ := hp.1
  obtain ⟨⟨qx,qx'⟩,⟨qy,qy'⟩⟩ := hq.1
  apply add_le_add
  · nlinarith [mul_nonneg (show 0 ≤ c.W+c.D-(p.1-q.1) by linarith)
      (show 0 ≤ c.W+c.D+(p.1-q.1) by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ c.H+c.M-(p.2-q.2) by linarith)
      (show 0 ≤ c.H+c.M+(p.2-q.2) by linarith)]

theorem boundary_estimate {c : Scale} {m : ℝ} (hm : m ≤ c.M)
    {f : Plane → Space} (h : LowerFaces c (c.paper m) f)
    {ι : Type} (a b : ι → Space) (ha : ∀ i, a i ∈ f '' c.paper m)
    (hb : ∀ i, b i ∈ f '' c.paper m) :
    ∀ i j, spaceSq (a i) (b j) < (10*c.H)^2 := by
  intro i j
  obtain ⟨p,hp,hp'⟩ := ha i
  obtain ⟨q,hq,hq'⟩ := hb j
  rw [← hp',← hq']
  exact (h.short p hp q hq).trans_lt
    ((c.paper_diameter hm hp hq).trans (by nlinarith [h.h]))
end
end Origamizer

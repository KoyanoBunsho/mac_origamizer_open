import Origamizer.Lower

/-! A concrete, strictly weaker decision problem. A projection forgets the
upper connectors, depth and layer order. A unit tour gives a witness to that
relaxation by a piecewise linear interpolation on a rectangle. -/
namespace Origamizer
noncomputable section
namespace Guide

private theorem triangle {a b c : Plane} {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hab : dist2 a b ≤ u^2) (hbc : dist2 b c ≤ v^2) :
    dist2 a c ≤ (u+v)^2 := by
  let x := a.1-b.1
  let y := a.2-b.2
  let z := b.1-c.1
  let w := b.2-c.2
  change x^2+y^2 ≤ u^2 at hab
  change z^2+w^2 ≤ v^2 at hbc
  have hmul := mul_le_mul hab hbc (by positivity) (by positivity)
  have hs : (x*z+y*w)^2 ≤ (u*v)^2 := by
    linarith [sq_nonneg (x*w-y*z)]
  have hdot : x*z+y*w ≤ u*v := by nlinarith [mul_nonneg hu hv]
  have he : dist2 a c = (x+z)^2 + (y+w)^2 := by unfold dist2 x y z w; ring
  rw [he]
  linarith

def Short (f : ℝ → Plane) := ∀ x y : ℝ, dist2 (f x) (f y) ≤ (x-y)^2

private theorem join {f g : ℝ → Plane} {d : ℝ} (hf : Short f) (hg : Short g)
    (he : f d = g 0) : Short (fun u => if u ≤ d then f u else g (u-d)) := by
  intro x y
  dsimp
  split <;> split
  · exact hf _ _
  · rename_i hx hy
    have h₁ := hf x d
    rw [he] at h₁
    have h₂ := hg 0 (y-d)
    apply le_trans (b := (d-x+(y-d))^2) _ (by linarith)
    exact triangle (by linarith) (by linarith) (b := g 0) (by linarith) (by linarith)
  · rename_i hx hy
    have h₁ := hf d y
    rw [he] at h₁
    have h₂ := hg (x-d) 0
    apply le_trans (b := ((x-d)+(d-y))^2) _ (by linarith)
    exact triangle (by linarith) (by linarith) (b := g 0) (by linarith) (by linarith)
  · linarith [hg (x-d) (y-d)]

def leg (a b : Plane) (d u : ℝ) : Plane :=
  (a.1 + u/d*(b.1-a.1), a.2 + u/d*(b.2-a.2))

theorem interpolate {a b : Plane} {d : ℝ} (hd : 0 < d) (h : dist2 a b ≤ d^2) :
    Short (leg a b d) := by
  intro x y
  have e : dist2 (leg a b d x) (leg a b d y) = ((x-y)/d)^2 * dist2 a b := by
    simp only [dist2,leg]
    ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  field_simp

def Steps (d : ℝ) (a b : Site) := dist2 (pos a) (pos b) ≤ d^2

private theorem walk {d : ℝ} (hd : 0 < d) (a : Site) (xs : List Site)
    (hc : (a :: xs).IsChain (Steps d)) :
    ∃ f : ℝ → Plane, Short f ∧ f 0 = pos a ∧
      ∀ q ∈ a :: xs, ∃ u : ℝ, 0 ≤ u ∧ u ≤ xs.length*d ∧ f u = pos q := by
  induction xs generalizing a with
  | nil =>
    refine ⟨fun _ => pos a,?_,rfl,?_⟩
    · intro x y; simp [dist2, sq_nonneg]
    · intro q hq; simp at hq; exact ⟨0,by simp [hq]⟩
  | cons b xs ih =>
    obtain ⟨hab,hc'⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨g,hg,hb,ht⟩ := ih b hc'
    let f := leg (pos a) (pos b) d
    have he : f d = g 0 := by simp [hb,f,leg,hd.ne']
    refine ⟨_,join (interpolate hd hab) hg he,by simp [hd.le,leg],?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨0,le_rfl,by positivity,by simp [hd.le,leg]⟩
    obtain ⟨u,hu,hu',e⟩ := ht q hq
    refine ⟨u+d,by linarith,by rw [List.length_cons]; push_cast; linarith,?_⟩
    dsimp
    split
    · have hz : u = 0 := by linarith
      subst u
      simpa [f] using he.trans e
    · simpa using e

theorem rectangle (c : Scale) (xs : List Site) (hp : (s :: xs).Perm c.g.sites)
    {d : ℝ} (hd : 0 < d) (hc : (s :: xs).IsChain (Steps d)) :
    ∃ f, Projection c (rect (c.W+1/2+xs.length*d) c.H) f := by
  obtain ⟨g,hg,h0,hit⟩ := walk hd s xs hc
  let k := c.W+1/2
  let f := fun u : ℝ => if u ≤ 0 then (u,(0:ℝ)) else g (u-0)
  have hf : Short f := join (f := fun u => (u,(0:ℝ))) (d := 0)
    (by intro x y; simp [dist2]) hg (by simp [h0,s,pos])
  obtain ⟨_,hw,_,hh⟩ := c.positive
  have hn : 0 ≤ xs.length*d := by positivity
  refine ⟨fun p => f (p.1-k), ⟨⟨isCompact_Icc.prod isCompact_Icc,
    (convex_Icc _ _).prod (convex_Icc _ _),?_,by linarith,hh⟩,?_,?_,?_⟩⟩
  · intro p h
    exact ⟨⟨h.1.1,by linarith [h.1.2]⟩,h.2⟩
  · intro p _ q _
    have h := hf (p.1-k) (q.1-k)
    exact h.trans (by unfold dist2; linarith [sq_nonneg (p.2-q.2)])
  · intro p h
    have he : p.1-k ≤ 0 := by unfold k; linarith [h.1.2]
    simp only [f,if_pos he,k,Prod.mk.injEq,and_true]; ring
  · intro q hq
    obtain ⟨u,hu,hu',e⟩ := hit q (hp.mem_iff.mpr hq)
    have hx : k+u ∈ Set.Icc 0 (c.W+1/2+xs.length*d) :=
      ⟨by unfold k; linarith,by unfold k; linarith⟩
    refine ⟨(k+u,0), ⟨hx,le_rfl,hh.le⟩, (k+u,c.H), ⟨hx,hh.le,le_rfl⟩,by simp [dist2],?_⟩
    rintro _ ⟨a,b,_,_,hab,rfl⟩
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,← add_mul,hab,one_mul,add_sub_cancel_left]
    unfold f
    split
    · have : u = 0 := by linarith
      subst u
      simpa [pos,s] using h0.symm.trans e
    · simpa using e

theorem unit {a b : Site} (h : adj a b) : Steps 1 a b := by
  unfold Steps dist2
  simp only [pos,one_pow]
  unfold adj sq at h
  exact_mod_cast h.le

theorem relaxed_iff (c : Scale) :
    c.g.HC ↔ ∃ P f, Projection c P f ∧ area P ≤ c.budget := by
  constructor
  · intro hc
    obtain ⟨xs,hp,hpath⟩ := c.g.hc_to_hp hc
    obtain ⟨f,hf⟩ := rectangle c xs hp zero_lt_one (hpath.imp (fun _ _ h => unit h))
    refine ⟨_,f,hf,?_⟩
    obtain ⟨_,hw,_,hh⟩ := c.positive
    have hl : c.n = (xs.length : ℝ)+1 := by unfold Scale.n; rw [← hp.length_eq]; simp
    rw [area_rect (by positivity) hh.le]
    unfold Scale.budget
    rw [hl]; linarith
  · rintro ⟨P,f,hf,ha⟩
    by_contra hno
    exact (not_le.mpr (c.gap.2.trans (hf.lower_bound hno))) ha

end Guide
end
end Origamizer

import Origamizer.Geometric
import Mathlib.Analysis.Convex.PathConnected

/-! Explicit parametrization of the comb in the original paper.
The final excursion returns along the four edges of the upper rim. -/
namespace Origamizer.Contour
open Set
noncomputable section
variable {c : Scale} {m x y : ℝ} {K : Set Space} {F : Plane → Space}

def knee (c : Scale) (m : ℝ) := c.W - (m-c.U)/c.W

def high (c : Scale) (m : ℝ) : Set Plane := c.paper m ∩ {p | c.H ≤ p.2}

theorem high_convex (c : Scale) (m : ℝ) : Convex ℝ (high c m) := by
  apply (c.convex_paper m).inter
  intro p hp q hq a b ha hb e
  change c.H ≤ p.2 at hp
  change c.H ≤ q.2 at hq
  simp only [mem_setOf_eq,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hq hb,
    congrArg (· * c.H) e]

def rim (c : Scale) (m : ℝ) : Path (c.W+c.D,c.H) (0,c.H) :=
  let a := (c.W+c.D,c.H+c.U-c.W*c.D)
  let b := (knee c m,c.H+m)
  let d := ((0:ℝ),c.H+m)
  (((Path.segment _ a).trans (Path.segment a b)).trans (Path.segment b d)).trans
    (Path.segment d _)

theorem roof (hm : c.U ≤ m) (hx : x ∈ Icc 0 (c.W+c.D)) : (x,c.H) ∈ high c m :=
  ⟨c.bottom_band hm hx ⟨c.positive.2.2.2.le,by linarith⟩,le_refl c.H⟩

theorem rim_high (l : c.U ≤ m) (u : m ≤ c.M) : range (rim c m) ⊆ high c m := by
  have hw := c.positive.2.1
  have hh := c.positive.2.2.2
  have hu := Track.cutoff c
  have hd := c.boundsD.1
  have hr := c.boundsD.2.2
  have cap := c.headroom.1
  have hit : c.W * (c.W - knee c m) = m-c.U := by
    unfold knee
    field_simp
    ring
  have kl : 0 ≤ knee c m := by nlinarith
  have kr : knee c m ≤ c.W := by nlinarith
  have ha : (c.W+c.D,c.H+c.U-c.W*c.D) ∈ high c m := by
    simp only [high,Scale.paper,rect,mem_inter_iff,mem_setOf_eq,mem_prod,mem_Icc]
    split_ands <;> nlinarith
  have hb : (knee c m,c.H+m) ∈ high c m := by
    simp only [high,Scale.paper,rect,mem_inter_iff,mem_setOf_eq,mem_prod,mem_Icc]
    split_ands <;> nlinarith
  have he : ((0:ℝ),c.H+m) ∈ high c m := by
    simp only [high,Scale.paper,rect,mem_inter_iff,mem_setOf_eq,mem_prod,mem_Icc]
    split_ands <;> nlinarith
  have cv := high_convex c m
  simp only [rim,Path.trans_range,Path.range_segment,union_subset_iff]
  exact ⟨⟨⟨cv.segment_subset (roof l ⟨by linarith,le_rfl⟩) ha,cv.segment_subset ha hb⟩,
    cv.segment_subset hb he⟩,cv.segment_subset he (roof l ⟨le_rfl,by linarith⟩)⟩

def tooth (c : Scale) (x y : ℝ) {z : Plane} (across : Path (y,c.H) z) :
    Path (x,c.H) z :=
  (((Path.segment (x,c.H) (x,0)).trans (Path.segment (x,0) (y,0))).trans
    (Path.segment (y,0) (y,c.H))).trans across

def walk (c : Scale) (m : ℝ) : (n i : ℕ) → (x : ℝ) → Path (x,c.H) (0,c.H)
  | 0, _, x => tooth c x (c.W+c.D) (rim c m)
  | n+1, i, x =>
    (tooth c x (c.left i) (Path.segment _ (c.right i,c.H))).trans
      (walk c m n (i+1) (c.right i))

def loop (c : Scale) (m : ℝ) : Path ((0:ℝ),c.H) (0,c.H) :=
  walk c m c.g.sites.length 0 0

/-- The paper and spatial paths use exactly the same parameter. -/
structure Image (P : Set Plane) (f : Plane → Space) {a b : Plane}
    (p : Path a b) (q : Path (f a) (f b)) : Prop where
  inside : range p ⊆ P
  point : ∀ t, q t = f (p t)

theorem Image.join {a b d : Plane} {p : Path a b} {r : Path b d}
    {q : Path (F a) (F b)} {s : Path (F b) (F d)} {P : Set Plane}
    (h : Image P F p q) (g : Image P F r s) : Image P F (p.trans r) (q.trans s) := by
  constructor
  · rw [Path.trans_range]; exact union_subset h.inside g.inside
  intro t
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact h.point _
  · exact g.point _

theorem map_path (b : Ribbon.Built c m K F) {a d : Plane}
    (p : Path a d) (hp : range p ⊆ c.paper m) :
    ∃ q, Image (c.paper m) F p q :=
  ⟨p.map' (b.lower.continuous.mono hp),hp,fun _ => rfl⟩

private theorem line_height (x u y v : ℝ) (t : unitInterval) :
    (Path.segment (x,u) (y,v) t).2 = (1-t.val)*u+t.val*v := by
  simp [Path.segment_apply,AffineMap.lineMap_apply_module]

theorem tooth_wave (b : Ribbon.Built c m K F) {z : Plane}
    (hx : x ∈ Icc 0 (c.W+c.D)) (hy : y ∈ Icc 0 (c.W+c.D))
    (p : Path (y,c.H) z) (hp : range p ⊆ high c m) :
    ∃ q, Image (c.paper m) F (tooth c x y p) q ∧ c.Wave q := by
  have hh := c.positive.2.2.2
  have cv := b.bottom.convex
  have x0 := c.bottom_band b.space.1 hx (v := 0) ⟨le_rfl,by linarith⟩
  have y0 := c.bottom_band b.space.1 hy (v := 0) ⟨le_rfl,by linarith⟩
  have xh := (roof b.space.1 hx).1
  have yh := (roof b.space.1 hy).1
  obtain ⟨d,hd⟩ := map_path b (Path.segment (x,c.H) (x,0))
    (by rw [Path.range_segment]; exact cv.segment_subset xh x0)
  obtain ⟨e,he⟩ := map_path b (Path.segment (x,0) (y,0))
    (by rw [Path.range_segment]; exact cv.segment_subset x0 y0)
  obtain ⟨u,hu⟩ := map_path b (Path.segment (y,0) (y,c.H))
    (by rw [Path.range_segment]; exact cv.segment_subset y0 yh)
  obtain ⟨a,ha⟩ := map_path b p (hp.trans inter_subset_left)
  refine ⟨_,((hd.join he).join hu).join ha,.mk d e u a ?_ ?_ ?_ ?_⟩
  · intro t
    rw [hd.point,b.lowHeight _ (hd.inside (mem_range_self t)),line_height]
    · ring
    rw [line_height]; nlinarith [t.property.1]
  · intro t
    rw [he.point,b.lowHeight _ (he.inside (mem_range_self t)),line_height]
    · ring
    rw [line_height]; linarith
  · intro t
    rw [hu.point,b.lowHeight _ (hu.inside (mem_range_self t)),line_height]
    · ring
    rw [line_height]; nlinarith [t.property.2]
  · intro t
    obtain ⟨h₁,h₂⟩ := hp (mem_range_self t)
    rw [ha.point]
    have hh' := b.sync _ h₁
    rw [min_eq_right h₂] at hh'
    exact hh'.trans_le (min_le_left _ _)

theorem walk_waves (b : Ribbon.Built c m K F) (n i : ℕ)
    (size : i+n = c.g.sites.length) (hx : x ∈ Icc 0 (c.W+c.D)) :
    ∃ q, Image (c.paper m) F (walk c m n i x) q ∧ c.Waves (n+1) q := by
  induction n generalizing i x with
  | zero =>
    have hr : c.W+c.D ∈ Icc 0 (c.W+c.D) :=
      ⟨add_nonneg c.positive.2.1.le c.boundsD.1.le,le_rfl⟩
    obtain ⟨q,h,w⟩ := tooth_wave b hx hr (rim c m) (rim_high b.space.1 b.space.2)
    exact ⟨q,h,.one w⟩
  | succ n ih =>
    obtain ⟨l,e,r,_⟩ := c.slots ⟨i,by omega⟩
    have hl : c.left i ∈ Icc 0 (c.W+c.D) :=
      ⟨c.positive.2.1.le.trans l.le,e.le.trans r.le⟩
    have hr : c.right i ∈ Icc 0 (c.W+c.D) := ⟨hl.1.trans e.le,r.le⟩
    have sub : range (Path.segment (c.left i,c.H) (c.right i,c.H)) ⊆ high c m := by
      rw [Path.range_segment]
      exact (high_convex c m).segment_subset (roof b.space.1 hl) (roof b.space.1 hr)
    obtain ⟨q,h,w⟩ := tooth_wave b hx hl _ sub
    obtain ⟨p,hp,wp⟩ := ih (i+1) (by omega) hr
    exact ⟨_,h.join hp,.more w wp⟩

theorem loop_waves (b : Ribbon.Built c m K F) :
    ∃ q, Image (c.paper m) F (loop c m) q ∧ c.Waves (c.g.sites.length+1) q :=
  walk_waves b _ 0 (by simp) ⟨le_rfl,add_nonneg c.positive.2.1.le c.boundsD.1.le⟩

/-- Only the target parametrization is supplied. The other curve here
is the actual image of an explicit polygonal loop on the pentagon. -/
theorem distance (b : Ribbon.Built c m K F) {Q T : Set Space}
    (mesh : RowPanels c Q) (dense : Q ⊆ closure T) (hit : T ⊆ Ribbon.swept c K)
    {a : Space} {q : Path a a} (wave : c.Waves (c.g.sites.length+1) q)
    (target : ∀ t, q t ∈ Q) :
    range (loop c m) ⊆ c.paper m ∧ T ⊆ F '' c.retained m ∧
      ∃ r, 0 < r ∧ r < c.eps ∧ ∀ t, spaceSq (F (loop c m t)) (q t) ≤ r^2 := by
  obtain ⟨p,img,wp⟩ := loop_waves b
  obtain ⟨all,inside,_⟩ := b.cover mesh dense hit
  have out : ∀ t, c.envelope (p t) := by
    intro t
    rw [img.point]
    exact b.envelope _ (img.inside (mem_range_self _))
  have bound : ∀ t, c.envelope (q t) := by
    intro t
    obtain ⟨x,hx,e⟩ := all (target t)
    rw [← e]
    exact b.envelope x hx
  obtain ⟨r,hr,hr',e⟩ := Scale.loop_bound wp wave out bound
  exact ⟨img.inside,inside,r,hr,hr',fun t => by rw [← img.point]; exact e t⟩

end
end Origamizer.Contour

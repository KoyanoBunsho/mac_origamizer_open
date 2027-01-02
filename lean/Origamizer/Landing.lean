import Origamizer.Base
import Origamizer.Certificate

/-! An isometric copy of each entire lower rectangle, with no
centreline, nonexpansion or coverage assumptions. All the statements
about points above H+U are kept separate from this construction. -/
open Set
namespace Origamizer
noncomputable section

def columnPoint (q : Site) (u z : ℝ) : Space :=
  (((q.1:ℝ)+u,(q.2:ℝ)),z)

/-- Lower rectangles in the coordinates of the reference panel. The
chosen inverse of a column may be any planar isometry. -/
structure LowerPanels (c : Scale) (P : Set Plane) (F : Plane → Space) : Prop where
  compact : IsCompact P
  convex : Convex ℝ P
  reference : ∀ p ∈ rect c.W c.H, p ∈ P ∧ F p = ((p.1-c.W-1/2,0),p.2)
  column : ∀ q ∈ c.g.sites, ∃ g : Plane → Plane,
    (∀ x y, dist2 (g x) (g y) = dist2 x y) ∧
    ∀ u z : ℝ, |u| ≤ c.w/16 → z ∈ Icc 0 c.H →
      g (u,z) ∈ P ∧ F (g (u,z)) = columnPoint q u z

variable {c : Scale} {m : ℝ} {P : Set Plane} {F : Plane → Space}

theorem LowerPanels.project (panels : LowerPanels c P F) (pieces : RigidCover P F) :
    LowerFaces c P F := by
  have hh := c.positive.2.2.2
  refine pieces.lowerFaces ⟨panels.compact,panels.convex,
    fun _ hp => (panels.reference _ hp).1,c.positive.2.1,hh⟩
    (fun _ hp => (panels.reference _ hp).2) ?_
  intro q hq
  obtain ⟨g,rig,all⟩ := panels.column q hq
  have hw : |(0:ℝ)| ≤ c.w/16 := by rw [abs_zero]; linarith [c.pitch.1]
  obtain ⟨ha,he⟩ := all 0 0 hw ⟨le_rfl,hh.le⟩
  obtain ⟨hb,hf⟩ := all 0 c.H hw ⟨hh.le,le_rfl⟩
  exact ⟨_,ha,_,hb,by rw [rig]; simp [dist2],
    by simpa [columnPoint,pos] using he,by simpa [columnPoint,pos] using hf⟩

theorem Scale.bottom_band (c : Scale) (hm : c.U ≤ m) {x v : ℝ}
    (hx : x ∈ Icc 0 (c.W+c.D)) (hv : v ∈ Icc 0 (c.H+1)) : (x,v) ∈ c.paper m := by
  obtain ⟨hl,hr⟩ := hx
  obtain ⟨vl,vr⟩ := hv
  have hw := c.positive.2.1
  have hu := c.boundsD.2.2
  have hd := c.boundsD.1
  refine ⟨⟨⟨hl,hr⟩,vl,?_⟩,?_⟩ <;> dsimp <;> nlinarith

namespace Track
variable {f : ℝ → Plane}

/-- Extension along the upper edge may change the left hand side only
above the cutoff. -/
def Agrees (c : Scale) (m : ℝ) (f : ℝ → Plane) (F : Plane → Space) :=
  ∀ p ∈ c.paper m, p.2 ≤ c.H+c.U → F p = extrude f p

theorem cutoff (c : Scale) : 1 < c.U := by
  nlinarith [c.boundsD.1,c.boundsD.2.2,c.positive.2.1]

theorem Base.reference_copy (h : Base c f) (hm : c.U ≤ m) (eq : Agrees c m f F)
    {x z : ℝ} (hx : x ∈ Icc 0 c.W) (hz : z ∈ Icc 0 (c.H+1)) :
    (x,z) ∈ c.paper m ∧ F (x,z) = (reference c x,z) := by
  have hp := c.bottom_band hm (x := x) ⟨hx.1,by linarith [hx.2,c.boundsD.1]⟩ hz
  exact ⟨hp,(eq _ hp (by dsimp; linarith [hz.2,cutoff c])).trans
    (congrArg (fun u => (u,z)) (h.fixed x hx))⟩

private theorem reflect (hd : Sign m) (x : ℝ) : |m*x| = |x| ∧ m*(m*x)=x := by
  rcases hd with rfl|rfl <;> simp

/-- One affine inverse works across the whole rectangle, including its
edges, and comes with the offset required by the comb clearance proof. -/
theorem Base.column_copy (h : Base c f) (hm : c.U ≤ m) (eq : Agrees c m f F)
    (q : Site) (hq : q ∈ c.g.sites) :
    ∃ (i : Fin c.g.sites.length) (s d : ℝ), 0 ≤ s ∧ s ≤ 8*c.n*c.w ∧ Sign d ∧
    ∀ u z : ℝ, |u| ≤ 3*c.w → z ∈ Icc 0 (c.H+1) →
      (c.center i.val s+d*u,z) ∈ c.paper m ∧
      F (c.center i.val s+d*u,z) = columnPoint q u z := by
  obtain ⟨i,s,d,hs,hr,hd,all⟩ := h.panels q hq
  refine ⟨i,s,d,hs,hr,hd,?_⟩
  intro u z hu hz
  obtain ⟨ha,hb⟩ := reflect hd u
  obtain ⟨hx,he⟩ := all (d*u) (ha.trans_le hu)
  have hp := c.bottom_band hm hx hz
  refine ⟨hp,?_⟩
  rw [eq _ hp (by dsimp; linarith [hz.2,cutoff c])]
  simp only [extrude,he,hb,columnPoint]

theorem Base.lowerPanels (h : Base c f) (hm : c.U ≤ m) (eq : Agrees c m f F) :
    LowerPanels c (c.paper m) F := by
  refine ⟨c.compact_paper _,c.convex_paper _,?_,?_⟩
  · rintro ⟨x,z⟩ ⟨hx,l,r⟩
    exact h.reference_copy hm eq hx ⟨l,by dsimp at r; linarith⟩
  intro q hq
  obtain ⟨i,s,d,_,_,hd,all⟩ := h.column_copy hm eq q hq
  refine ⟨fun x => (c.center i.val s+d*x.1,x.2),?_,?_⟩
  · intro x y
    rcases hd with rfl|rfl <;> simp [dist2]
    ring
  exact fun u z hu hz => all u z (by linarith [c.pitch.1]) ⟨hz.1,by linarith [hz.2]⟩

/-- A sufficient description for the portion of the intrinsic interior
at or below H+1. This includes all seams between adjacent low faces. -/
def low (c : Scale) (q : Space) : Prop :=
  ∃ z ∈ Ioc 0 (c.H+1),
    (∃ x ∈ Ioc 0 c.W, q = (reference c x,z)) ∨
    ∃ a ∈ c.g.sites, ∃ u : ℝ, |u| ≤ c.w/16 ∧ q = columnPoint a u z

theorem Base.low_lift (h : Base c f) (hm : c.U ≤ m) (eq : Agrees c m f F)
    {q : Space} (hq : low c q) : LiftAt c m F q := by
  obtain ⟨z,hz,⟨x,hx,rfl⟩|⟨a,ha,u,hu,rfl⟩⟩ := hq
  · exact .lower hx.1 hx.2 hz.1 hz.2 (h.reference_copy hm eq ⟨hx.1.le,hx.2⟩ ⟨hz.1.le,hz.2⟩).2
  obtain ⟨i,s,d,l,r,hd,all⟩ := h.column_copy hm eq a ha
  refine .column i hz.1 hz.2 l r (x := c.center i.val s+d*u) ?_
    (all u z (by linarith [c.pitch.1]) ⟨hz.1.le,hz.2⟩).2
  rw [add_sub_cancel_left,(reflect hd u).1]
  exact hu

end Track
end
end Origamizer

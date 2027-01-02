import Origamizer.Ribbon

/-! A full down-and-back branch in unscaled coordinates. Its four
closed pieces cover the strip, including both diagonal seams. -/
namespace Origamizer.Ribbon
open Set Tower
noncomputable section
variable {c : Scale} {A : Plane} {d : ℝ}

def depth (c : Scale) := top c - (c.H+1)
def delay (c : Scale) := 2*depth c+c.w
def span (c : Scale) := delay c+c.w

theorem deep (c : Scale) : 0 < depth c := by
  unfold depth top
  linarith [Track.cutoff c,c.positive.2.1]

def along (A : Plane) (d x : ℝ) : Plane := (A.1+d*x,A.2)

def window (c : Scale) (p : Branch.Piece) (z : Plane) :=
  match p with
  | .enter => z.2 ≤ c.w-z.1
  | .down => c.w-z.1 ≤ z.2 ∧ z.2 ≤ c.w+depth c
  | .up => c.w+depth c ≤ z.2 ∧ z.2 ≤ delay c+c.w-z.1
  | .exit => delay c+c.w-z.1 ≤ z.2

def tile (c : Scale) (p : Branch.Piece) (z : Plane) : Plane :=
  match p with
  | .enter => (z.2,z.1)
  | .down => (c.w-z.1,c.w-z.2)
  | .up => (c.w-z.1,z.2-delay c)
  | .exit => (z.2-delay c,c.w-z.1)

def swing (c : Scale) (z : Plane) :=
  if z.2 ≤ c.w-z.1 then tile c .enter z else
    if z.2 ≤ c.w+depth c then tile c .down z else
      if z.2 ≤ delay c+c.w-z.1 then tile c .up z else tile c .exit z

def branch (c : Scale) (A : Plane) (d : ℝ) (z : Plane) :=
  edge c (along A d (swing c z).1) (swing c z).2

private def zone (c : Scale) (p : Branch.Piece) :=
  rect c.w (span c) ∩ {z | window c p z}

private theorem closed_zone (c : Scale) (p : Branch.Piece) : IsClosed (zone c p) := by
  apply (isClosed_Icc.prod isClosed_Icc).inter
  cases p <;> simp only [window,setOf_and] <;>
    repeat' first | apply IsClosed.inter | exact isClosed_le (by fun_prop) (by fun_prop)

private theorem assign {z : Plane} (hz : z ∈ rect c.w (span c)) :
    ∃ p, z ∈ zone c p := by
  unfold zone
  by_cases l : z.2 ≤ c.w-z.1
  · exact ⟨.enter,hz,l⟩
  by_cases h : z.2 ≤ c.w+depth c
  · exact ⟨.down,hz,(not_le.mp l).le,h⟩
  rcases le_total z.2 (delay c+c.w-z.1) with u|u
  · exact ⟨.up,hz,(not_le.mp h).le,u⟩
  exact ⟨.exit,hz,u⟩

private theorem match_tile {p : Branch.Piece} {z : Plane} (hz : z ∈ zone c p) :
    swing c z = tile c p z := by
  obtain ⟨⟨⟨l,r⟩,_⟩,hw⟩ := hz
  change window c p z at hw
  have := deep c
  cases p <;> simp only [window,swing,tile,delay] at hw ⊢ <;>
    split_ifs <;> apply Prod.ext <;> dsimp <;> linarith

private theorem tile_rigid (c : Scale) (A : Plane) (hd : Track.Sign d) (p : Branch.Piece) :
    RigidOn (zone c p) (branch c A d) := by
  apply RigidOn.isometry (closed_zone c p)
  intro x hx y hy
  simp only [branch,match_tile hx,match_tile hy]
  cases p <;> rcases hd with rfl|rfl <;> simp only [spaceSq,edge,along,dist2,tile] <;> ring

private theorem tile_bounds {z : Plane} (hz : z ∈ rect c.w (span c)) :
    (swing c z).1 ∈ Icc 0 c.w ∧ (swing c z).2 ∈ Icc (-depth c) c.w := by
  obtain ⟨p,hp⟩ := assign hz
  rw [match_tile hp]
  have h : window c p z := hp.2
  obtain ⟨⟨a,b⟩,l,r⟩ := hz
  have := deep c
  cases p <;> simp only [window,span,tile,delay,mem_Icc] at h r ⊢ <;>
    split_ands <;> linarith

/-- The image required for the vertical stem and the entire horizontal
band (its upper edge is only 5/16 of the full width above Z). -/
def region (c : Scale) (A : Plane) (d : ℝ) : Set Space :=
  {q | ∃ x ∈ Icc 0 c.w, ∃ y ∈ Icc (-depth c) (c.w/2), edge c (along A d x) y = q}

theorem branch_segment (hd : Track.Sign d) (ha : valid c A) (hb : valid c (along A d c.w)) :
    Segment c A (along A d c.w) (span c) (region c A d) (branch c A d) := by
  have he := deep c
  have hw := c.pitch.1
  have hs : 0 < span c := by unfold span delay; linarith
  refine ⟨hs.le,?_,?_,⟨true,?_⟩,?_,?_⟩
  · have all := tile_rigid c A hd
    apply ((all .enter).union ((all .down).union ((all .up).union (all .exit)))).sub
    intro z hz
    obtain ⟨p,hp⟩ := assign hz
    simp only [mem_union]
    cases p <;> tauto
  · intro x hx
    have e : (x,(0:ℝ)) ∈ zone c .enter := ⟨⟨hx,le_rfl,hs.le⟩,sub_nonneg.mpr hx.2⟩
    simp [branch,match_tile e,tile,along]
  · intro x hx
    have e : (x,span c) ∈ zone c .exit :=
      ⟨⟨hx,hs.le,le_rfl⟩,by change delay c+c.w-x ≤ span c; unfold span; linarith [hx.1]⟩
    rw [branch,match_tile e]
    simp [tile,turn,span]
  · intro z hz
    obtain ⟨⟨xl,xr⟩,yl,yr⟩ := tile_bounds hz
    apply bounded
    · obtain ⟨l,r,a,b⟩ := ha
      obtain ⟨s,t,_⟩ := hb
      simp only [branch,edge,valid,along] at s t ⊢
      rcases hd with rfl|rfl <;> split_ands <;> linarith
    · change c.H ≤ top c+(swing c z).2
      unfold depth at yl; linarith
    · exact add_le_add_right yr _
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨l,r⟩ := hx
    obtain ⟨a,b⟩ := hy
    have h₁ : c.w-x ∈ Icc 0 c.w := ⟨by linarith,by linarith⟩
    rcases le_total (x+y) c.w with h|h
    · have h₂ : c.w-y ∈ Ico 0 (span c) := by
        unfold span delay; constructor <;> linarith
      have hz : (c.w-x,c.w-y) ∈ zone c .down := by
        refine ⟨⟨h₁,h₂.1,h₂.2.le⟩,?_⟩
        change c.w-(c.w-x) ≤ c.w-y ∧ c.w-y ≤ c.w+depth c
        constructor <;> linarith
      exact ⟨_,h₁,_,h₂,by simp [branch,match_tile hz,tile]⟩
    have h₂ : y+delay c ∈ Ico 0 (span c) := by
      unfold span delay; constructor <;> linarith
    have hz : (c.w-x,y+delay c) ∈ zone c .up := by
      refine ⟨⟨h₁,h₂.1,h₂.2.le⟩,?_⟩
      change c.w+depth c ≤ y+delay c ∧ y+delay c ≤ delay c+c.w-(c.w-x)
      unfold delay; constructor <;> linarith
    exact ⟨_,h₁,_,h₂,by simp [branch,match_tile hz,tile]⟩

/-- Conversion to the local units used in the visibility and seam lemmas. -/
def localInput (c : Scale) (z : Plane) : Plane :=
  ((z.2-c.w/2)/(c.w/16),(z.1-c.w/2)/(c.w/16))

def localRadius (c : Scale) := (depth c+c.w/2)/(c.w/16)

theorem radius (c : Scale) : 8 < localRadius c := by
  have hw := c.pitch.1
  unfold localRadius
  rw [lt_div_iff₀ (by positivity)]
  linarith [deep c]

theorem block_iff (p : Branch.Piece) {z : Plane} (hz : z ∈ rect c.w (span c)) :
    window c p z ↔ Branch.domain (localRadius c) p (localInput c z) := by
  obtain ⟨l,r⟩ := hz.1
  have hw := c.pitch.1
  cases p <;> simp only [window,Branch.domain,localInput,localRadius,delay] <;>
    field_simp <;> constructor <;> intro h <;> split_ands <;> linarith

theorem normalized (p : Branch.Piece) {z : Plane} (hz : z ∈ rect c.w (span c))
    (hp : Branch.domain (localRadius c) p (localInput c z)) :
    swing c z = (c.w/16) • Branch.act (localRadius c) p (localInput c z) := by
  rw [match_tile (p := p) (z := z) ⟨hz,(block_iff p hz).mpr hp⟩]
  have hw := c.pitch.1
  cases p <;> simp only [tile,Branch.act,localInput,localRadius,delay,Prod.smul_mk,
    smul_eq_mul,Prod.mk.injEq] <;> constructor <;> field_simp <;> ring

end
end Origamizer.Ribbon

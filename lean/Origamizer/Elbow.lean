import Origamizer.Spur

/-! Attachment of the horizontal strip by a diagonal turn. -/
namespace Origamizer.Ribbon
open Set Tower Stage
noncomputable section
variable {c : Scale} {B : Plane} {l : ℝ} {K : Set Space} {R : Plane → Space}

def origin (c : Scale) : Plane := (c.x0+c.w,0)
def shoulder (c : Scale) := top c + c.w
def overhead (c : Scale) (l : ℝ) := shoulder c + l + extra c - c.H
def feedStrip (c : Scale) (R : Plane → Space) (p : Plane) : Space :=
  if p.2 ≤ shoulder c then
    if p.2 ≤ top c ∨ p.2 ≤ top c+p.1 then place c p else place c (p.2-top c,top c+p.1)
  else R (p.1,p.2-shoulder c)

private theorem straight (c : Scale) (R : Plane → Space) {p : Plane}
    (hi : p.2 ≤ shoulder c) (h : p.2 ≤ top c ∨ p.2 ≤ top c+p.1) :
    feedStrip c R p = place c p := by simp [feedStrip,h,hi]

theorem initial (c : Scale) (R : Plane → Space) {p : Plane} (lo : p.2 ≤ top c) :
    feedStrip c R p = place c p :=
  straight c R (by unfold shoulder; linarith [c.pitch.1]) (Or.inl lo)

private theorem diagonal (c : Scale) (R : Plane → Space) {p : Plane}
    (l : 0 ≤ p.1) (hi : p.2 ≤ shoulder c) (h : top c+p.1 ≤ p.2) :
    feedStrip c R p = place c (p.2-top c,top c+p.1) := by
  rw [feedStrip,if_pos hi]
  split
  next low =>
    rw [show p.2-top c = p.1 by rcases low with a|a <;> linarith,
      show top c+p.1 = p.2 by rcases low with a|a <;> linarith]
  rfl

theorem attach (h : Segment c (origin c) B l K R) {p : Plane}
    (hx : p.1 ∈ Icc 0 c.w) (hi : shoulder c ≤ p.2) :
    feedStrip c R p = R (p.1,p.2-shoulder c) := by
  rcases hi.eq_or_lt with e|e
  · have lo : top c+p.1 ≤ p.2 := by rw [← e]; unfold shoulder; linarith [hx.2]
    rw [diagonal c R hx.1 e.ge lo,← e,sub_self,h.entry _ hx]
    simp [place,origin,edge,shoulder,Scale.x0]
    ring
  simp [feedStrip,not_le.mpr e]

private theorem elbow_rigid (h : Segment c (origin c) B l K R) :
    RigidOn (work c.w (finish c) (shoulder c+l)) (feedStrip c R) := by
  let low : Set Plane := {p | p.2 ≤ shoulder c ∧ (p.2 ≤ top c ∨ p.2 ≤ top c+p.1)}
  let middle : Set Plane := {p | 0 ≤ p.1 ∧ p.2 ≤ shoulder c ∧ top c+p.1 ≤ p.2}
  let upper : Set Plane := Icc 0 c.w ×ˢ Icc (shoulder c) (shoulder c+l)
  have first : RigidOn low (feedStrip c R) := by
    apply RigidOn.isometry
    · exact (isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le continuous_snd continuous_const).union
        (isClosed_le continuous_snd (by fun_prop)))
    intro x hx y hy
    rw [straight c R hx.1 hx.2,straight c R hy.1 hy.2,place_rigid]
  have second : RigidOn middle (feedStrip c R) := by
    apply RigidOn.isometry
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le (by fun_prop) continuous_snd))
    intro x hx y hy
    rw [diagonal c R hx.1 hx.2.1 hx.2.2,diagonal c R hy.1 hy.2.1 hy.2.2,place_rigid]
    simp only [dist2]; ring
  have third : RigidOn upper (feedStrip c R) := by
    refine h.pieces.pull (isClosed_Icc.prod isClosed_Icc)
      (fun x => (x.1,x.2-shoulder c)) (by fun_prop) ?_ ?_ ?_
    · intro x y; simp [dist2]
    · intro z hz
      exact ⟨hz.1,sub_nonneg.mpr hz.2.1,by dsimp; linarith [hz.2.2]⟩
    · exact fun _ hz => attach h hz.1 hz.2.1
  apply (first.union (second.union third)).sub
  intro p hp
  rcases hp with a|⟨l,r,e⟩
  · have lt := a.trans (levels c).2.2.2.1.le
    exact .inl ⟨by unfold shoulder; linarith [c.pitch.1],.inl lt⟩
  rcases le_total p.2 (shoulder c) with u|u
  · rcases le_total p.2 (top c+p.1) with v|v
    · exact .inl ⟨u,.inr v⟩
    · exact .inr (.inl ⟨l,u,v⟩)
  exact .inr (.inr ⟨⟨l,r⟩,u,e⟩)

theorem make_tip (h : Segment c (origin c) B l K R) (len : 0 < l)
    (lim : overhead c l ≤ c.M) : Tip c (overhead c l) (feedStrip c R) := by
  have ew : c.H+overhead c l-extra c = shoulder c+l := by unfold overhead; ring
  have hs : top c < shoulder c := by unfold shoulder; linarith [c.pitch.1]
  obtain ⟨a,b,d,e,_,_⟩ := levels c
  refine ⟨?_,fun p hp => initial c R hp,by unfold overhead; linarith,lim⟩
  rw [ew]
  refine ⟨elbow_rigid h,fun p hp => initial c R (hp.trans e.le),?_⟩
  intro p xl xr lo hi
  rcases le_total (shoulder c) p.2 with high|low
  · rw [attach h ⟨xl,xr⟩ high]
    exact h.safe _ ⟨⟨xl,xr⟩,sub_nonneg.mpr high,by dsimp; linarith⟩
  have head := c.headroom.2
  have hw := c.pitch.1
  have he : shoulder c = c.H+c.cap := by unfold shoulder top Scale.cap; ring
  rcases le_total p.2 (top c+p.1) with l'|r'
  · rw [straight c R low (Or.inr l')]
    exact ⟨by change c.H ≤ p.2; linarith,place_bound xl (by linarith)
      (by linarith) (low.trans_eq he)⟩
  rw [diagonal c R xl low r']
  unfold shoulder at low he
  refine ⟨?_,place_bound ?_ ?_ ?_ ?_⟩ <;> dsimp [place] <;> linarith

def elbowBand (c : Scale) : Set Space := {q |
  ∃ x ∈ Ioc 0 c.w, ∃ y ∈ Icc 0 x, place c (x,top c+y) = q}

theorem segment_reach (h : Segment c (origin c) B l K R) (len : 0 < l)
    {q : Space} (hit : q ∈ elbowBand c ∪ K) :
    Reach c (overhead c l) (feedStrip c R) q := by
  right; right
  have e := (levels c).2.2.2.1
  have eq : c.H+overhead c l-extra c = shoulder c+l := by unfold overhead; ring
  rw [eq]
  rcases hit with ⟨x,hx,y,hy,rfl⟩|hit
  · have u : top c+y ≤ shoulder c := by unfold shoulder; linarith [hy.2,hx.2]
    exact ⟨x,⟨hx.1.le,hx.2⟩,_,⟨by linarith [hy.1],by linarith⟩,
      straight c R u (Or.inr (by dsimp; linarith [hy.2]))⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := h.covers _ hit
  have hi : shoulder c ≤ shoulder c+y := by linarith [hy.1]
  refine ⟨x,hx,shoulder c+y,⟨by unfold shoulder at *; linarith [c.pitch.1],
    by linarith [hy.2]⟩,?_⟩
  rw [attach h hx hi]; simp

end
end Origamizer.Ribbon

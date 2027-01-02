import Origamizer.Tower

/-! It suffices to find lifts in the final thin strip. Lifts along the
ascending stem or in a long rectangle require no witness data. -/
namespace Origamizer.Tower
open Set
noncomputable section
variable {c : Scale} {m x y : ℝ} {f : ℝ → Plane} {F : Plane → Space}

theorem on_left (base : Track.Base c f) (tip : Tip c m F) (w : widthOK c)
    (hx : x ∈ Icc 0 c.W) (y : ℝ) :
    fold c f F (x,y) = upper c F (x,y) := by
  unfold fold
  split
  next h =>
    rw [(tip.upper w).fixed _ (h.trans (levels c).2.1.le)]
    exact congrArg (fun z => (z,y)) (base.fixed x hx)
  rfl

theorem through (base : Track.Base c f) (tip : Tip c m F) (w : widthOK c)
    (hx : x ∈ Icc 0 c.W) (hy : finish c ≤ y) :
    fold c f F (x,y+extra c) = F (Layers.pack (stages c.g) c.w x,y) := by
  have ww : Stage.width (stages c.g) c.w = c.W := Eq.symm w
  have go := Stage.forward (stages c.g) F c.pitch.1 hx.1 (hx.2.trans_eq w)
    (h := start c) (y := y) (by rw [ww]; exact hy)
  rw [ww] at go
  exact (on_left base tip w hx _).trans go

/-- A single affine lift on every interval of constant feed delay.
The switching heights are independent of the width coordinate. -/
theorem on_lead (base : Track.Base c f) (tip : Tip c m F) (w : widthOK c)
    (hx : x ∈ Icc 0 c.w) (hy : y ≤ finish c) :
    fold c f F (x,Stage.feed (stages c.g) c.w (start c) y) = Stage.place c (x,y) := by
  have ww : Stage.width (stages c.g) c.w = c.W := Eq.symm w
  have ht : x ∈ Icc 0 c.W :=
    ⟨hx.1,hx.2.trans ((Stage.width_pos _ c.pitch.1).trans_eq ww)⟩
  rw [on_left base tip w ht]
  exact Stage.lead (stages c.g) c.pitch.1 hx.1 hx.2
    (fun p hp => tip.strip.fixed p (by rw [ww] at hp; exact hp)) (by rw [ww]; exact hy)

theorem from_tip (base : Track.Base c f) (tip : Tip c m F) (w : widthOK c)
    (hx : x ∈ Icc 0 c.w) (hl : finish c ≤ y) (hr : y < c.H+m-extra c) :
    LiftAt c m (fold c f F) (F (x,y)) := by
  have ww : Stage.width (stages c.g) c.w = c.W := Eq.symm w
  have hw := c.pitch.1
  have lx : 0 < 2*c.w-x := by linarith [hx.2]
  have rx : 2*c.w-x ≤ 2*c.w := by linarith [hx.1]
  obtain ⟨a,b,d,_,_,e⟩ := levels c
  refine .lead lx rx (v := y+extra c) (by linarith) (by linarith) ?_
  have head := c.headroom.2
  rw [through base tip w ⟨lx.le,by linarith⟩ hl]
  have stage : ∃ k, stages c.g = k+1 := by
    unfold stages; exact ⟨25+exponent c.g*3,by omega⟩
  obtain ⟨k,hk⟩ := stage
  obtain ⟨l,he⟩ := Layers.outside k c.w x
  have hit := (Layers.full_fiber (k+1) (u := 2*c.w-x) hx.1 hx.2).mp (by simp [he])
  rw [hk,hit.2.2]

theorem stem (base : Track.Base c f) (tip : Tip c m F) (w : widthOK c)
    (hx : x ∈ Ioc 0 c.w) (l : c.H < y) (r : y ≤ top c) :
    LiftAt c m (fold c f F) (Stage.place c (x,y)) := by
  have x' : x ∈ Icc 0 c.w := ⟨hx.1.le,hx.2⟩
  rcases le_total y (finish c) with low|high
  · obtain ⟨lo,hi⟩ := Stage.feed_bounds (stages c.g) c.pitch.1 (start c) y
    have ww : Stage.width (stages c.g) c.w = c.W := Eq.symm w
    rw [ww] at hi
    have last := tip.length
    unfold extra at last
    exact .lead hx.1 (by linarith [hx.2,hx.1]) (l.trans_le lo)
      (by linarith) (on_lead base tip w x' low)
  rw [← tip.lead (x,y) r]
  exact from_tip base tip w x' high (by linarith [tip.length])

/-- Data entirely in target or strip coordinates, prior to packing.
An endpoint of the transverse coordinate is allowed. -/
def Reach (c : Scale) (m : ℝ) (F : Plane → Space) (q : Space) :=
  Track.low c q ∨
  (∃ x ∈ Ioc 0 c.w, ∃ y ∈ Ioc c.H (top c), Stage.place c (x,y) = q) ∨
  ∃ x ∈ Icc 0 c.w, ∃ y ∈ Ico (finish c) (c.H+m-extra c), F (x,y) = q

theorem lift (base : Track.Base c f) (tip : Tip c m F) (w : widthOK c)
    {q : Space} (hit : Reach c m F q) : LiftAt c m (fold c f F) q := by
  rcases hit with lo|⟨x,hx,y,hy,rfl⟩|⟨x,hx,y,hy,rfl⟩
  · exact base.low_lift tip.height (agrees _ _ _ _) lo
  · exact stem base tip w hx hy.1 hy.2
  exact from_tip base tip w hx hy.1 hy.2

theorem interior (base : Track.Base c f) (tip : Tip c m F) (w : widthOK c) :
    {q | Reach c m F q} ⊆ fold c f F '' c.retained m :=
  (LiftAt.cover tip.height tip.limit (fun _ h => lift base tip w h)).cover

end
end Origamizer.Tower

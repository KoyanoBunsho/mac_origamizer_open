import Origamizer.Reach

/-! A strip with a specified start and end in the horizontal plane.
Lengths include the return along each branch. The last cross section
is excluded from the points certified to have an interior lift. -/
namespace Origamizer.Ribbon
open Set Tower
noncomputable section
variable {c : Scale} {A B D : Plane} {l r : ℝ} {K Q : Set Space} {F G : Plane → Space}

def edge (c : Scale) (A : Plane) (x : ℝ) : Space := (A,top c+x)
def turn (c : Scale) (b : Bool) (x : ℝ) := if b then c.w-x else x

theorem turn_in (b : Bool) {x : ℝ} (hx : x ∈ Icc 0 c.w) :
    turn c b x ∈ Icc 0 c.w := by
  cases b
  · exact hx
  exact ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

theorem inverse (c : Scale) (b : Bool) (x : ℝ) :
    turn c b (turn c b x) = x := by cases b <;> simp [turn]

structure Segment (c : Scale) (A B : Plane) (l : ℝ) (K : Set Space)
    (F : Plane → Space) : Prop where
  len : 0 ≤ l
  pieces : RigidOn (rect c.w l) F
  entry : ∀ x ∈ Icc 0 c.w, F (x,0) = edge c A x
  exit : ∃ b, ∀ x ∈ Icc 0 c.w, F (x,l) = edge c B (turn c b x)
  safe : ∀ p ∈ rect c.w l, c.H ≤ (F p).2 ∧ c.envelope (F p)
  covers : ∀ q ∈ K, ∃ x ∈ Icc 0 c.w, ∃ y ∈ Ico 0 l, F (x,y) = q

def covered (c : Scale) (l : ℝ) (F : Plane → Space) : Set Space :=
  F '' (Icc 0 c.w ×ˢ Ico 0 l)

theorem lookup {q : Space} (h : q ∈ covered c l F) :
    ∃ x ∈ Icc 0 c.w, ∃ y ∈ Ico 0 l, F (x,y) = q := by
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := h
  exact ⟨x,hx.1,y,hx.2,rfl⟩

/-- The second segment uses the outgoing orientation of the first. -/
theorem Segment.append (a : Segment c A B l K F) (b : Segment c B D r Q G) :
    ∃ H, Segment c A D (l+r) (K ∪ Q) H := by
  obtain ⟨i,hi⟩ := a.exit
  obtain ⟨j,hj⟩ := b.exit
  let re := fun p : Plane => (turn c i p.1,p.2-l)
  let H := fun p : Plane => if p.2 ≤ l then F p else G (re p)
  have left : EqOn F H (rect c.w l) := fun x hx => (if_pos hx.2.2).symm
  have right : ∀ x ∈ Icc 0 c.w, ∀ y, l ≤ y → H (x,y) = G (turn c i x,y-l) := by
    intro x hx y hy
    rcases hy.eq_or_lt with e|e
    · subst y; simp [H,hi x hx,b.entry _ (turn_in i hx)]
    exact if_neg (not_le.mpr e)
  have both : ∀ p ∈ (Icc 0 c.w ×ˢ Icc l (l+r)), re p ∈ rect c.w r := by
    rintro ⟨x,y⟩ ⟨hx,hl,hr⟩
    dsimp at hl hr
    exact ⟨turn_in i hx,sub_nonneg.mpr hl,by dsimp [re]; linarith⟩
  have len := a.len
  have len' := b.len
  refine ⟨H,by linarith,?_,?_,?_,?_,?_⟩
  · have lcover := a.pieces.change (isClosed_Icc.prod isClosed_Icc) Subset.rfl left
    have rc : RigidOn (Icc 0 c.w ×ˢ Icc l (l+r)) H := by
      refine b.pieces.pull (isClosed_Icc.prod isClosed_Icc) re ?_ ?_ (fun _ hp => both _ hp) ?_
      · cases i <;> simp [re,turn] <;> constructor <;> fun_prop
      · intro x y
        cases i <;> simp [re,turn,dist2]
        ring
      · exact fun x hx => right x.1 hx.1 x.2 hx.2.1
    apply (lcover.union rc).sub
    intro x hx
    rcases le_total x.2 l with e|e
    · exact .inl ⟨hx.1,hx.2.1,e⟩
    · exact .inr ⟨hx.1,e,hx.2.2⟩
  · intro x hx
    exact (left (show (x,0) ∈ rect c.w l from ⟨hx,le_rfl,len⟩)).symm.trans (a.entry x hx)
  · refine ⟨xor i j,?_⟩
    intro x hx
    rw [right x hx _ (by linarith),add_sub_cancel_left,hj _ (turn_in i hx)]
    cases i <;> cases j <;> simp [turn]
  · rintro ⟨x,y⟩ ⟨hx,lo,hr⟩
    dsimp at lo hr
    rcases le_total y l with e|e
    · have hxy : (x,y) ∈ rect c.w l := ⟨hx,lo,e⟩
      rw [← left hxy]; exact a.safe _ hxy
    · rw [right x hx _ e]
      exact b.safe _ (both (x,y) ⟨hx,e,hr⟩)
  · rintro q (hq|hq)
    · obtain ⟨x,hx,y,hy,rfl⟩ := a.covers q hq
      exact ⟨x,hx,y,⟨hy.1,by linarith [hy.2]⟩,(left (show (x,y) ∈ rect c.w l from
        ⟨hx,hy.1,hy.2.le⟩)).symm⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := b.covers q hq
    have tp := turn_in i hx
    refine ⟨_,tp,l+y,⟨add_nonneg len hy.1,by linarith [hy.2]⟩,?_⟩
    rw [right _ tp _ (by linarith [hy.1]),inverse,add_sub_cancel_left]

def valid (c : Scale) (A : Plane) :=
  c.x0 ≤ A.1 ∧ A.1 ≤ 2*c.n ∧ -2*c.n ≤ A.2 ∧ A.2 ≤ 2*c.n

theorem bounded {p : Space} (xy : valid c p.1)
    (hl : c.H ≤ p.2) (hr : p.2 ≤ top c+c.w) : c.H ≤ p.2 ∧ c.envelope p := by
  unfold top at hr
  exact ⟨hl,xy.1,xy.2.1,xy.2.2.1,xy.2.2.2,c.positive.2.2.2.le.trans hl,
    by unfold Scale.cap; linarith⟩

def line (c : Scale) (A B : Plane) (l : ℝ) (p : Plane) :=
  edge c (Guide.leg A B l p.2) p.1

theorem line_segment (hl : 0 < l) (len : dist2 A B = l^2)
    (ha : valid c A) (hb : valid c B) :
    Segment c A B l (covered c l (line c A B l)) (line c A B l) := by
  refine ⟨hl.le,?_,?_,⟨false,?_⟩,?_,fun _ h => lookup h⟩
  · apply RigidOn.isometry (isClosed_Icc.prod isClosed_Icc)
    intro x _ y _
    have e : dist2 (Guide.leg A B l x.2) (Guide.leg A B l y.2) =
        ((x.2-y.2)/l)^2 * dist2 A B := by simp only [dist2,Guide.leg]; ring
    simp only [spaceSq,line,edge,e,len]
    unfold dist2
    field_simp
    ring
  · intro x _
    simp [line,Guide.leg,edge]
  · intro x _
    simp [line,Guide.leg,edge,turn,hl.ne']
  rintro ⟨x,y⟩ ⟨⟨xl,xr⟩,lo,hi⟩
  dsimp at xl xr lo hi
  have z := (levels c).1.trans ((levels c).2.1.trans
    ((levels c).2.2.1.trans (levels c).2.2.2.1))
  apply bounded
  · have hh : y/l ≤ 1 := (div_le_one hl).mpr hi
    have h₀ := div_nonneg lo hl.le
    obtain ⟨a,b,d,e⟩ := ha
    obtain ⟨f,g,h,i⟩ := hb
    simp only [line,edge,Guide.leg,valid]
    split_ands <;> nlinarith
  · change c.H ≤ top c+x
    linarith
  · change top c+x ≤ top c+c.w
    linarith

end
end Origamizer.Ribbon

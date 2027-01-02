import Origamizer.Tiles
import Origamizer.Small
import Origamizer.Lift

/-! One complete width halving as a map of the paper, including the
seams. The continued part is an arbitrary strip with a straight lead. -/
namespace Origamizer
open Set
noncomputable section
namespace Stage
open Piece
variable {a h t : ℝ} {F : Plane → Space} {c : Scale}

def place (c : Scale) (p : Plane) : Space := ((p.1-c.W-1/2,0),p.2)
def work (w h t : ℝ) : Set Plane :=
  {p | p.2 ≤ h ∨ (0 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 ≤ t)}

structure Strip (c : Scale) (w h t : ℝ) (F : Plane → Space) : Prop where
  rigid : RigidOn (work w h t) F
  fixed : ∀ p : Plane, p.2 ≤ h → F p = place c p
  high : ∀ p : Plane, 0 ≤ p.1 → p.1 ≤ w → h ≤ p.2 → p.2 ≤ t →
    c.H ≤ (F p).2 ∧ c.envelope (F p)

def localAt (a h : ℝ) (p : Plane) : Plane := (a-p.1,p.2-h-4*a)
def push (a h : ℝ) (i : Piece) (p : Plane) : Plane :=
  let z := act a i (localAt a h p)
  (a-z.1,h+z.2)

open Classical in
def step (a h : ℝ) (p : Plane) : Plane :=
  if has : ∃ i, domain a i (localAt a h p) then push a h has.choose p else p

theorem step_eq {p : Plane} {i : Piece} (e : domain a i (localAt a h p)) :
    step a h p = push a h i p := by
  have has : ∃ j, domain a j (localAt a h p) := ⟨i,e⟩
  rw [step,dif_pos has]
  unfold push
  rw [glue a has.choose i _ has.choose_spec e]

theorem push_rigid (a h : ℝ) (i : Piece) (x y : Plane) :
    dist2 (push a h i x) (push a h i y) = dist2 x y := by
  cases i <;> simp only [push,act,localAt,dist2] <;> ring

theorem start (ha : 0 < a) {p : Plane} (l : p.2 ≤ h) : step a h p = p := by
  unfold step
  split
  · rename_i has
    obtain ⟨u,v,b⟩ := has.choose_spec
    have lb : -4*a ≤ (localAt a h p).2 := by
      cases e : has.choose <;> rw [e] at b <;> simp only at b <;> linarith
    have e : domain a I (localAt a h p) := ⟨u,v,lb,by dsimp [localAt]; linarith⟩
    have he := glue a has.choose I _ has.choose_spec e
    unfold push
    rw [he]
    simp [act,localAt]
  · rfl

theorem bounds (ha : 0 < a) {p : Plane} {i : Piece}
    (e : domain a i (localAt a h p)) (cap : p.2 ≤ t+4*a) :
    let z := push a h i p
    0 ≤ z.1 ∧ z.1 ≤ 2*a ∧ h ≤ z.2 ∧ (z.2 ≤ h+2*a ∨ (z.1 ≤ a ∧ z.2 ≤ t)) := by
  cases i <;> simp only [push,localAt,domain,act] at e ⊢
  all_goals refine ⟨by linarith,by linarith,by linarith,?_⟩
  all_goals first | left; linarith | right; constructor <;> linarith

private def patch (a h t : ℝ) (i : Piece) : Set Plane :=
  {p | domain a i (localAt a h p) ∧ p.2 ≤ t+4*a}

private theorem closed_patch (a h t : ℝ) (i : Piece) : IsClosed (patch a h t i) := by
  cases i <;> simp only [patch,domain,localAt,setOf_and] <;>
    repeat' first | apply IsClosed.inter | exact isClosed_le (by fun_prop) (by fun_prop)

private theorem carry (top : Strip c a (h+3*a) t F) (ha : 0 < a) (i : Piece) :
    RigidOn (patch a h t i) (F ∘ step a h) := by
  apply top.rigid.pull (closed_patch a h t i) (push a h i) _ (push_rigid a h i)
  · intro p hp
    obtain ⟨l,_,_,lo|hi⟩ := bounds ha hp.1 hp.2
    · exact Or.inl (by linarith)
    exact Or.inr ⟨l,hi⟩
  · intro p hp
    exact congrArg F (step_eq hp.1)
  · cases i <;> unfold push act localAt <;> fun_prop

theorem place_rigid (c : Scale) (x y : Plane) :
    spaceSq (place c x) (place c y) = dist2 x y := by
  simp [spaceSq,dist2,place]

theorem place_bound {p : Plane} (l : 0 ≤ p.1) (r : p.1 ≤ c.W)
    (y : c.H ≤ p.2) (z : p.2 ≤ c.H+c.cap) : c.envelope (place c p) := by
  have := c.positive
  obtain ⟨hn,_,_,hh⟩ := this
  simp only [Scale.envelope,Scale.x0,place]
  split_ands <;> linarith

theorem widen (top : Strip c a (h+3*a) t F) (ha : 0 < a) (hw : 2*a ≤ c.W)
    (hl : c.H ≤ h) (hr : h+3*a ≤ c.H+c.cap) :
    Strip c (2*a) h (t+4*a) (F ∘ step a h) := by
  have eq : ∀ p : Plane, p.2 ≤ h → (F ∘ step a h) p = place c p := by
    intro p hp
    rw [Function.comp_apply,start ha hp,top.fixed _ (by linarith)]
  refine ⟨?_,eq,?_⟩
  · have lo : RigidOn {p : Plane | p.2 ≤ h} (F ∘ step a h) := by
      apply RigidOn.isometry (isClosed_le continuous_snd continuous_const)
      intro x hx y hy
      rw [eq x hx,eq y hy,place_rigid]
    have p := carry top ha
    apply (lo.union ((p I).union ((p R).union ((p O).union ((p J).union (p K)))))).sub
    intro x hx
    by_cases h₀ : x.2 ≤ h
    · exact .inl h₀
    obtain ⟨l,r,ht⟩ := Or.resolve_left hx h₀
    obtain ⟨i,e⟩ := cover (a := a) (x := a-x.1) (t := x.2-h-4*a)
      (by linarith) (by linarith) (by linarith)
    have hp : x ∈ patch a h t i := ⟨e,ht⟩
    right
    simp only [mem_union]
    cases i <;> tauto
  intro x xl xr yl yr
  obtain ⟨i,e⟩ := cover (a := a) (x := a-x.1) (t := x.2-h-4*a)
    (by linarith) (by linarith) (by linarith)
  have e' : domain a i (localAt a h x) := e
  rw [Function.comp_apply,step_eq e']
  obtain ⟨l,r,s,u⟩ := bounds ha e' yr
  rcases le_total (push a h i x).2 (h+3*a) with low|high
  · rw [top.fixed _ low]
    exact ⟨hl.trans s,place_bound l (r.trans hw) (hl.trans s) (low.trans hr)⟩
  obtain ⟨e₁,e₂⟩ := u.resolve_left (by linarith)
  exact top.high _ l e₁ high e₂

end Stage
end
end Origamizer

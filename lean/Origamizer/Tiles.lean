import Origamizer.Base

/-! Finite closed covers under restriction, gluing and rigid changes
of coordinates. No agreement off the stated domain is required. -/
namespace Origamizer
open Set
noncomputable section

def RigidOn (P : Set Plane) (F : Plane → Space) := Nonempty (RigidCover P F)

namespace RigidOn
variable {P Q S : Set Plane} {F G : Plane → Space}

theorem union (hp : RigidOn P F) (hq : RigidOn Q F) : RigidOn (P ∪ Q) F := by
  obtain ⟨l⟩ := hp
  obtain ⟨r⟩ := hq
  exact Track.union_cover l r Subset.rfl

theorem sub (hp : RigidOn P F) (s : Q ⊆ P) : RigidOn Q F := by
  obtain ⟨l⟩ := hp
  exact ⟨⟨l.size,l.piece,l.closed,fun _ hx => l.cover _ (s hx),l.rigid⟩⟩

theorem isometry (closed : IsClosed P)
    (h : ∀ x ∈ P, ∀ y ∈ P, spaceSq (F x) (F y) = dist2 x y) : RigidOn P F :=
  ⟨⟨1,fun _ => P,fun _ => closed,fun _ hx => ⟨0,hx⟩,fun _ => h⟩⟩

theorem pull (h : RigidOn P F) (closed : IsClosed Q)
    (g : Plane → Plane) (cont : Continuous g)
    (iso : ∀ x y, dist2 (g x) (g y) = dist2 x y)
    (maps : MapsTo g Q P) (agree : ∀ x ∈ Q, G x = F (g x)) : RigidOn Q G := by
  obtain ⟨a⟩ := h
  refine ⟨⟨a.size,fun i => Q ∩ g ⁻¹' a.piece i,
    fun i => closed.inter ((a.closed i).preimage cont),?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,e⟩ := a.cover _ (maps hx)
    exact ⟨i,hx,e⟩
  · intro i x hx y hy
    rw [agree x hx.1,agree y hy.1,a.rigid i _ hx.2 _ hy.2,iso]

theorem change (h : RigidOn P F) (closed : IsClosed Q)
    (sub : Q ⊆ P) (eq : EqOn F G Q) : RigidOn Q G :=
  h.pull closed id continuous_id (fun _ _ => rfl) sub (fun _ hx => (eq hx).symm)

end RigidOn
end
end Origamizer

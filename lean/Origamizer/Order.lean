import Origamizer.Links
import Origamizer.Lift
import Origamizer.Rigid

/-! At a contact, ranks are read in a common physical direction.
A material normal may be opposite to that direction. The link proof
quantifies over a family of arbitrary cardinality (including vertices). -/
namespace Origamizer
namespace Layers

structure Sheet where
  rank : ℕ
  aligned : Bool

def above (p q : Sheet) : Prop := if p.aligned then p.rank < q.rank else q.rank < p.rank

theorem same_normal {p q : Sheet} (he : p.aligned = q.aligned) (hr : p.rank ≠ q.rank) :
    above p q ↔ ¬above q p := by
  unfold above; rw [he]; split <;> omega

theorem opposite_normal {p q : Sheet} (he : p.aligned ≠ q.aligned) :
    above p q ↔ above q p := by
  unfold above; cases hp : p.aligned <;> cases hq : q.aligned <;> simp_all

theorem transitive {p q r : Sheet} (hu : p.rank ≠ q.rank) (hv : q.rank ≠ r.rank)
    (mid : above q p ↔ ¬above q r) : p.rank ≠ r.rank ∧ (above p r ↔ above p q) := by
  unfold above at *
  cases hp : p.aligned <;> cases hq : q.aligned <;> simp [hq] at mid ⊢ <;> omega

/-- New folds reverse material orientation, through layers reverse the
reading direction of the transverse circle. Either operation reverses
the order at exactly one of the two ports. -/
def slot (rev : Bool) (count rank : ℕ) := if rev then count-1-rank else rank

theorem paired_slots {k t : ℕ} (ht : t < 2^k) (rev : Bool) :
    slot rev (2^k) t + slot (!rev) (2^k) t + 1 = 2^k := by
  cases rev <;> simp [slot] <;> omega

/-- Same original point at a transverse endpoint. The two orderings
are for reading the sector from opposite sides. -/
def coincide (w : ℝ) (k : ℕ) (x : ℝ) (r : Bool) (a b : ℕ) : Prop :=
  source k w x (slot r (2^k) a) = source k w x (slot r (2^k) b)

def touch (w : ℝ) (k : ℕ) : End → Edges
  | .free => fun _ _ => False
  | .left => coincide w k 0 false
  | .right => coincide w k w false
  | .leftRev => coincide w k 0 true
  | .rightRev => coincide w k w true

theorem old_iff_touch {w : ℝ} (hw : 0 < w) (k : ℕ) (e : End) {a b : ℕ}
    (hab : a < b) (hb : b < 2^k) : old k e a b ↔ touch w k e a b := by
  have lo := pairing k hw le_rfl hw.le hab hb
  have hi := pairing k hw hw.le le_rfl hab hb
  have lt : 2^k-1-b < 2^k-1-a := by omega
  have max : 2^k-1-a < 2^k := by omega
  have lo' := pairing k hw le_rfl hw.le lt max
  have hi' := pairing k hw hw.le le_rfl lt max
  have he : b ≤ 2^k-1 := by omega
  simp only [hw.ne',hw.ne,false_and,or_false,true_and,false_or] at lo hi lo' hi'
  cases e with
  | free => rfl
  | left => exact lo.symm
  | right => exact hi.symm
  | leftRev =>
    simp only [old,touch,coincide,slot,he,true_and,if_true]
    rw [eq_comm]; exact lo'.symm
  | rightRev =>
    simp only [old,touch,coincide,slot,he,true_and,if_true]
    rw [eq_comm]; exact hi'.symm

/-- Physical matching data before we infer any chord pairings.
An old edge identifies a paper point. A continued layer has a single
material label t read from opposite sides at the two ends. -/
def geometry (w : ℝ) (k : ℕ) (E : Edges) (side : ℕ → End) (a b : Port) :=
  (a.block = b.block ∧ ¬ busy E a.block ∧ a.slot < b.slot ∧ b.slot < 2^k ∧
    touch w k (side a.block) a.slot b.slot) ∨
  (E a.block b.block ∧ ∃ t < 2^k, ∃ rev,
    a.slot = slot rev (2^k) t ∧ b.slot = slot (!rev) (2^k) t)

def Record (E : Edges) (k : ℕ) (side : ℕ → End) (F : Edges) :=
  ∃ (w : ℝ) (rank : ℕ → Port), 0 < w ∧
    (∀ a b, a < b → busy F a → busy F b → before (rank a) (rank b)) ∧
    ∀ a b, F a b → geometry w k E side (rank a) (rank b)

theorem Record.realizes {E F : Edges} {k : ℕ} {side : ℕ → End}
    (h : Record E k side F) : Realizes E k side F := by
  obtain ⟨w,rank,hw,hr,he⟩ := h
  refine ⟨rank,hr,?_⟩
  intro a b hab
  rcases he a b hab with ⟨same,hf,lt,hi,ht⟩|⟨pair,t,hb,rev,h₁,h₂⟩
  · exact Or.inl ⟨same,hf,(old_iff_touch hw k _ lt hi).mpr ht⟩
  · exact Or.inr ⟨pair,by rw [h₁,h₂]; exact paired_slots hb rev⟩

/-- The parameters for a single direction on a spherical link. The
identifier of each new crease is recovered from the two source domains.
The old width-end orientation can be different at every sector. -/
inductive Section : Edges → Prop where
  | stage {F : Edges} {a : ℝ} {p q : Stage.Piece} {u : Plane} {k : ℕ} {side : ℕ → End}
      (ha : 0 < a) (hp : Stage.domain a p u) (hq : Stage.domain a q u)
      (ho : Stage.index p < Stage.index q) (hne : Stage.act a p u ≠ (0,0))
      (embed : Record (link (Stage.index p) (Stage.index q)
        (stageLive a (Stage.act a p u))) k side F) : Section F
  | branch {F : Edges} {r : ℝ} {p q : Branch.Piece} {u : Plane} {k : ℕ}
      {live : ℕ → Prop} {side : ℕ → End} (hr : 8 < r)
      (hp : Branch.domain r p u) (hq : Branch.domain r q u)
      (ho : Branch.index p < Branch.index q)
      (embed : Record (link (Branch.index p) (Branch.index q) live) k side F) : Section F
  | turn {F : Edges} {k : ℕ} {live : ℕ → Prop} {side : ℕ → End}
      (embed : Record (link 0 1 live) k side F) : Section F
  | straight {F : Edges} {k : ℕ} {live : ℕ → Prop} {side : ℕ → End}
      (embed : Record (link 6 6 live) k side F) : Section F

theorem Section.safe {F : Edges} (h : Section F) : Safe F := by
  cases h with
  | stage ha hp hq ho hne embed =>
    exact clipped_link (stage_plan (Stage.seam_of_domain ha hp hq ho hne) _ _) embed.realizes
  | branch hr hp hq ho embed =>
    exact clipped_link (branch_plan (Branch.seam_of_domain hr hp hq ho) _ _ _) embed.realizes
  | turn embed => exact clipped_link (turn_plan _ _ _) embed.realizes
  | straight embed => exact clipped_link (straight_plan _ _ _) embed.realizes

/-- A change of the starting point of a circular list does not
affect nonalternation. The four possibilities are the four cyclic
rotations of the endpoint order. -/
def pair (F : Edges) (a b : ℕ) := F (min a b) (max a b)
def cyclic (a b c d : ℕ) :=
  (a<b ∧ b<c ∧ c<d) ∨ (b<c ∧ c<d ∧ d<a) ∨ (c<d ∧ d<a ∧ a<b) ∨ (d<a ∧ a<b ∧ b<c)

theorem Section.circular {F : Edges} (h : Section F) {a b c d : ℕ}
    (order : cyclic a b c d) (ac : pair F a c) (bd : pair F b d) : False := by
  unfold pair at *
  rcases order with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    first | exact h.safe ac bd (by omega) (by omega) (by omega)
          | exact h.safe bd ac (by omega) (by omega) (by omega)

end Layers
end Origamizer

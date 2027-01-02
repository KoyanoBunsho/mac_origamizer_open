import Origamizer.Creases
import Origamizer.Layers

/-! A link reads the positive ray in increasing layer order and the other
ray in decreasing order. Missing sectors can leave gaps between ranks.
Only a new crease and through layers cross between blocks. -/
namespace Origamizer.Layers
noncomputable section

/-- On two rays reserve six places each. Rank 5 can carry a backing sheet.
A through layer with rank t has opposite rank 11-t.
When there is no new fold, use the dummy pair (6,6). -/
def link (i j : ℕ) (live : ℕ → Prop) : Edges := fun a b =>
  (a=i ∧ b=j ∧ i<j) ∨
  (a<6 ∧ a+b=11 ∧ live a ∧ a ≠ i ∧ a ≠ j)

def gapFree (i j : ℕ) (live : ℕ → Prop) :=
  ∀ t, live t → t ≤ i ∨ j ≤ t

def busy (E : Edges) (i : ℕ) := ∃ j, E i j ∨ E j i

inductive End | free | left | right | leftRev | rightRev

def old (k : ℕ) : End → Edges
  | .free => fun _ _ => False
  | .left => inherited k
  | .right => newEdge k
  | .leftRev => fun x y => y ≤ 2^k-1 ∧ inherited k (2^k-1-y) (2^k-1-x)
  | .rightRev => fun x y => y ≤ 2^k-1 ∧ newEdge k (2^k-1-y) (2^k-1-x)

theorem old_safe (k : ℕ) (e : End) : Safe (old k e) := by
  cases e with
  | free => exact fun _ _ _ _ h => False.elim h
  | left => exact (width_edges k).1
  | right => exact (width_edges k).2
  | leftRev => exact reflection (width_edges k).1 _
  | rightRev => exact reflection (width_edges k).2 _

/-- Width ends contribute old pairings only. A block involved in a
through connection or a fresh fold has no width-end pair. -/
def ends (E : Edges) (k : ℕ) (side : ℕ → End) (t : ℕ) : Edges :=
  fun x y => ¬ busy E t ∧ old k (side t) x y

theorem link_plan {i j : ℕ} {live : ℕ → Prop} (hj : i=j ∨ j < 6) (h : gapFree i j live)
    (k : ℕ) (side : ℕ → End) :
    Plan (link i j live) (ends (link i j live) k side) := by
  constructor
  · intro a b ab
    unfold link at ab; omega
  · intro a b c d ab cd ac cb bd
    rcases ab with ⟨rfl,rfl,h1⟩|⟨_,_,hl,_,_⟩ <;>
      rcases cd with ⟨e,f,h2⟩|⟨_,_,hl',_,_⟩
    · omega
    · have := h c hl'; omega
    · have := h a hl; omega
    · omega
  · intro a b c d ab cd he
    unfold link at ab cd
    omega
  · intro t a b c d ab cd
    exact old_safe k (side t) ab.2 cd.2
  · intro t x y a b ht he
    constructor
    · rintro rfl; exact ht.1 ⟨_,Or.inl he⟩
    · rintro rfl; exact ht.1 ⟨_,Or.inr he⟩

def stageLive (a : ℝ) (z : Plane) (t : ℕ) : Prop :=
  ∃ p u, Stage.index p = t ∧ Stage.domain a p u ∧ Stage.act a p u = z

theorem stage_plan {a : ℝ} {z : Plane} {i j : ℕ} (h : Stage.seam a i j z)
    (k : ℕ) (side : ℕ → End) :
    Plan (link i j (stageLive a z)) (ends (link i j (stageLive a z)) k side) := by
  have := Stage.opposite h
  apply link_plan (by omega)
  rintro t ⟨p,u,rfl,hp,he⟩
  exact Stage.gap h hp he

theorem branch_plan {r : ℝ} {z : Plane} {i j : ℕ} (h : Branch.seam r i j z)
    (live : ℕ → Prop) (k : ℕ) (side : ℕ → End) :
    Plan (link i j live) (ends (link i j live) k side) := by
  have := Branch.adjacent h
  apply link_plan (by omega)
  intro t _; omega

theorem turn_plan (live : ℕ → Prop) (k : ℕ) (side : ℕ → End) :
    Plan (link 0 1 live) (ends (link 0 1 live) k side) := by
  apply link_plan (by decide)
  intro t _; omega

theorem straight_plan (live : ℕ → Prop) (k : ℕ) (side : ℕ → End) :
    Plan (link 6 6 live) (ends (link 6 6 live) k side) := by
  apply link_plan (by decide)
  intro t _; omega

/-- Any number of restrictions, including clipping by the pentagon,
are encoded by assigning each surviving occurrence its *old* port. -/
def Realizes (E : Edges) (k : ℕ) (side : ℕ → End) (F : Edges) :=
  ∃ rank : ℕ → Port, (∀ a b, a < b → busy F a → busy F b → before (rank a) (rank b)) ∧
    ∀ a b, F a b → expanded (2^k) E (ends E k side) (rank a) (rank b)

theorem clipped_link {E F : Edges} {k : ℕ} {side : ℕ → End}
    (h : Plan E (ends E k side)) (hf : Realizes E k side F) : Safe F := by
  obtain ⟨rank,hr,hh⟩ := hf
  intro a b c d ab cd ac cb bd
  have ha : busy F a := ⟨_,Or.inl ab⟩
  have hb : busy F b := ⟨_,Or.inr ab⟩
  have hc : busy F c := ⟨_,Or.inl cd⟩
  have hd : busy F d := ⟨_,Or.inr cd⟩
  exact packet h (hh _ _ ab) (hh _ _ cd) (hr _ _ ac ha hc) (hr _ _ cb hc hb) (hr _ _ bd hb hd)

end
end Origamizer.Layers

import Origamizer.Grid

/-! The order around a transverse circle is linearized at a cut. Every
chord is recorded from its earlier to its later endpoint. Interleaving
does not depend on the cut. No bound on packet size enters these proofs. -/
namespace Origamizer.Layers

abbrev Edges := ℕ → ℕ → Prop
def Safe (E : Edges) : Prop :=
  ∀ ⦃a b c d⦄, E a b → E c d → a < c → c < b → b < d → False

/-- Each old layer boundary has partners internal to its own packet.
Each new crease connects two entire packets with reversed slot order. -/
structure Plan (outer : Edges) (inner : ℕ → Edges) : Prop where
  ordered : ∀ ⦃a b⦄, outer a b → a < b
  noncrossing : Safe outer
  matching : ∀ ⦃a b c d⦄, outer a b → outer c d →
    a = c ∨ a = d ∨ b = c ∨ b = d → a = c ∧ b = d
  old : ∀ i, Safe (inner i)
  separate : ∀ ⦃i x y a b⦄, inner i x y → outer a b → i ≠ a ∧ i ≠ b

structure Port where
  block : ℕ
  slot : ℕ

def before (a b : Port) := a.block < b.block ∨ a.block = b.block ∧ a.slot < b.slot

def expanded (r : ℕ) (outer : Edges) (inner : ℕ → Edges) (x y : Port) : Prop :=
  (x.block = y.block ∧ inner x.block x.slot y.slot) ∨
  (outer x.block y.block ∧ x.slot + y.slot + 1 = r)

/-- Nonalternation survives arbitrary packet substitution, including old
edge folds coincident in space with new creases of other packets. -/
theorem packet {outer : Edges} {inner : ℕ → Edges} (h : Plan outer inner)
    {r : ℕ} {a b c d : Port}
    (ab : expanded r outer inner a b) (cd : expanded r outer inner c d)
    (ac : before a c) (cb : before c b) (bd : before b d) : False := by
  unfold before at *
  rcases ab with ⟨ab,h1⟩|⟨ab,h1⟩ <;> rcases cd with ⟨cd,h2⟩|⟨cd,h2⟩
  · have he : c.block = a.block := by omega
    rw [he] at h2
    exact h.old _ h1 h2 (by omega) (by omega) (by omega)
  · have := h.separate h1 cd; omega
  · have := h.separate h2 ab; omega
  · by_cases he : a.block = c.block ∨ a.block = d.block ∨
        b.block = c.block ∨ b.block = d.block
    · have := h.matching ab cd he
      omega
    exact h.noncrossing ab cd (by omega) (by omega) (by omega)

/-- Reversal in a flat reflection does not change the crossing test. -/
theorem reflection {E : Edges} (h : Safe E) (last : ℕ) :
    Safe (fun a b => b ≤ last ∧ E (last-b) (last-a)) := by
  intro a b c d ab cd ac cb bd
  exact h cd.2 ab.2 (by omega) (by omega) (by omega)

/-- An arbitrary subsequence of layers is represented by an increasing
embedding of its ranks in the old ranks. A new free end contributes no edge. -/
theorem restrict {E F : Edges} (h : Safe E) (rank : ℕ → ℕ)
    (inc : StrictMono rank) (keep : ∀ ⦃i j⦄, F i j → E (rank i) (rank j)) :
    Safe F := by
  intro a b c d ab cd ac cb bd
  exact h (keep ab) (keep cd) (inc ac) (inc cb) (inc bd)

/-- A fresh half fold connects mirrored ranks. The other edge of the
packet inherits both former boundary matchings in disjoint intervals. -/
def newEdge : ℕ → Edges
  | 0 => fun _ _ => False
  | j+1 => fun a b => a < 2^j ∧ a+b+1 = 2^(j+1)

def inherited : ℕ → Edges
  | 0 => fun _ _ => False
  | j+1 => fun a b =>
      (b < 2^j ∧ inherited j a b) ∨
      (2^j ≤ a ∧ b < 2^(j+1) ∧ newEdge j (2^(j+1)-1-b) (2^(j+1)-1-a))

theorem width_edges (j : ℕ) : Safe (inherited j) ∧ Safe (newEdge j) := by
  induction j with
  | zero =>
    simp [Safe, inherited, newEdge]
  | succ j ih =>
    constructor
    · intro a b c d ab cd ac cb bd
      rw [inherited] at ab cd
      rcases ab with ab|ab <;> rcases cd with cd|cd
      · exact ih.1 ab.2 cd.2 ac cb bd
      · omega
      · omega
      · exact ih.2 cd.2.2 ab.2.2 (by omega) (by omega) (by omega)
    · intro a b c d ab cd ac cb bd
      rw [newEdge] at ab cd
      omega

noncomputable section

/-- The parameter is the *output* width. At the previous stage it was 2w. -/
def layers : ℕ → ℝ → ℝ → List ℝ
  | 0, _, x => [x]
  | j+1, w, x => layers j (2*w) x ++ (layers j (2*w) (2*w-x)).reverse

theorem count (j : ℕ) (w x : ℝ) : (layers j w x).length = 2^j := by
  induction j generalizing w x with
  | zero => simp [layers]
  | succ j ih => simp [layers, ih, pow_succ, mul_two]

theorem front (j : ℕ) (w x : ℝ) : ∃ l, layers j w x = x :: l := by
  induction j generalizing w x with
  | zero => exact ⟨[],rfl⟩
  | succ j ih =>
    obtain ⟨l,hl⟩ := ih (2*w) x
    rw [layers, hl]
    exact ⟨_,rfl⟩

theorem outside (j : ℕ) (w x : ℝ) :
    ∃ l, layers (j+1) w x = x :: (l ++ [2*w-x]) := by
  obtain ⟨l,hl⟩ := front j (2*w) x
  obtain ⟨r,hr⟩ := front j (2*w) (2*w-x)
  refine ⟨l ++ r.reverse, ?_⟩
  rw [layers, hl, hr, List.reverse_cons, List.cons_append, List.append_assoc]

theorem clipped (j : ℕ) {w x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ w)
    (keep : ℝ → Bool) (left : ∀ u, 0 ≤ u → u ≤ 2*w → keep u = true) :
    ∃ l, (layers (j+1) w x).filter keep = x :: (l ++ [2*w-x]) := by
  obtain ⟨l,hl⟩ := outside j w x
  refine ⟨l.filter keep, ?_⟩
  simp [hl, List.filter_append, left x hx (by linarith), left (2*w-x) (by linarith) (by linarith)]

end
end Origamizer.Layers

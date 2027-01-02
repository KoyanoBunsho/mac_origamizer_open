import Origamizer.Small

/-! Synchronized parametrizations. A wave consists of a linear descent,
a bottom arc, a linear ascent and a high arc. Horizontal coordinates and
the number of corners of either arc may be unrelated. -/
namespace Origamizer
noncomputable section

namespace Scale
variable {c : Scale} {a b d x y z : Space}

def Matched (c : Scale) (p : Path a b) (q : Path x y) :=
  ∀ t, (p t).2 = (q t).2 ∨ c.H ≤ (p t).2 ∧ c.H ≤ (q t).2

theorem Matched.join {p : Path a b} {p' : Path b d} {q : Path x y} {q' : Path y z}
    (h : c.Matched p q) (h' : c.Matched p' q') :
    c.Matched (p.trans p') (q.trans q') := by
  intro t
  rw [Path.trans_apply, Path.trans_apply]
  split
  · exact h _
  · exact h' _

inductive Wave (c : Scale) {a d : Space} : Path a d → Prop where
  | mk {b e f : Space} (down : Path a b) (bottom : Path b e)
      (up : Path e f) (high : Path f d)
      (hd : ∀ t, (down t).2 = c.H*(1-t.val))
      (hb : ∀ t, (bottom t).2 = 0)
      (hu : ∀ t, (up t).2 = c.H*t.val)
      (ht : ∀ t, c.H ≤ (high t).2) :
      Wave c (((down.trans bottom).trans up).trans high)

theorem Wave.matched {p : Path a b} {q : Path x y} (hp : c.Wave p) (hq : c.Wave q) :
    c.Matched p q := by
  cases hp with
  | mk _ _ _ _ hd hb hu ht =>
    cases hq with
    | mk _ _ _ _ hd' hb' hu' ht' =>
      refine Matched.join (Matched.join (Matched.join ?_ ?_) ?_) ?_
      · exact fun t => Or.inl ((hd t).trans (hd' t).symm)
      · exact fun t => Or.inl ((hb t).trans (hb' t).symm)
      · exact fun t => Or.inl ((hu t).trans (hu' t).symm)
      · exact fun t => Or.inr ⟨ht t,ht' t⟩

inductive Waves (c : Scale) : {a b : Space} → ℕ → Path a b → Prop where
  | one {a b : Space} {p : Path a b} (h : c.Wave p) : Waves c 1 p
  | more {a b d : Space} {p : Path a b} {q : Path b d} {k : ℕ}
      (hp : c.Wave p) (hq : Waves c (k+1) q) : Waves c (k+2) (p.trans q)

theorem Waves.matched {k : ℕ} {p : Path a b} {q : Path x y}
    (hp : c.Waves k p) (hq : c.Waves k q) : c.Matched p q := by
  induction hp generalizing x y with
  | one h => cases hq with | one h' => exact h.matched h'
  | more h _ ih =>
    cases hq with
    | more h' ht' => exact (h.matched h').join (ih ht')

/-- An explicit common upper bound below epsilon, not just a pointwise
strict inequality. The paths represent the already parametrized loops. -/
theorem loop_bound {k : ℕ} {p : Path a a} {q : Path x x}
    (hp : c.Waves k p) (hq : c.Waves k q)
    (sp : ∀ t, c.envelope (p t)) (sq : ∀ t, c.envelope (q t)) :
    ∃ r, 0 < r ∧ r < c.eps ∧ ∀ t, spaceSq (p t) (q t) ≤ r^2 := by
  refine ⟨c.eps-c.W,c.tolerance.2.1,sub_lt_self _ c.positive.2.1,?_⟩
  exact fun t => (c.distance (sp t) (sq t) (hp.matched hq t)).le

end Scale
end
end Origamizer

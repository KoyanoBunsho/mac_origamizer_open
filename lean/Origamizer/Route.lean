import Origamizer.Grid

namespace Origamizer
noncomputable section

/-- Squared horizontal distance from (-1/2,0), multiplied by four. -/
def startSq (a : Site) : ℤ := (2*a.1+1)^2 + (2*a.2)^2

theorem start_sep (a : Site)
    (h : 0 ≤ a.1 ∨ a = leaf) :
    1 ≤ startSq a ∧ (a = s ∨ 5 ≤ startSq a) := by
  rcases h with h|rfl
  · unfold startSq
    have : 0 ≤ a.1^2 := sq_nonneg _
    constructor
    · nlinarith [sq_nonneg a.2]
    by_cases hx : a.1 = 0
    · by_cases hy : a.2 = 0
      · exact Or.inl (Prod.ext hx hy)
      · right
        rcases lt_or_gt_of_ne hy with h'|h'
        · nlinarith [show a.2 ≤ -1 by omega]
        · nlinarith [show a.2 ≥ 1 by omega]
    · right
      nlinarith [show 1 ≤ a.1 by omega, sq_nonneg a.2]
  · norm_num [startSq,leaf]

theorem step_sep (x y : Site) (hne : x ≠ y) :
    1 ≤ sq x y ∧ (adj x y ∨ 2 ≤ sq x y) := by
  have hp : 0 < sq x y := by
    by_contra! h
    unfold sq at h
    apply hne
    exact Prod.ext (by nlinarith [sq_nonneg (x.2 - y.2)]) (by nlinarith [sq_nonneg (x.1 - y.1)])
  unfold adj
  omega

/-- One bad edge already contributes the entire slack. -/
theorem route (u : Site → ℝ) (cap : ℝ) (x : Site) (xs : List Site)
    (hn : (x :: xs).Nodup)
    (ho : (x :: xs).Pairwise (fun a b => u a ≤ u b))
    (hd : ∀ a ∈ x :: xs, ∀ b ∈ x :: xs, (sq a b : ℝ) ≤ (u a - u b)^2)
    (hu : ∀ a ∈ x :: xs, u a < cap) :
    u x + xs.length < cap ∧
      ((x :: xs).IsChain adj ∨ u x + xs.length + 2/5 < cap) := by
  induction xs generalizing x with
  | nil => simp [hu x (by simp)]
  | cons y ys ih =>
    have hne : x ≠ y := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
    obtain ⟨hy,hchain⟩ := ih y (List.nodup_cons.mp hn).2 (List.pairwise_cons.mp ho).2
      (fun a ha b hb => hd _ (.tail _ ha) _ (.tail _ hb)) (fun a ha => hu _ (.tail _ ha))
    have hxy : u x ≤ u y := (List.pairwise_cons.mp ho).1 y (.head _)
    have hs := hd x (.head _) y (by simp)
    obtain ⟨h1, h2⟩ := step_sep x y hne
    have h1' : (1 : ℝ) ≤ sq x y := by exact_mod_cast h1
    have hstep : u x + 1 ≤ u y := by nlinarith
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨by linarith, ?_⟩
    rcases h2 with hab|h2
    · rcases hchain with hpath|hgap
      · exact Or.inl (List.isChain_cons_cons.mpr ⟨hab,hpath⟩)
      · right; linarith
    · have h2' : (2 : ℝ) ≤ sq x y := by exact_mod_cast h2
      have : u x + 7/5 ≤ u y := by nlinarith
      right; linarith

namespace Grid
/-- u gives the horizontal coordinates on one transverse section, relative to
the right side of the reference rectangle. No visiting order is assumed. -/
theorem width (g : Grid) (hno : ¬ g.HC) (u : Site → ℝ)
    (hn : ∀ a ∈ g.sites, 0 ≤ u a)
    (hs : ∀ a ∈ g.sites, (startSq a : ℝ) ≤ 4*(u a)^2)
    (hd : ∀ a ∈ g.sites, ∀ b ∈ g.sites, (sq a b : ℝ) ≤ (u a - u b)^2) :
    ∃ a ∈ g.sites, (g.sites.length : ℝ) - 1/10 ≤ u a := by
  by_contra! hu
  classical
  let cmp := fun (a b : Site) => decide (u a ≤ u b)
  have hp := List.mergeSort_perm g.sites cmp
  have ho := List.pairwise_mergeSort (le := cmp)
    (by intro a b c; simp [cmp]; exact le_trans)
    (by intro a b; simp [cmp]; exact le_total _ _) g.sites
  simp only [cmp,decide_eq_true_eq] at ho
  change (g.sites.mergeSort cmp).Pairwise (fun a b => u a ≤ u b) at ho
  generalize g.sites.mergeSort cmp = l at hp ho
  have hlen := hp.length_eq
  cases l with
  | nil => have := g.n_ge; simp at hlen; omega
  | cons x xs =>
    have hx := hp.mem_iff.mp (List.mem_cons_self (a := x) (l := xs))
    have he : 0 ≤ x.1 ∨ x = leaf := by
      simp [sites] at hx
      rcases hx with h|h|h
      · simp [h,s]
      · have := g.normalized x h
        left; omega
      · exact Or.inr h
    obtain ⟨hmin,hgap⟩ := start_sep x he
    have hsq := hs x hx
    have hpos := hn x hx
    have hmin' : (1 : ℝ) ≤ startSq x := by exact_mod_cast hmin
    have hhalf : 1/2 ≤ u x := by nlinarith
    obtain ⟨hlo,hbad⟩ := route u ((g.sites.length : ℝ) - 1/10) x xs
      (hp.nodup_iff.mpr g.nodup) ho
      (fun a ha b hb => hd a (hp.mem_iff.mp ha) b (hp.mem_iff.mp hb))
      (fun a ha => hu a (hp.mem_iff.mp ha))
    have hl : (g.sites.length : ℝ) = xs.length + 1 := by rw [← hlen]; simp
    rcases hgap with rfl|h5
    · rcases hbad with hpath|hbad
      · exact hno (g.hp_to_hc ⟨xs,hp,hpath⟩)
      · linarith
    · have h5' : (5 : ℝ) ≤ startSq x := by exact_mod_cast h5
      have : 1 ≤ u x := by nlinarith
      linarith

end Grid
end
end Origamizer

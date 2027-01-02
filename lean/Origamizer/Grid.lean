import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Normalized induced grid, forced edge, and the open tour length gap. -/
namespace Origamizer
abbrev Site := ℤ × ℤ
def s : Site := (0,0)
def t : Site := (0,1)
def leaf : Site := (-1,1)

def sq (a b : Site) : ℤ := (a.1 - b.1)^2 + (a.2 - b.2)^2
def adj (a b : Site) : Prop := sq a b = 1

theorem adj_symm {a b : Site} (h : adj a b) : adj b a := by
  unfold adj sq at *
  linarith

structure Grid where
  rest : List Site
  size : 3 ≤ rest.length
  distinct : (s :: rest).Nodup
  normalized : ∀ q ∈ rest, 0 < q.1 ∨ (q.1 = 0 ∧ 0 < q.2)

namespace Grid
variable (g : Grid)

def sites := s :: (g.rest ++ [leaf])

def HC := ∃ xs : List Site, xs.Perm g.rest ∧ ((s :: xs) ++ [s]).IsChain adj

def HP := ∃ xs : List Site, (s :: xs).Perm g.sites ∧ (s :: xs).IsChain adj

theorem nodup : g.sites.Nodup := by
  change ((s :: g.rest) ++ [leaf]).Nodup
  refine List.nodup_append.mpr ⟨g.distinct, by simp, ?_⟩
  intro x hx y hy
  simp only [List.mem_singleton] at hy
  subst y
  rcases List.mem_cons.mp hx with rfl|hx
  · decide +revert
  have := g.normalized x hx
  intro h
  rw [h] at this
  norm_num [leaf] at this

theorem n_ge : 5 ≤ g.sites.length := by
  simp only [sites, List.length_cons, List.length_append, List.length_nil]
  have := g.size
  omega

private theorem end_s {a : Site} (ha : a ∈ g.rest) (h : adj s a) :
    a = t ∨ a = (1,0) := by
  obtain ⟨x,y⟩ := a
  have hl := g.normalized (x,y) ha
  norm_num [adj,sq,s] at h
  simp only [Prod.mk.injEq, t] at *
  have hx : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hy : y ≤ 1 := by nlinarith [sq_nonneg x]
  by_cases hz : x = 0
  · have : 0 < y := by omega
    omega
  have : x = 1 := by omega
  subst x
  right
  exact ⟨rfl, by nlinarith⟩

private theorem end_leaf {a : Site} (ha : a ∈ g.sites) (h : adj a leaf) : a = t := by
  have h0 : 0 ≤ a.1 ∨ a = leaf := by
    simp [sites] at ha
    rcases ha with h'|h'|h'
    · simp [h', s]
    · have := g.normalized a h'
      left; omega
    · exact Or.inr h'
  rcases h0 with h0|rfl
  · apply Prod.ext
    · change a.1 = 0
      norm_num [adj, sq, leaf] at h
      nlinarith [sq_nonneg (a.2 - 1)]
    · change a.2 = 1
      norm_num [adj, sq, leaf] at h
      nlinarith [sq_nonneg a.1]
  · norm_num [adj, sq] at h

private theorem extend {xs : List Site} (hp : xs.Perm g.rest)
    (hc : (s :: xs).IsChain adj) (he : (s :: xs).getLast? = some t) : g.HP := by
  refine ⟨xs ++ [leaf], List.Perm.cons s (hp.append_right _), ?_⟩
  change ((s :: xs) ++ [leaf]).IsChain adj
  rw [List.isChain_append, he]
  exact ⟨hc, by simp, by simp; norm_num [adj,sq,t,leaf]⟩

theorem hc_to_hp : g.HC → g.HP := by
  rintro ⟨xs,hp,hcycle⟩
  have hlen := hp.length_eq
  have hs := g.size
  cases xs with
  | nil => simp at hlen; omega
  | cons a ys =>
    have hne : ys ≠ [] := by intro he; simp [he] at hlen; omega
    obtain ⟨ys',hy⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hne)
    generalize ys.getLast hne = b at hy
    subst ys
    have ha : a ∈ g.rest := hp.mem_iff.mp (by simp)
    have hb : b ∈ g.rest := hp.mem_iff.mp (by simp)
    have hab : a ≠ b := by
      have hd := hp.nodup_iff.mpr (List.nodup_cons.mp g.distinct).2
      simp at hd
      exact hd.1.2
    rw [List.isChain_append] at hcycle
    have hadj := (List.isChain_cons_cons.mp hcycle.1).1
    have hbadj : adj b s := by
      exact hcycle.2.2 b (List.getLast?_eq_some_iff.mpr ⟨s :: a :: ys', rfl⟩) s rfl
    by_cases he : b = t
    · apply g.extend hp hcycle.1
      change ((s :: a :: ys') ++ [b]).getLast? = some t
      exact List.getLast?_eq_some_iff.mpr ⟨_, by rw [he]⟩
    have hat : a = t := by
      have hb' := (g.end_s hb (adj_symm hbadj)).resolve_left he
      exact (g.end_s ha hadj).resolve_right (fun h => hab (h.trans hb'.symm))
    have hrev : ((s :: a :: (ys' ++ [b]) ++ [s]).reverse).IsChain adj := by
      rw [List.isChain_reverse]
      exact (List.isChain_append.mpr hcycle).imp (fun _ _ h => adj_symm h)
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append] at hrev
    apply g.extend ((List.reverse_perm _).trans hp)
    · simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] using (List.isChain_append.mp hrev).1
    · rw [List.reverse_cons]
      change ((s :: (ys' ++ [b]).reverse) ++ [a]).getLast? = some t
      exact List.getLast?_eq_some_iff.mpr ⟨_, by rw [hat]⟩

theorem hp_to_hc : g.HP → g.HC := by
  rintro ⟨xs,hp,hc⟩
  have hl : leaf ∈ xs := hp.cons_inv.mem_iff.mpr (by simp)
  obtain ⟨ys,zs,rfl⟩ := List.append_of_mem hl
  let l := s :: ys
  have hlne : l ≠ [] := by simp [l]
  let a := l.getLast hlne
  have ha : a ∈ l := List.getLast_mem hlne
  have hm : a ∈ g.sites := hp.mem_iff.mp (List.mem_append_left _ ha)
  change (l ++ leaf :: zs).IsChain adj at hc
  obtain ⟨hc',hrem,ha'⟩ := List.isChain_append.mp hc
  have he : a = t := g.end_leaf hm (ha' a (List.getLast?_eq_some_getLast hlne) leaf rfl)
  cases zs with
  | cons b zs =>
    have hd := hp.nodup_iff.mpr g.nodup
    have hb := g.end_leaf (a := b) (hp.mem_iff.mp (by simp)) (adj_symm (List.isChain_cons_cons.mp hrem).1)
    exact False.elim ((List.nodup_append.mp (show (l ++ leaf :: b :: zs).Nodup from hd)).2.2
      a ha b (by simp) (he.trans hb.symm))
  | nil =>
    have hperm : ys.Perm g.rest := by
      have : (ys ++ [leaf]).Perm (g.rest ++ [leaf]) := hp.cons_inv
      exact (List.perm_append_comm.trans (this.trans List.perm_append_comm)).cons_inv
    refine ⟨ys,hperm,List.isChain_append.mpr ⟨hc',by simp,?_⟩⟩
    rw [List.getLast?_eq_some_getLast hlne]
    change ∀ x ∈ some a, ∀ y ∈ ([s] : List Site).head?, adj x y
    simp [he,adj,sq,s,t]
end Grid
end Origamizer

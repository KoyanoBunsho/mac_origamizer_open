import Origamizer.Incidence

/-! Separation in the plane. A direct component argument for this
polygon avoids assuming any version of the Jordan curve theorem. -/
namespace Origamizer.Contour
open Set
noncomputable section
variable {c : Scale} {m u v : ℝ}

theorem misses (l : c.U ≤ m) (h : m ≤ c.M) :
    c.retained m ⊆ (range (loop c m))ᶜ := by
  rintro ⟨u,v⟩ p
  have hw := c.positive.2.1
  exact avoids_walk l h p _ 0 (by simp) (add_pos hw c.boundsD.1)
    (by unfold Scale.left; simp; linarith) (.inl rfl)

theorem closed_slot (p : (u,v) ∈ closure (c.retained m)) (j : Fin c.g.sites.length) :
    c.H ≤ v ∨ u ≤ c.left j.val ∨ c.right j.val ≤ u := by
  let S := {q : Plane | c.H ≤ q.2} ∪
    ({q : Plane | q.1 ≤ c.left j.val} ∪ {q : Plane | c.right j.val ≤ q.1})
  have closed : IsClosed S := (isClosed_le continuous_const continuous_snd).union
    ((isClosed_le continuous_fst continuous_const).union (isClosed_le continuous_const continuous_fst))
  refine closure_minimal (s := c.retained m) ?_ closed p
  intro q h
  exact h.2.2.2.2.2.imp le_of_lt (fun clear => (clear j).imp le_of_lt le_of_lt)

theorem frontier_low (l : c.U ≤ m) (paper : (u,v) ∈ c.paper m)
    (p : (u,v) ∉ c.retained m)
    (slots : ∀ j : Fin c.g.sites.length, c.H ≤ v ∨ u ≤ c.left j.val ∨ c.right j.val ≤ u)
    (lo : v ≤ c.H) : border c 0 0 u v := by
  have hh := c.positive.2.2.2
  obtain ⟨⟨⟨a,b⟩,d,e⟩,_⟩ := paper
  dsimp at a b d e
  refine ⟨d,lo,?_⟩
  rcases a.eq_or_lt with r|r
  · exact .inl r.symm
  right
  rcases b.eq_or_lt with s|s
  · exact .inl s
  right
  rcases d.eq_or_lt with g|g
  · exact .inl ⟨g.symm,a,b,fun j => (slots j).resolve_left (by linarith)⟩
  have no : ¬ c.clear u := by
    intro clear
    exact p (c.full_height l r s g (by linarith) (.inr clear))
  unfold Scale.clear at no
  push Not at no
  obtain ⟨i,left,right⟩ := no
  exact .inr ⟨i,Nat.zero_le _,left,right,by have := slots i; grind⟩

theorem frontier_high (l : c.U ≤ m) (h : m ≤ c.M)
    (paper : (u,v) ∈ c.paper m) (p : (u,v) ∉ c.retained m) (high : c.H < v) :
    (u,v) ∈ range (rim c m) := by
  obtain ⟨⟨⟨a,b⟩,d,e⟩,f⟩ := paper
  dsimp at a b d e
  change v ≤ cut c u at f
  have dv := c.positive.2.2.2.trans high
  obtain ⟨_,_,_,_,k,r⟩ := corners l h
  have hw := c.positive.2.1
  rw [rim_iff l h]
  rcases a.eq_or_lt with A|A
  · exact .inr (.inr (.inr ⟨A.symm,high.le,e⟩))
  rcases b.eq_or_lt with B|B
  · exact .inl ⟨B,high.le,by rwa [B,r] at f⟩
  rcases e.eq_or_lt with E|E
  · refine .inr (.inr (.inl ⟨a,?_,E⟩))
    unfold cut at *
    exact le_of_not_gt (fun t => by nlinarith)
  rcases f.eq_or_lt with F|F
  · refine .inr (.inl ⟨?_,b,F⟩)
    unfold cut at *
    exact le_of_not_gt (fun t => by nlinarith)
  have hit : (u,v) ∈ c.retained m := ⟨A,B,dv,E,F,.inl high⟩
  exact (p hit).elim

theorem hits (l : c.U ≤ m) (h : m ≤ c.M)
    (paper : (u,v) ∈ c.paper m) (p : (u,v) ∉ c.retained m)
    (slots : ∀ j : Fin c.g.sites.length, c.H ≤ v ∨ u ≤ c.left j.val ∨ c.right j.val ≤ u) :
    (u,v) ∈ range (loop c m) := by
  have hw := c.positive.2.1
  apply hits_walk _ 0 (by simp) (add_pos hw c.boundsD.1)
    (by unfold Scale.left; simp; linarith)
  exact (lt_or_ge c.H v).imp (frontier_high l h paper p) (frontier_low l paper p slots)

theorem frontier_subset (l : c.U ≤ m) (h : m ≤ c.M) :
    frontier (c.retained m) ⊆ range (loop c m) := by
  rintro ⟨u,v⟩ p
  have sub := (c.inside_paper m).trans interior_subset
  have paper := closure_minimal sub (c.compact_paper _).isClosed p.1
  exact hits l h paper (fun hp => p.2 (by rwa [(c.retained_open m).interior_eq]))
    (closed_slot p.1)

theorem component (l : c.U ≤ m) (h : m ≤ c.M) {p : Plane} (hp : p ∈ c.retained m) :
    connectedComponentIn (range (loop c m))ᶜ p = c.retained m := by
  let D := connectedComponentIn (range (loop c m))ᶜ p
  refine Subset.antisymm ?_ ((c.retained_connected l).isConnected.isPreconnected.subset_connectedComponentIn
    hp (misses l h))
  have avoid : D ⊆ (range (loop c m))ᶜ := connectedComponentIn_subset _ _
  have split : D ⊆ c.retained m ∪ (closure (c.retained m))ᶜ := by
    intro x hx
    by_cases inP : x ∈ c.retained m
    · exact .inl inP
    exact .inr (fun cl => avoid hx (frontier_subset l h ⟨cl,fun t => inP (interior_subset t)⟩))
  intro x hx
  by_contra out
  obtain ⟨y,_,hy,ny⟩ := isPreconnected_connectedComponentIn _ _
    (c.retained_open m) isClosed_closure.isOpen_compl split
    ⟨p,mem_connectedComponentIn (misses l h hp),hp⟩ ⟨x,hx,(split hx).resolve_left out⟩
  exact ny (subset_closure hy)

theorem bounded (c : Scale) (m : ℝ) : Bornology.IsBounded (c.retained m) :=
  (c.compact_paper m).isBounded.subset ((c.inside_paper m).trans interior_subset)

end
end Origamizer.Contour

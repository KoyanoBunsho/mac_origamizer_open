import Origamizer.Visit

/-! Concatenation over an arbitrary finite simple grid path.
The inductive invariant records the *actual* arclength shift as well
as a horizontal interval of length 6w at each visit. -/
namespace Origamizer.Track
open Set
noncomputable section

variable {c : Scale} {p q r : Site} {a b m w : ℝ} {f g h : ℝ → Plane}

theorem small (c : Scale) : Small c.w := by
  have hN : 5 ≤ c.N := c.n5.trans c.lo
  have hp : 0 < c.N := by linarith
  exact ⟨c.pitch.1,by unfold Scale.w; field_simp; linarith⟩

theorem merge_inj {d : ℝ} (l : EqOn f h (Icc a b)) (t : EqOn g h (Icc b d))
    (fl : InjOn f (Icc a b)) (gt : InjOn g (Icc b d))
    (sep : ∀ x ∈ Ico a b, ∀ y ∈ Icc b d, f x ≠ g y) : InjOn h (Icc a d) := by
  rintro x ⟨xl,xr⟩ y ⟨yl,yr⟩ e
  rcases lt_or_ge x b with hx|hx <;> rcases lt_or_ge y b with hy|hy
  · exact fl ⟨xl,hx.le⟩ ⟨yl,hy.le⟩ ((l ⟨xl,hx.le⟩).trans (e.trans (l ⟨yl,hy.le⟩).symm))
  · exact (sep x ⟨xl,hx⟩ y ⟨hy,yr⟩ ((l ⟨xl,hx.le⟩).trans (e.trans (t ⟨hy,yr⟩).symm))).elim
  · exact (sep y ⟨yl,hy⟩ x ⟨hx,xr⟩ ((l ⟨yl,hy.le⟩).trans (e.symm.trans (t ⟨hx,xr⟩).symm))).elim
  · exact gt ⟨hx,xr⟩ ⟨hy,yr⟩ ((t ⟨hx,xr⟩).trans (e.trans (t ⟨hy,yr⟩).symm))

theorem Visit.box (v : Visit w p q r a m b f) (hp : adj q p)
    {x : ℝ} (hx : x ∈ Ico a b) : Box q (f x) := by
  rcases hx.1.eq_or_lt with e|lt
  · rw [← e,v.start]; exact mid_box hp
  exact (v.inside _ ⟨lt,hx.2⟩).closed

theorem Visit.separate (v : Visit w p q r a m b f) (hp : adj q p)
    {x : ℝ} (hx : x ∈ Ico a b) {s : Site} (np : s ≠ p) (nq : s ≠ q) :
    ¬ Box s (f x) := by
  intro hz
  rcases hx.1.eq_or_lt with e|lt
  · rw [← e,v.start] at hz
    exact nq ((mid_only hp hz).resolve_left np)
  exact nq ((v.inside _ ⟨lt,hx.2⟩).only hz)

/-- The paper coordinate of a site and its horizontal neighbourhood. -/
def Spot (c : Scale) (f : ℝ → Plane) (q : Site) (a b : ℝ) :=
  ∃ (i : Fin c.g.sites.length) (s d : ℝ), 0 ≤ s ∧ s ≤ 8*c.n*c.w ∧ Sign d ∧
    ∀ u : ℝ, |u| ≤ 3*c.w → c.center i.val s+u ∈ Icc a b ∧
      f (c.center i.val s+u) = ((q.1:ℝ)+d*u,(q.2:ℝ))

theorem Spot.extend (sp : Spot c f q a b) (e : EqOn f g (Icc a b))
    {x y : ℝ} (l : x ≤ a) (r : b ≤ y) : Spot c g q x y := by
  obtain ⟨i,s,d,hs,hr,hd,eq⟩ := sp
  refine ⟨i,s,d,hs,hr,hd,fun u hu => ?_⟩
  obtain ⟨h₁,h₂⟩ := eq u hu
  exact ⟨⟨l.trans h₁.1,h₁.2.trans r⟩,(e h₁).symm.trans h₂⟩

structure Timed (c : Scale) (i : ℕ) (a : ℝ) : Prop where
  early : c.W+i ≤ a
  late : a ≤ c.W+i+8*(i:ℝ)*c.w

theorem Timed.window {i : ℕ} (time : Timed c i a) (hi : i < c.g.sites.length)
    (v : Visit c.w p q r a m b f) :
    Timed c (i+1) b ∧ a+1/2 ≤ m ∧ m+1/2 ≤ b ∧
    m ≤ c.W+i+1/2+8*c.n*c.w := by
  obtain ⟨pl,pr⟩ := half_bounds (small c) (rise q p)
  obtain ⟨rl,rr⟩ := half_bounds (small c) (rise q r)
  obtain ⟨l,t⟩ := time
  have left := v.spanL
  have right := v.spanR
  have hi' : (i:ℝ)+1 ≤ c.n := by unfold Scale.n; exact_mod_cast hi
  refine ⟨⟨?_,?_⟩,by linarith,by linarith,?_⟩
  · push_cast; linarith
  · push_cast; linarith
  nlinarith [c.pitch.1]

theorem Timed.spot {i : ℕ} (time : Timed c i a) (hi : i < c.g.sites.length)
    (v : Visit c.w p q r a m b f) {e : ℝ} (extra : m+3*c.w ≤ e) :
    Spot c f q a e := by
  obtain ⟨_,h,_,top⟩ := time.window hi v
  obtain ⟨d,hd,cross⟩ := v.crossing
  let s := m-(c.W+i+1/2)
  have he : c.center i s = m := by unfold Scale.center s; ring
  refine ⟨⟨i,hi⟩,s,d,by unfold s; linarith [time.early],by unfold s; linarith,hd,?_⟩
  intro x hx
  rw [he]
  obtain ⟨l,r⟩ := abs_le.mp hx
  exact ⟨⟨by linarith [(small c).2],by linarith⟩,cross _ hx⟩

structure Run (c : Scale) (p q : Site) (xs : List Site) (a : ℝ) (f : ℝ → Plane) : Prop where
  span : a < c.W+c.D
  path : Strokes f a (c.W+c.D)
  simple : InjOn f (Icc a (c.W+c.D))
  start : f a = mid p q
  boxes : ∀ x ∈ Icc a (c.W+c.D), ∃ z ∈ q :: xs, Box z (f x)
  faces : ∀ z ∈ q :: xs, Spot c f z a (c.W+c.D)

/-- A dummy neighbour determines the direction of the final extension.
The endpoint lies strictly before its midpoint. -/
private theorem terminal (q p : Site) : ∃ r, adj q r ∧ p ≠ r := by
  by_cases h : p = (q.1-1,q.2)
  · exact ⟨(q.1+1,q.2),by simp [adj,sq],by simp [h]; omega⟩
  exact ⟨(q.1-1,q.2),by simp [adj,sq],h⟩

theorem run (c : Scale) (p q : Site) (xs : List Site) (i : ℕ) (a : ℝ)
    (size : i+(q::xs).length = c.g.sites.length)
    (time : Timed c i a) (entry : adj q p) (chain : (q::xs).IsChain adj)
    (nd : (p::q::xs).Nodup) :
    ∃ f, Run c p q xs a f := by
  induction xs generalizing p q i a with
  | nil =>
    obtain ⟨r,hr,ne⟩ := terminal q p
    obtain ⟨m,b,f,h⟩ := visit (small c) entry hr ne a
    have hi : i < c.g.sites.length := by simp at size; omega
    have last : c.n = (i:ℝ)+1 := by unfold Scale.n; rw [← size]; simp
    obtain ⟨_,l,r',t⟩ := time.window hi h
    have tail : m+3*c.w ≤ c.W+c.D := by
      have := c.pitch.1
      have e := mul_le_mul_of_nonneg_right c.n5 this.le
      unfold Scale.D
      linarith
    have len : a < c.W+c.D := by linarith [c.pitch.1]
    have lim : c.W+c.D < b := by linarith [time.early,c.boundsD.2.1]
    refine ⟨f,len,h.path.cut len.le lim.le,h.simple.mono (Icc_subset_Icc_right lim.le),
      h.start,?_,?_⟩
    · intro x hx
      exact ⟨q,by simp,h.box entry ⟨hx.1,hx.2.trans_lt lim⟩⟩
    · intro z hz
      simp at hz
      subst z
      exact time.spot hi h tail
  | cons r xs ih =>
    have hi : i < c.g.sites.length := by simp at size; omega
    obtain ⟨ha,hb⟩ := List.isChain_cons_cons.mp chain
    have hp := (List.nodup_cons.mp nd).1
    have hx := (List.nodup_cons.mp nd).2
    have hq := (List.nodup_cons.mp hx).1
    have ne : p ≠ r := fun e => hp (by simp [e])
    obtain ⟨m,b,f,v⟩ := visit (small c) entry ha ne a
    obtain ⟨tb,l,rr,_⟩ := time.window hi v
    have ab : a ≤ b := by linarith
    have size' : i+1+(r::xs).length = c.g.sites.length := by
      simp only [List.length_cons] at size ⊢
      omega
    obtain ⟨g,hg⟩ := ih q r (i+1) b size' tb (adj_symm ha) hb hx
    obtain ⟨h,path,left,right⟩ := stitch v.path hg.path ab hg.span.le
      (v.finish.trans hg.start.symm)
    refine ⟨h,ab.trans_lt hg.span,path,merge_inj left right v.simple hg.simple ?_,
      (left ⟨le_rfl,ab⟩).symm.trans v.start,?_,?_⟩
    · intro x h₁ y h₂ e
      obtain ⟨z,hz,bx⟩ := hg.boxes y h₂
      rw [← e] at bx
      exact v.separate entry h₁ (fun eq => hp (.tail _ (eq ▸ hz)))
        (fun eq => hq (eq ▸ hz)) bx
    · intro x hx'
      rcases lt_or_ge x b with lt|ge
      · rw [← left ⟨hx'.1,lt.le⟩]
        exact ⟨q,.head _,v.box entry ⟨hx'.1,lt⟩⟩
      · rw [← right ⟨ge,hx'.2⟩]
        obtain ⟨z,hz,bx⟩ := hg.boxes x ⟨ge,hx'.2⟩
        exact ⟨z,.tail _ hz,bx⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact (time.spot hi v (by linarith [(small c).2])).extend left le_rfl hg.span.le
      exact (hg.faces _ hz).extend right ab le_rfl

end
end Origamizer.Track

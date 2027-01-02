import Origamizer.Tour
import Origamizer.Rigid

/-! The complete lower path includes the straight reference rectangle.
It is injective, linear by pieces, and carries a wide horizontal interval
at every specified site. -/
namespace Origamizer.Track
open Set
noncomputable section
variable {c : Scale} {f : ℝ → Plane}

def reference (c : Scale) (u : ℝ) : Plane := (u-c.W-1/2,0)
def west : Site := (-1,0)

private theorem avoid {x : ℝ} (hx : x < c.W) {p : Site} (hp : p ∈ c.g.sites) :
    ¬ Box p (reference c x) := by
  intro h
  simp [Grid.sites] at hp
  obtain ⟨l,_,m,_⟩ := h
  change (p.1:ℝ)-1/2 ≤ x-c.W-1/2 at l
  change (p.2:ℝ)-1/2 ≤ 0 at m
  rcases hp with e|e|e
  · rw [e] at l; norm_num [s] at l; linarith
  · have h0 : 0 ≤ (p.1:ℝ) := by
      exact_mod_cast (show 0 ≤ p.1 by have := c.g.normalized p e; omega)
    linarith
  rw [e] at m
  norm_num [leaf] at m

structure Base (c : Scale) (f : ℝ → Plane) : Prop where
  path : Strokes f 0 (c.W+c.D)
  simple : InjOn f (Icc 0 (c.W+c.D))
  fixed : ∀ u ∈ Icc 0 c.W, f u = reference c u
  panels : ∀ z ∈ c.g.sites, Spot c f z 0 (c.W+c.D)

theorem build (hp : c.g.HP) : ∃ f, Base c f := by
  obtain ⟨xs,perm,hp⟩ := hp
  have nw : west ∉ s :: xs := by
    intro h
    have hz := perm.mem_iff.mp h
    simp [Grid.sites,west,s,leaf] at hz
    have he := c.g.normalized _ hz
    norm_num at he
  have nd := List.nodup_cons.mpr ⟨nw,perm.nodup_iff.mpr c.g.nodup⟩
  obtain ⟨g,hg⟩ := run c west s xs 0 c.W (by simpa using perm.length_eq)
    (by constructor <;> simp) (by norm_num [adj,sq,west,s]) hp nd
  have ref : Strokes (reference c) 0 c.W := by
    apply Strokes.straight
    intro x _ y _
    simp [reference,dist2]
  have hw := c.positive.2.1.le
  obtain ⟨h,hp',l,r⟩ := stitch ref hg.path hw hg.span.le (by
    rw [hg.start]; norm_num [reference,mid,west,s])
  refine ⟨h,hp',merge_inj l r ?_ hg.simple ?_,fun x hx => (l hx).symm,?_⟩
  · intro x hx y hy e
    simpa [reference] using e
  · intro x hx y hy e
    obtain ⟨z,hz,box⟩ := hg.boxes y hy
    rw [← e] at box
    exact avoid hx.2 (perm.mem_iff.mp hz) box
  exact fun z hz => (hg.faces z (perm.mem_iff.mpr hz)).extend r hw le_rfl

/-- The lower folded state preserves height. -/
def extrude (f : ℝ → Plane) (u : Plane) : Space := (f u.1,u.2)

theorem union_cover {P Q S : Set Plane} {g : Plane → Space}
    (l : RigidCover P g) (r : RigidCover Q g) (sub : S ⊆ P ∪ Q) :
    Nonempty (RigidCover S g) := by
  let e : Fin l.size ⊕ Fin r.size ≃ Fin (l.size+r.size) := finSumFinEquiv
  let piece := Sum.elim l.piece r.piece
  refine ⟨⟨l.size+r.size,fun i => piece (e.symm i),?_,?_,?_⟩⟩
  · intro i
    dsimp only
    cases e.symm i with
    | inl a => exact l.closed a
    | inr b => exact r.closed b
  · intro x hx
    rcases sub hx with hl|hr
    · obtain ⟨a,ha⟩ := l.cover x hl
      exact ⟨e (.inl a),by dsimp only; rw [Equiv.symm_apply_apply]; exact ha⟩
    obtain ⟨b,hb⟩ := r.cover x hr
    exact ⟨e (.inr b),by dsimp only; rw [Equiv.symm_apply_apply]; exact hb⟩
  · intro i
    dsimp only
    cases e.symm i with
    | inl a => exact l.rigid a
    | inr b => exact r.rigid b

theorem Strokes.extrusion {a b : ℝ} (path : Strokes f a b) :
    Nonempty (RigidCover {x : Plane | x.1 ∈ Icc a b} (extrude f)) := by
  induction path with
  | @straight a b iso =>
    refine ⟨⟨1,fun _ => {x : Plane | x.1 ∈ Icc a b},
      fun _ => isClosed_Icc.preimage continuous_fst,fun x hx => ⟨0,hx⟩,?_⟩⟩
    intro _ x hx y hy
    exact congrArg (· + (x.2-y.2)^2) (iso x.1 hx y.1 hy)
  | @join a b d _ _ _ _ ih ij =>
    obtain ⟨l⟩ := ih
    obtain ⟨r⟩ := ij
    apply union_cover l r
    rintro x ⟨lo,hi⟩
    rcases le_total x.1 b with lt|gt
    · exact .inl ⟨lo,lt⟩
    · exact .inr ⟨gt,hi⟩

theorem Base.rigid (h : Base c f) (m : ℝ) :
    Nonempty (RigidCover (c.paper m) (extrude f)) := by
  obtain ⟨r⟩ := h.path.extrusion
  exact ⟨⟨r.size,r.piece,r.closed,fun x hx => r.cover x hx.1.1,r.rigid⟩⟩

theorem Base.embedding (h : Base c f) (m : ℝ) :
    InjOn (extrude f) (c.paper m) := by
  intro x hx y hy e
  simp only [extrude,Prod.mk.injEq] at e
  exact Prod.ext (h.simple hx.1.1 hy.1.1 e.1) e.2

end
end Origamizer.Track

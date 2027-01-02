import Origamizer.Stack
import Origamizer.LowerDecision
import Origamizer.Exposure

/-! Gluing at H+U is independent of the path. The top of the
pentagon lies entirely to the left of W. Thus the remaining strip
uses the same input coordinates for every Hamiltonian path. -/
namespace Origamizer
open Set
noncomputable section
namespace Tower
variable {c : Scale} {m : ℝ} {f : ℝ → Plane} {F : Plane → Space}

def start (c : Scale) := c.H+c.U+c.W
def finish (c : Scale) := start c + 3*(c.W-c.w)
def extra (c : Scale) := 4*(c.W-c.w)
def top (c : Scale) := c.H+c.U+10*c.W
def widthOK (c : Scale) := c.W = Stage.width (stages c.g) c.w

theorem scaled (g : Grid) (j : ℕ) (hj : 1 ≤ j) : widthOK (stretched g j hj) :=
  (stage_count g).2

theorem levels (c : Scale) :
    c.H < c.H+c.U ∧ c.H+c.U < start c ∧ start c < finish c ∧
    finish c < top c ∧ top c ≤ c.H+c.cap ∧ 0 < extra c := by
  have := Track.cutoff c
  have := c.headroom.2
  have := c.pitch.1
  have := c.positive.2.1
  unfold finish start top Scale.cap extra
  split_ands <;> linarith

def upper (c : Scale) (F : Plane → Space) :=
  Stage.stack (stages c.g) c.w (start c) F

def fold (c : Scale) (f : ℝ → Plane) (F : Plane → Space) (p : Plane) :=
  if p.2 ≤ c.H+c.U then Track.extrude f p else upper c F p

/-- The remaining input concerns only the thin strip after all halvings. -/
structure Tip (c : Scale) (m : ℝ) (F : Plane → Space) : Prop where
  strip : Stage.Strip c c.w (finish c) (c.H+m-extra c) F
  lead : ∀ p : Plane, p.2 ≤ top c → F p = Stage.place c p
  length : top c + extra c < c.H+m
  limit : m ≤ c.M

theorem Tip.height (tip : Tip c m F) : c.U ≤ m := by
  obtain ⟨_,a,b,d,_,e⟩ := levels c
  linarith [tip.length]

theorem Tip.upper (tip : Tip c m F) (w : widthOK c) :
    Stage.Strip c c.W (start c) (c.H+m) (Tower.upper c F) := by
  obtain ⟨a,b,_,d,e,_⟩ := levels c
  have ww : Stage.width (stages c.g) c.w = c.W := Eq.symm w
  have built := Stage.assemble (stages c.g) c.pitch.1 ww.le
    (a.trans b).le (by rw [ww]; exact d.le.trans e)
    (F := F) (t := c.H+m-extra c) (by rw [ww]; exact tip.strip)
  rw [ww,show c.H+m-extra c+4*(c.W-c.w)=c.H+m by unfold extra; ring] at built
  exact built

theorem agrees (c : Scale) (m : ℝ) (f : ℝ → Plane) (F : Plane → Space) :
    Track.Agrees c m f (fold c f F) :=
  fun _ _ hp => if_pos hp

theorem left {p : Plane} (hp : p ∈ c.paper m) (hy : c.H+c.U ≤ p.2) :
    p.1 ≤ c.W := by
  have cut : p.2 ≤ c.H+c.U+c.W*(c.W-p.1) := hp.2
  by_contra! h
  nlinarith [c.positive.2.1]

theorem on_top (base : Track.Base c f) (tip : Tip c m F) (w : widthOK c)
    {p : Plane} (hp : p ∈ c.paper m) (hy : c.H+c.U ≤ p.2) :
    fold c f F p = upper c F p := by
  unfold fold
  split
  next l =>
    rw [(tip.upper w).fixed _ (l.trans (levels c).2.1.le)]
    exact congrArg (fun z => (z,p.2)) (base.fixed _ ⟨hp.1.1.1,left hp hy⟩)
  rfl

theorem rigid (base : Track.Base c f) (tip : Tip c m F) (w : widthOK c) :
    RigidOn (c.paper m) (fold c f F) := by
  have closed := (c.compact_paper m).isClosed
  have bottom : RigidOn (c.paper m) (Track.extrude f) := base.rigid _
  have l : RigidOn (c.paper m ∩ {p | p.2 ≤ c.H+c.U}) (fold c f F) :=
    bottom.change (closed.inter (isClosed_le continuous_snd continuous_const))
      inter_subset_left (fun _ hp => (agrees _ m _ _ _ hp.1 hp.2).symm)
  have r : RigidOn (c.paper m ∩ {p | c.H+c.U ≤ p.2}) (fold c f F) := by
    apply (tip.upper w).rigid.change
      (closed.inter (isClosed_le continuous_const continuous_snd))
    · exact fun _ hp => Or.inr ⟨hp.1.1.1.1,left hp.1 hp.2,hp.1.1.2.2⟩
    · exact fun _ hp => (on_top base tip w hp.1 hp.2).symm
  apply (l.union r).sub
  intro p hp
  rcases le_total p.2 (c.H+c.U) with x|x
  · exact Or.inl ⟨hp,x⟩
  · exact Or.inr ⟨hp,x⟩

theorem bounds (base : Track.Base c f) (tip : Tip c m F) (w : widthOK c)
    {p : Plane} (hp : p ∈ c.paper m) :
    c.envelope (fold c f F p) ∧ min p.2 c.H = min (fold c f F p).2 c.H := by
  obtain ⟨a,b,_,d,e,_⟩ := levels c
  rcases le_total p.2 (c.H+c.U) with l|r
  · rw [agrees _ m _ _ _ hp l]
    exact ⟨base.support hp.1.1 ⟨hp.1.2.1,l⟩,rfl⟩
  rw [on_top base tip w hp r,min_eq_right (a.le.trans r)]
  have hi := left hp r
  have lo := hp.1.1.1
  rcases le_total p.2 (start c) with l|h
  · rw [(tip.upper w).fixed p l]
    exact ⟨Stage.place_bound lo hi (a.le.trans r) (by linarith [(levels c).2.2.1]),
      (min_eq_right (a.le.trans r)).symm⟩
  obtain ⟨y,z⟩ := (tip.upper w).high p lo hi h hp.1.2.2
  exact ⟨z,(min_eq_right y).symm⟩

theorem lowerFaces (base : Track.Base c f) (tip : Tip c m F) (w : widthOK c) :
    LowerFaces c (c.paper m) (fold c f F) := by
  obtain ⟨pieces⟩ := rigid base tip w
  exact (base.lowerPanels tip.height (agrees _ _ _ _)).project pieces

end Tower
end
end Origamizer

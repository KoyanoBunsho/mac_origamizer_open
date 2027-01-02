import Origamizer.Elbow

/-! The upper route consists of straight runs and down-and-back
branches. It is specified in the horizontal plane, without an origami
map or witness and without a Hamiltonian path. -/
namespace Origamizer.Ribbon
open Set Tower
noncomputable section

/-- t is projected length starting just after the elbow, k is the
number of branches. K counts points strictly before the final tip. -/
inductive Plan (c : Scale) : Plane → Plane → ℝ → ℕ → Set Space → Prop where
  | straight {A B : Plane} {t : ℝ} (pos : 0 < t) (len : dist2 A B = t^2)
      (a : valid c A) (b : valid c B) :
      Plan c A B t 0 (covered c t (line c A B t))
  | spur {A : Plane} {d : ℝ} (sign : Track.Sign d)
      (a : valid c A) (b : valid c (along A d c.w)) :
      Plan c A (along A d c.w) c.w 1 (region c A d)
  | join {A B D : Plane} {t u : ℝ} {k j : ℕ} {K Q : Set Space}
      (first : Plan c A B t k K) (second : Plan c B D u j Q) :
      Plan c A D (t+u) (k+j) (K ∪ Q)

def material (c : Scale) (t : ℝ) (k : ℕ) := t+k*delay c

variable {c : Scale} {A B : Plane} {t : ℝ} {k : ℕ} {K : Set Space}

theorem Plan.length (p : Plan c A B t k K) : 0 < t ∧ 0 < material c t k := by
  have h : 0 < t := by
    induction p with
    | straight l _ _ _ => exact l
    | spur => exact c.pitch.1
    | join _ _ l r => exact add_pos l r
  have d := deep c
  have w := c.pitch.1
  exact ⟨h,by unfold material delay; positivity⟩

theorem Plan.realize (p : Plan c A B t k K) :
    ∃ R, Segment c A B (material c t k) K R := by
  induction p with
  | straight l h a b =>
    simp only [material,Nat.cast_zero,zero_mul,add_zero]
    exact ⟨_,line_segment l h a b⟩
  | spur s a b =>
    rw [material,Nat.cast_one,one_mul,add_comm]
    exact ⟨_,branch_segment s a b⟩
  | @join A B D t u k j K Q _ _ l r =>
    obtain ⟨F,hF⟩ := l
    obtain ⟨G,hG⟩ := r
    have h : material c (t+u) (k+j) = material c t k+material c u j := by
      unfold material; push_cast; ring
    rw [h]; exact hF.append hG

def height (c : Scale) (t : ℝ) (k : ℕ) := overhead c (material c t k)

theorem Plan.limit (p : Plan c A B t k K)
    (count : k ≤ c.g.sites.length) (len : t+c.w/2 < 3*c.W) :
    height c t k ≤ c.M := by
  have hw := c.pitch.1
  have lt := c.headroom.2
  have hn : (k:ℝ) ≤ c.n := by unfold Scale.n; exact_mod_cast count
  have hd : 0 ≤ delay c := by unfold delay; linarith [deep c]
  have max := c.overhead (T := t+c.w/2) (sum := c.W-c.w)
    (by linarith [p.length.1]) len (by linarith) (by linarith)
  have cost := mul_le_mul_of_nonneg_right hn hd
  unfold height overhead shoulder material delay depth extra top at *
  dsimp only at max
  linarith

/-- Points lifted automatically by the construction. Closed edges
on the target boundary may be supplied separately by closure. -/
def swept (c : Scale) (K : Set Space) : Set Space :=
  {q | Track.low c q ∨
    (∃ x ∈ Ioc 0 c.w, ∃ y ∈ Ioc c.H (top c), Stage.place c (x,y) = q) ∨
    q ∈ elbowBand c ∪ K}

structure Built (c : Scale) (m : ℝ) (K : Set Space) (f : Plane → Space) : Prop where
  bottom : LowerPanels c (c.paper m) f
  rigid : RigidOn (c.paper m) f
  lower : LowerFaces c (c.paper m) f
  space : c.U ≤ m ∧ m ≤ c.M
  envelope : ∀ p ∈ c.paper m, c.envelope (f p)
  sync : ∀ p ∈ c.paper m, min p.2 c.H = min (f p).2 c.H
  lowHeight : ∀ p ∈ c.paper m, p.2 ≤ c.H → (f p).2 = p.2
  lifts : ∀ q ∈ swept c K, LiftAt c m f q

theorem Plan.build (p : Plan c (origin c) B t k K)
    (w : widthOK c) (count : k ≤ c.g.sites.length) (len : t+c.w/2 < 3*c.W)
    (hp : c.g.HP) : ∃ f, Built c (height c t k) K f := by
  obtain ⟨base,b⟩ := Track.build hp
  obtain ⟨R,hR⟩ := p.realize
  have tip := make_tip hR p.length.2 (p.limit count len)
  refine ⟨fold c base (feedStrip c R),b.lowerPanels tip.height (agrees _ _ _ _),
    Tower.rigid b tip w,Tower.lowerFaces b tip w,⟨tip.height,tip.limit⟩,
    fun _ hx => (Tower.bounds b tip w hx).1,fun _ hx => (Tower.bounds b tip w hx).2,?_,?_⟩
  · intro x _ low
    rw [Tower.fold,if_pos (low.trans (Tower.levels c).1.le)]; rfl
  rintro q (h|h|h)
  · exact b.low_lift tip.height (agrees _ _ _ _) h
  · exact Tower.lift b tip w (.inr (.inl h))
  exact Tower.lift b tip w (segment_reach hR p.length.2 h)

end
end Origamizer.Ribbon

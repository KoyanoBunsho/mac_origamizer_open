import Origamizer.Paper
import Mathlib.Analysis.Convex.Topology

/-! Coordinate description of the open region retained by the comb.
The original sheet is not trimmed. Its area remains the objective. -/
open Set
namespace Origamizer.Scale
noncomputable section
variable (c : Scale)

def left (i : ℕ) := c.W + i + 1/8
def right (i : ℕ) := c.W + i + 1/4
def center (i : ℕ) (shift : ℝ) := c.W + i + 1/2 + shift

def clear (x : ℝ) : Prop :=
  ∀ i : Fin c.g.sites.length, x < c.left i.val ∨ c.right i.val < x

def retained (m : ℝ) : Set Plane :=
  {p | 0 < p.1 ∧ p.1 < c.W+c.D ∧ 0 < p.2 ∧ p.2 < c.H+m ∧
    p.2 < c.H+c.U+c.W*(c.W-p.1) ∧ (c.H < p.2 ∨ c.clear p.1)}

theorem slots (i : Fin c.g.sites.length) :
    c.W < c.left i.val ∧ c.left i.val < c.right i.val ∧
    c.right i.val < c.W+c.D ∧ c.right i.val < c.left (i.val+1) := by
  have hi : (i.val : ℝ)+1 ≤ c.n := by unfold n; exact_mod_cast i.isLt
  have hn := c.positive.1
  have hp := hn.trans_le c.lo
  have hw : 0 < 16*c.n*c.w := by unfold w; positivity
  unfold left right D
  push_cast
  have := Nat.cast_nonneg (α := ℝ) i.val
  split_ands <;> linarith

theorem ordered {i j : ℕ} (h : i < j) : c.right i < c.left j := by
  have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  unfold right left; linarith

theorem pitch : 0 < c.w ∧ 8*c.n*c.w ≤ 1/512 ∧ c.w/16 < 8*c.n*c.w := by
  have hn := c.positive.1
  have hb : c.n ≤ c.N := c.lo
  have h := hn.trans_le hb
  have hw : 0 < c.w := by unfold w; positivity
  refine ⟨hw,?_,?_⟩
  · unfold w; field_simp; linarith
  · nlinarith [c.n5]

/-- All horizontal points of a long face lift survive, including both
endpoints. The final lift needs a separate comparison with W+D. -/
theorem clearance (i : Fin c.g.sites.length) {shift x : ℝ}
    (hl : 0 ≤ shift) (hr : shift ≤ 8*c.n*c.w)
    (hx : |x-c.center i.val shift| ≤ c.w/16) :
    c.W < x ∧ x < c.W+c.D ∧ c.clear x := by
  have hi : (i.val : ℝ)+1 ≤ c.n := by unfold n; exact_mod_cast i.isLt
  obtain ⟨hw,hg,hd⟩ := c.pitch
  rw [abs_le] at hx
  unfold center at hx
  have ha := (c.slots i).1
  unfold left at ha
  refine ⟨by linarith,by unfold D; linarith,?_⟩
  intro j
  rcases le_or_gt j.val i.val with h|h
  · right
    have : (j.val : ℝ) ≤ i.val := by exact_mod_cast h
    unfold right
    linarith
  · left
    have : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast h
    unfold left
    linarith

theorem retained_open (m : ℝ) : IsOpen (c.retained m) := by
  have ho : IsOpen {p : Plane | c.clear p.1} := by
    simp only [clear,setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_lt continuous_fst continuous_const).union
      (isOpen_lt continuous_const continuous_fst)
  apply (isOpen_lt continuous_const continuous_fst).inter
  apply (isOpen_lt continuous_fst continuous_const).inter
  apply (isOpen_lt continuous_const continuous_snd).inter
  apply (isOpen_lt continuous_snd continuous_const).inter
  exact (isOpen_lt continuous_snd (by fun_prop)).inter
    ((isOpen_lt continuous_const continuous_snd).union ho)

theorem inside_paper (m : ℝ) : c.retained m ⊆ interior (c.paper m) := by
  apply interior_maximal _ (c.retained_open m)
  rintro p ⟨a,b,d,e,f,_⟩
  exact ⟨⟨⟨a.le,b.le⟩,d.le,e.le⟩,f.le⟩

theorem full_height {m x v : ℝ} (hm : c.U ≤ m) (hx : 0 < x) (hx' : x < c.W+c.D)
    (hv : 0 < v) (hv' : v ≤ c.H+1) (safe : c.H < v ∨ c.clear x) :
    (x,v) ∈ c.retained m := by
  have hw := c.positive.2.1
  have hd := c.boundsD.1
  have hu := c.boundsD.2.2
  refine ⟨hx,hx',hv,?_,?_,safe⟩ <;> dsimp <;> nlinarith

theorem long_faces {m v x shift : ℝ} (hm : c.U ≤ m) (hv : 0 < v) (hv' : v ≤ c.H+1)
    (i : Fin c.g.sites.length) (hl : 0 ≤ shift) (hr : shift ≤ 8*c.n*c.w)
    (hx : |x-c.center i.val shift| ≤ c.w/16) : (x,v) ∈ c.retained m := by
  obtain ⟨h1,h2,h3⟩ := c.clearance i hl hr hx
  exact c.full_height hm (c.positive.2.1.trans h1) h2 hv hv' (Or.inr h3)

theorem reference_face {m v x : ℝ} (hm : c.U ≤ m) (hv : 0 < v) (hv' : v ≤ c.H+1)
    (hx : 0 < x) (hx' : x ≤ c.W) : (x,v) ∈ c.retained m := by
  apply c.full_height hm hx (by linarith [c.boundsD.1]) hv hv'
  exact Or.inr (fun i => Or.inl (hx'.trans_lt (c.slots i).1))

theorem retain {m : ℝ} {p : Plane} (h : p ∈ interior (c.paper m))
    (hz : c.H < p.2 ∨ c.clear p.1) :
    p ∈ c.retained m := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hm : (p.1-r/2,p.2) ∈ c.paper m := hsub (by
    simp [Metric.mem_ball,Prod.dist_eq,abs_of_pos hr,hr])
  have hp : (p.1+r/2,p.2) ∈ c.paper m := hsub (by
    simp [Metric.mem_ball,Prod.dist_eq,abs_of_pos hr,hr])
  have hu : (p.1,p.2+r/2) ∈ c.paper m := hsub (by
    simp [Metric.mem_ball,Prod.dist_eq,abs_of_pos hr,hr])
  have hl : (p.1,p.2-r/2) ∈ c.paper m := hsub (by
    simp [Metric.mem_ball,Prod.dist_eq,abs_of_pos hr,hr])
  have h0 := hl.1.2.1
  have h1 := hm.1.1.1
  have h2 := hp.1.1.2
  have h3 := hu.1.2.2
  have h4 := hu.2
  change p.2+r/2 ≤ c.H+c.U+c.W*(c.W-p.1) at h4
  dsimp at h0 h1 h2 h3
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,hz⟩

theorem retained_iff {m : ℝ} {p : Plane} :
    p ∈ c.retained m ↔ p ∈ interior (c.paper m) ∧ (c.H < p.2 ∨ c.clear p.1) :=
  ⟨fun hp => ⟨c.inside_paper m hp,hp.2.2.2.2.2⟩,fun hp => c.retain hp.1 hp.2⟩

private theorem join {m : ℝ} {p q : Plane} (hp : p ∈ c.retained m) (hq : q ∈ c.retained m)
    (h : (c.H < p.2 ∧ c.H < q.2) ∨ (c.clear p.1 ∧ p.1 = q.1)) :
    JoinedIn (c.retained m) p q := by
  have cv := (convex_segment p q : Convex ℝ (segment ℝ p q))
  have hl := left_mem_segment ℝ p q
  have hr := right_mem_segment ℝ p q
  apply ((cv.isPathConnected ⟨_,hl⟩).joinedIn _ hl _ hr).mono
  intro z hz
  apply c.retain ((c.convex_paper m).interior.segment_subset
    (c.inside_paper m hp) (c.inside_paper m hq) hz)
  obtain ⟨a,b,ha,hb,he,rfl⟩ := hz
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · left
    rcases ha.eq_or_lt with ez|hl'
    · rw [← ez] at he ⊢
      simp [show b = 1 by linarith,h2]
    · nlinarith [mul_lt_mul_of_pos_left h1 hl', mul_le_mul_of_nonneg_left h2.le hb,
        congrArg (fun t => t*c.H) he]
  · right
    rwa [← h2,← add_mul,he,one_mul]

/-- Every point reaches the unobstructed line at height H+1 vertically. -/
theorem retained_connected {m : ℝ} (hm : c.U ≤ m) : IsPathConnected (c.retained m) := by
  have hv := c.positive.2.2.2
  have hw := c.positive.2.1
  have ho := c.reference_face hm (by linarith : 0 < c.H+1) le_rfl hw le_rfl
  refine ⟨_,ho,?_⟩
  intro p hp
  have hz := c.full_height hm hp.1 hp.2.1 (by linarith : 0 < c.H+1) le_rfl
    (Or.inl (by linarith))
  apply (c.join ho hz (Or.inl ⟨by dsimp; linarith,by dsimp; linarith⟩)).trans
  apply c.join hz hp
  rcases hp.2.2.2.2.2 with h|h
  · exact Or.inl ⟨by dsimp; linarith,h⟩
  · exact Or.inr ⟨h,rfl⟩

end
end Origamizer.Scale

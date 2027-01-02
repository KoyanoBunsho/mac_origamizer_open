import Origamizer.Certificate

/-! The inverse for a whole branch block, including the parity change
at each preceding branch. Local coordinates use the mesh unit w/16.
The variable base is the longitudinal origin of the current branch. -/
namespace Origamizer.Branch
noncomputable section

def widthAt (w : ℝ) (i : ℕ) (z : Plane) : ℝ :=
  w/16 * (8 + if i % 2 = 0 then z.2 else -z.2)

def heightAt (w base : ℝ) (z : Plane) := base + w/16 * z.1

/-- One turn at the elbow and three folds per preceding branch. -/
def flips (i : ℕ) (p : Piece) := 3*i + 1 + index p

def copy (w base : ℝ) (i : ℕ) (p : Piece) (z : Plane) : Plane :=
  (if flips i p % 2 = 0 then widthAt w i z else 2*w-widthAt w i z, heightAt w base z)

theorem next_branch (i : ℕ) (w base r s a : ℝ) :
    copy w base i .exit (s+2*r,a) =
      copy w (base+w/16*(2*r)) (i+1) .enter (s,-a) := by
  have same : flips i .exit = flips (i+1) .enter := by simp [flips,index]; omega
  have h : widthAt w i (s+2*r,a) = widthAt w (i+1) (s,-a) := by
    unfold widthAt
    split_ifs <;> first | omega | simp
  unfold copy
  rw [same,h]
  simp only [heightAt,Prod.mk.injEq,true_and]
  ring

/-- The inverse preserves all distances in a given block after converting
the target from units of w/16. No case split based on the point is used. -/
theorem copy_rigid (w base : ℝ) (i : ℕ) (p : Piece) (r : ℝ) (z z' : Plane) :
    dist2 (copy w base i p z) (copy w base i p z') =
      (w/16)^2 * dist2 (act r p z) (act r p z') := by
  rw [rigid]
  unfold copy dist2 heightAt widthAt
  split_ifs <;> ring

open Classical in
def packet (c : Scale) (m base : ℝ) (k i : ℕ) (p : Piece) (z : Plane) : List ℝ :=
  let xs := (Layers.layers (k+1) c.w (widthAt c.w i z)).filter
    (fun u => decide ((u,heightAt c.w base z) ∈ c.paper m))
  if flips i p % 2 = 0 then xs else xs.reverse

variable {c : Scale} {m base r x y : ℝ} {k i : ℕ} {p : Piece} {z : Plane}

private theorem width_bounds (c : Scale) (i : ℕ) (h : domain r p z) :
    0 ≤ widthAt c.w i z ∧ widthAt c.w i z ≤ c.w := by
  obtain ⟨hl,hr,_⟩ := h
  have hw := c.pitch.1
  unfold widthAt
  split <;> constructor <;> nlinarith

/-- The ordered list after clipping contains exactly the surviving lifts
through the high part of the halving map, also at width endpoints. -/
theorem packet_iff {times : ℕ → ℝ} (ht : Stage.high times (k+1) c.w)
    (dom : domain r p z) (u : ℝ) :
    u ∈ packet c m base k i p z ↔
      Stage.trace times (k+1) c.w u (widthAt c.w i z) ∧
      (u,heightAt c.w base z) ∈ c.paper m := by
  obtain ⟨hl,hr⟩ := width_bounds c i dom
  rw [Stage.fiber _ c.pitch.1 ht hl hr]
  unfold packet
  dsimp only
  split <;> simp

/-- Visibility among the four blocks, then the first surviving layer
within the visible block. A backing layer is behind all four. -/
theorem exposed (i k : ℕ) (h : visible r p x y z) (hm : m ≤ c.M)
    (lo : 0 ≤ heightAt c.w base z) (hi : heightAt c.w base z ≤ c.H+m) :
    act r p z = (x,y) ∧
    (∀ q t, domain r q t → act r q t = (x,y) → index p ≤ index q) ∧
    (∃ rest, packet c m base k i p z = (copy c.w base i p z).1 :: rest) ∧
    copy c.w base i p z ∈ c.paper m ∧
    Layers.pack (k+1) c.w (copy c.w base i p z).1 = widthAt c.w i z := by
  obtain ⟨dom,img,first⟩ := h
  obtain ⟨hl,hr⟩ := width_bounds c i dom
  obtain ⟨l,e⟩ := c.preserved_layers k hm hl hr lo hi
  have front : ∃ rest, packet c m base k i p z = (copy c.w base i p z).1 :: rest := by
    unfold packet copy
    dsimp only
    rw [e]
    split
    · exact ⟨_,rfl⟩
    · simp [List.reverse_cons]
  refine ⟨img,fun q t dt et => le_of_not_gt (fun lt => first q t lt dt et),front,?_⟩
  obtain ⟨rest,eq⟩ := front
  have mem : (copy c.w base i p z).1 ∈ packet c m base k i p z := by simp [eq]
  unfold packet at mem
  dsimp only at mem
  split at mem <;> simp only [List.mem_reverse,List.mem_filter,decide_eq_true_eq] at mem <;>
    exact ⟨mem.2, ((Layers.full_fiber _ hl hr).mp mem.1).2.2⟩

end
end Origamizer.Branch

namespace Origamizer
noncomputable section

/-- a is the output width at the j-th halving (zero-based).
Before it the consumed widths sum to W-2a. -/
def Scale.schedule (c : Scale) (v : ℝ) (j : ℕ) : ℝ :=
  let a := c.W / 2^(j+1)
  v - 4*(c.W-2*a) - (c.H+c.U+c.W + 3*(c.W-2*a)) - 4*a

theorem Scale.scheduled_high (c : Scale) {v : ℝ} (hv : c.H+c.U+10*c.W ≤ v)
    {w : ℝ} (k : ℕ) (hw : 0 < w) (width : c.W = 2^k*w) :
    Stage.high (c.schedule v) k w := by
  induction k generalizing w with
  | zero => trivial
  | succ k ih =>
    have e : c.W / 2^(k+1) = w := by
      rw [div_eq_iff (by positivity)]; exact width.trans (mul_comm _ _)
    refine ⟨ih (by positivity) (by rw [pow_succ,mul_assoc] at width; exact width),?_⟩
    unfold schedule
    rw [e]
    linarith [c.positive.2.1]

/-- Produce a routed interior witness using only the forward equation
on this block of the finite ordered list. This also handles x=0, where
using the first visible sheet alone need not give an interior point. -/
theorem Branch.lift_at {c : Scale} {m base r : ℝ} {p : Branch.Piece} {z : Plane}
    {f : Plane → Space} {q : Space} {i k : ℕ} (width : c.W = 2^(k+1)*c.w)
    (dom : Branch.domain r p z)
    (lo : c.H+c.U+10*c.W ≤ Branch.heightAt c.w base z)
    (hi : Branch.heightAt c.w base z < c.H+m)
    (eqn : ∀ u ∈ Branch.packet c m base k i p z, f (u,Branch.heightAt c.w base z) = q) :
    LiftAt c m f q := by
  have ht := c.scheduled_high lo _ c.pitch.1 width
  have hu : 0 < c.U := by
    have := c.positive.1
    have := c.positive.2.1
    unfold Scale.U
    positivity
  obtain ⟨a,b⟩ := Branch.width_bounds c i dom
  refine .routed ht a b (by linarith [c.positive.2.1]) hi ?_
  intro u tr paper
  exact eqn u ((Branch.packet_iff ht dom u).mpr ⟨tr,paper⟩)

end
end Origamizer

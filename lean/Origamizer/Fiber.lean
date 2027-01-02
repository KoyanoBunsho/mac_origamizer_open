import Origamizer.Layers

/-! Geometry of all layers after any number of halvings. The input width
is 2^j w. An equality of paper coordinates at a width end is an actual
connection, so the packet matchings can be derived from the map. -/
namespace Origamizer.Layers
noncomputable section

def pack : ℕ → ℝ → ℝ → ℝ
  | 0, _, u => u
  | j+1, w, u => w - |w-pack j (2*w) u|

def source : ℕ → ℝ → ℝ → ℕ → ℝ
  | 0, _, x, _ => x
  | j+1, w, x, a => if a < 2^j then source j (2*w) x a
      else source j (2*w) (2*w-x) (2^(j+1)-1-a)

theorem rank_eq (j : ℕ) (w x : ℝ) (a : ℕ) (ha : a < (layers j w x).length) :
    (layers j w x)[a] = source j w x a := by
  induction j generalizing w x a with
  | zero =>
    simp [layers] at ha
    simp [layers,source,show a=0 by omega]
  | succ j ih =>
    rw [source]
    simp only [layers]
    split
    · rename_i h
      rw [List.getElem_append_left (by rw [count]; exact h),ih]
    · rename_i h
      rw [List.getElem_append_right (by rw [count]; omega), List.getElem_reverse, ih]
      congr 1
      rw [count,count,pow_succ]
      omega

theorem pack_source (j : ℕ) {w x : ℝ} (hx : 0 ≤ x) (hw : x ≤ w) (a : ℕ) :
    pack j w (source j w x a) = x := by
  induction j generalizing w x a with
  | zero => rfl
  | succ j ih =>
    rw [pack,source]
    split
    · rw [ih hx (by linarith),abs_of_nonneg (by linarith : 0 ≤ w-x)]
      ring
    · rw [ih (x := 2*w-x) (by linarith) (by linarith),abs_of_nonpos (by linarith : w-(2*w-x) ≤ 0)]
      ring

theorem full_fiber (j : ℕ) {w u x : ℝ} (hx : 0 ≤ x) (hw : x ≤ w) :
    u ∈ layers j w x ↔ 0 ≤ u ∧ u ≤ (2:ℝ)^j*w ∧ pack j w u = x := by
  induction j generalizing w x with
  | zero =>
    simp [layers,pack]
    exact ⟨by rintro rfl; exact ⟨hx,hw,rfl⟩, fun h => h.2.2⟩
  | succ j ih =>
    rw [layers,List.mem_append,List.mem_reverse,
      ih hx (by linarith),ih (x := 2*w-x) (by linarith) (by linarith),pack,pow_succ,mul_assoc]
    generalize pack j (2*w) u = t
    rcases le_total t w with h|h
    · rw [abs_of_nonneg (by linarith : 0 ≤ w-t)]
      constructor
      · rintro (⟨a,b,e⟩|⟨a,b,e⟩) <;> exact ⟨a,b,by linarith⟩
      · rintro ⟨a,b,e⟩
        exact Or.inl ⟨a,b,by linarith⟩
    · rw [abs_of_nonpos (by linarith : w-t ≤ 0)]
      constructor
      · rintro (⟨a,b,e⟩|⟨a,b,e⟩) <;> exact ⟨a,b,by linarith⟩
      · rintro ⟨a,b,e⟩
        exact Or.inr ⟨a,b,by linarith⟩

/-- The two original boundary matchings are exact, also at the corners
of a bundle. Interior points have no repeated paper preimages. -/
theorem pairing (j : ℕ) {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hx' : x ≤ w)
    {a b : ℕ} (hab : a < b) (hb : b < 2^j) :
    source j w x a = source j w x b ↔
    (x = 0 ∧ inherited j a b) ∨ (x = w ∧ newEdge j a b) := by
  induction j generalizing w x a b with
  | zero => simp at hb; omega
  | succ j ih =>
    have pw : 2^(j+1) = 2^j+2^j := by rw [pow_succ,mul_two]
    have hw' : 0 < 2*w := by linarith
    rw [source,source,newEdge,inherited]
    by_cases h : b < 2^j
    · rw [if_pos (hab.trans h), if_pos h, ih hw' hx (by linarith) hab h]
      have hn : x ≠ 2*w := by linarith
      have he : ¬a+b+1=2^(j+1) := by omega
      simp [hn,he,h,not_le.mpr (hab.trans h)]
    rw [if_neg h]
    by_cases h' : a < 2^j
    · rw [if_pos h']
      have hj : 2^(j+1)-1-b < 2^j := by omega
      constructor
      · intro e
        have eq := congrArg (pack j (2*w)) e
        rw [pack_source j hx (by linarith),pack_source j
          (show 0 ≤ 2*w-x by linarith) (by linarith)] at eq
        have ex : x = w := by linarith
        have er : a = 2^(j+1)-1-b := by
          rw [show 2*w-x=x by linarith] at e
          rcases lt_trichotomy a (2^(j+1)-1-b) with hlt|he|hgt
          · have := (ih hw' hx (by linarith) hlt hj).mp e
            rcases this with hh|hh <;> exfalso <;> linarith [hh.1]
          · exact he
          · have := (ih hw' hx (by linarith) hgt h').mp e.symm
            rcases this with hh|hh <;> exfalso <;> linarith [hh.1]
        exact Or.inr ⟨ex,h',by omega⟩
      · rintro (⟨_,he⟩|⟨ex,_,he⟩)
        · rcases he with he|he <;> omega
        · rw [show 2*w-x=x by linarith,show 2^(j+1)-1-b=a by omega]
    rw [if_neg h',eq_comm,ih hw' (show 0 ≤ 2*w-x by linarith) (by linarith)
      (by omega) (by omega)]
    have hz : 2*w-x ≠ 0 := by linarith
    have he : 2*w-x = 2*w ↔ x=0 := by constructor <;> intro h₀ <;> linarith
    simp [hz,he,h,h',hb,le_of_not_gt h']

end
end Origamizer.Layers

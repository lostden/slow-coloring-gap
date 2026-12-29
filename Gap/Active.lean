module
public import Gap.Adjacent

/-! Location of active states and the indices available on either side. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

structure Active (j r s : ℕ) : Prop where
  tier : 8 ≤ j
  large : level j ≤ 16*r
  low : 64*spread j ≤ s
  first : r ≤ level j
  second : s ≤ level j

lemma Active.pos (h : Active j r s) : 0 < r := by
  have := h.large
  have := level_pos (j := j) (by have := h.tier; omega)
  omega

lemma Active.range (h : Active j r s) :
    64*mesh j ≤ coord j r s ∧ coord j r s ≤ 16 * mesh j ^ 2 := by
  have a : (0:ℝ) < r := by exact_mod_cast h.pos
  have q := mesh_pos j
  have e := grid_id j
  constructor
  · have l : 64*(spread j:ℝ) ≤ s := by exact_mod_cast h.low
    have t : (r:ℝ) ≤ level j := by exact_mod_cast h.first
    have w : 64*(r:ℝ) ≤ mesh j*s := by
      linarith [mul_le_mul_of_nonneg_left l q.le]
    exact (le_div_iff₀ a).mpr (by linarith [mul_le_mul_of_nonneg_left w q.le])
  · have u : (s:ℝ) ≤ 16*(r:ℝ) := by exact_mod_cast (h.second.trans h.large)
    exact (div_le_iff₀ a).mpr (by linarith [mul_le_mul_of_nonneg_left u (sq_nonneg (mesh j))])

lemma Active.cell (h : Active j r s) :
    ∃ i, Valid j i ∧ Cell j i (coord j r s) := by
  have a : 1 ≤ (side j:ℝ) := by exact_mod_cast side_pos j
  apply cell_exists h.tier
  · apply le_trans _ h.range.1
    unfold mesh
    nlinarith
  · rw [← mesh_sq]
    exact h.range.2

lemma Active.inside (h : Active j r s) (v : Valid j i) (c : Cell j i (coord j r s)) :
    side j ≤ i ∧ Valid j (i-1) ∧ Valid j (i+1) := by
  have l : side j ≤ i := by
    have a := h.range.1.trans (cell_limits h.tier v c).1
    unfold mesh at a
    have b : 64*side j ^ 2 ≤ 16*i^2 := by exact_mod_cast a
    by_contra! w
    nlinarith
  have sh := side_size h.tier
  obtain ⟨m,_,w,d,_⟩ := band_info h.tier v c
  have e := d.trans h.range.2
  rw [mesh_sq] at e
  have f : m^4 ≤ 16*side j^4 := by exact_mod_cast e
  have g : m ≤ 2*side j := by
    by_contra! k
    have t : (2*side j)^2 < m^2 := by nlinarith
    have u : ((2*side j)^2)^2 < (m^2)^2 := by nlinarith
    linarith
  have w' := (mem_Ico.mp w).2
  obtain ⟨u,t⟩ := v
  refine ⟨l,⟨by omega,by omega⟩,by omega,?_⟩
  have z : (m+1)^2 < (3*side j+1)^2 := by nlinarith
  omega

lemma Active.product (h : Active j r s) (v : Valid j i) (c : Cell j i (coord j r s)) :
    coord j r s ≤ 16*mesh j*i := by
  rcases le_total (i:ℝ) (mesh j) with a|a
  · exact le_trans (cell_limits h.tier v c).1
      (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
  · exact le_trans h.range.2 (by nlinarith [mesh_pos j])

end Gap

module
public import Gap.Active

/-! Both marks are positive and each child remains above the lower cutoff. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

lemma level_spacing (p : 8 ≤ j) : 32*spread j ≤ level j ∧ 32*side j^2 ≤ level j := by
  rw [← level_eq j]
  have b := side_size p
  have c := side_in_spread (j := j) (by omega)
  exact ⟨by rw [mul_comm 32]; exact Nat.mul_le_mul_left _ (by nlinarith),
    Nat.mul_le_mul_right _ (by omega)⟩

lemma Active.remain (h : Active j r s) (l : a ≤ side j^2) :
    a ≤ r ∧ level j ≤ 32*(r-a) ∧ spread j ≤ r-a := by
  have := h.large
  have := level_spacing h.tier
  omega

lemma Active.small_index (h : Active j r s) (v : Valid j i) (c : Cell j i (coord j r s)) :
    2*i ≤ s := by
  have r0 := h.pos
  have p := h.tier
  have t := side_in_spread (j := j) (by omega)
  have low := h.low
  have a := (cell_limits p v c).2
  have e : (i:ℝ)^2 * r ≤ 16 * mesh j ^ 2 * s := by
    linarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) r),coord_id j s r0]
  have b : (i:ℝ)^2 * level j ≤ 256 * mesh j ^ 2 * s := by
    have u : (level j:ℝ) ≤ 16 * (r:ℝ) := by exact_mod_cast h.large
    linarith [mul_le_mul_of_nonneg_left u (sq_nonneg (i:ℝ))]
  rw [← grid_id] at b
  have f : (i:ℝ)^2 * spread j ≤ 256 * mesh j * s := by
    apply (mul_le_mul_iff_left₀ (mesh_pos j)).mp
    linarith
  unfold mesh at f
  have d : i^2 * spread j ≤ 256 * side j ^ 2 * s := by exact_mod_cast f
  have g : 1024 * side j ^ 2 ≤ s*spread j := by
    have u : 16*side j ≤ spread j := by omega
    have b : 64*side j ≤ s := by omega
    linarith [Nat.mul_le_mul b u]
  have z : 4*i^2 ≤ s^2 := by
    apply Nat.le_of_mul_le_mul_right _ (spread_pos (j := j) (by omega))
    linarith [Nat.mul_le_mul_right s g]
  by_contra! q
  nlinarith

structure Marks (j i r s a b : ℕ) : Prop where
  pa : 0 < a
  ha : a ≤ r
  pb : 0 < b
  hb : b ≤ s
  lowr : spread j ≤ r-a
  lows : spread j ≤ s-b
  range : level j ≤ 32*(r-a)
  deneq : a = den (side j) i
  left : (i:ℝ)*a ≤ mesh j*b + 4*a
  right : mesh j*b + 2*a ≤ (i:ℝ)*a

lemma Active.marks (h : Active j r s) (v : Valid j i) (c : Cell j i (coord j r s)) :
    ∃ a b, Marks j i r s a b := by
  have p := side_size h.tier
  obtain ⟨b,pb,x,y⟩ := den_mark (by omega : 8 ≤ side j) (h.inside v c).1
  have d := den_max (side_pos j) i
  have z := h.remain d
  have bi : b ≤ i := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (side_pos j) 2)
    linarith [Nat.mul_le_mul_left i d]
  have := h.small_index v c
  have := h.low
  refine ⟨_,b,den_pos _ _,z.1,pb,by omega,z.2.2,by omega,z.2.1,rfl,?_,?_⟩
  · unfold mesh
    exact_mod_cast x
  · unfold mesh
    exact_mod_cast y

end Gap

module
public import Gap.Transport

/-! Stopping at a small part using the unbalanced score bound. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

lemma small_harmonic (p : 8 ≤ j) (h : s ≤ level j) :
    harmonic s ≤ 8*(j:ℝ) := by
  have a := (harmonic_mono (h.trans (level_upper j))).trans (harmonic_pow _)
  have b : (8:ℝ) ≤ j := by exact_mod_cast p
  push_cast at a
  linarith

lemma scale_ratio (p : 8 ≤ j) (u : r ≤ level j) (l : spread j ≤ s) :
    scale r / scale s ≤ (side j:ℝ) := by
  have e := spread_pos (j := j) (by omega)
  have a : 0 < scale s := (weight_pos (by omega : 0 < s)).trans_le (weight_upper _)
  have b : (r:ℝ) ≤ (s:ℝ)*(side j:ℝ)^2 := by
    have w : r ≤ s*side j ^ 2 := le_trans u
      (by rw [←level_eq]; exact Nat.mul_le_mul_right _ l)
    exact_mod_cast w
  apply (div_le_iff₀ a).mpr
  have y : scale r ^ 2 ≤ ((side j:ℝ)*scale s)^2 := by
    rw [scale_sq,mul_pow,scale_sq]
    linarith
  have t : 0 ≤ (side j:ℝ)*scale s := by positivity
  nlinarith [scale_nn r]

lemma small_bound (p : 8 ≤ j) (u : r ≤ level j) (l : spread j ≤ s)
    (t : s ≤ 64*spread j) :
    target r s ≤ (excess r s:ℝ)+80*spread j := by
  have f := spread_pos (j := j) (by omega)
  have d : s ≤ level j := by
    rw [← level_eq j]
    exact t.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by have := side_size p; nlinarith))
  have a := small_harmonic p d
  have b : (8:ℝ) ≤ j := by exact_mod_cast p
  have c : (s:ℝ) ≤ 64*spread j := by exact_mod_cast t
  have z : (j:ℝ)*side j ≤ spread j := by exact_mod_cast j_in_spread j
  have y : (1:ℝ) ≤ side j := by exact_mod_cast side_pos j
  have nn : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have q : scale r / scale s * (harmonic s / 4 + 3/2) ≤ 3*spread j := by
    have h := mul_le_mul_of_nonneg_left (by linarith : harmonic s/4 + 3/2 ≤ 3*j)
      (div_nonneg (scale_nn r) (scale_nn s))
    have w := mul_le_mul_of_nonneg_right (scale_ratio p u l) (by positivity : (0:ℝ) ≤ 3*j)
    linarith
  linarith [skew (r := r) (by omega : 0 < s),mul_le_mul_of_nonneg_left y nn]

end Gap

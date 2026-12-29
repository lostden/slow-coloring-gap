module
public import Gap.Powers

/-! The discrete exponential used by Painter is shallow throughout the central range. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

def sep (r s : ℕ) := r-s+(s-r)
noncomputable def rateAt (j : ℕ) : ℝ := 1/(4*C*((side j:ℝ)^2))
noncomputable def slope (j t : ℕ) : ℝ := rateAt j*(1+rateAt j)^t
noncomputable def wall (j r s : ℕ) : ℝ :=
  rateAt j*((r:ℝ)+s)/256 + (1+rateAt j)^(sep r s) - 1

lemma sep_sq (r s : ℕ) : (sep r s:ℝ)^2 = ((r:ℝ)-s)^2 := by
  unfold sep
  rcases le_total r s with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]

lemma wall_symm (j r s : ℕ) : wall j r s = wall j s r := by
  unfold wall sep
  rw [add_comm (r:ℝ),add_comm (r-s)]

lemma rate_pos (j : ℕ) : 0 < rateAt j := by
  have := side_pos j
  have := C_pos
  unfold rateAt
  positivity

lemma rate_limit (j : ℕ) : 1024*rateAt j*side j^2 ≤ 1 := by
  have := side_pos j
  have z : (C:ℝ) = 1073741824 := by exact_mod_cast big_C.symm
  unfold rateAt
  rw [z]
  field_simp
  norm_num

lemma rate_small (j : ℕ) : rateAt j ≤ 1 := by
  have r := rate_pos j
  have u : (1:ℝ) ≤ side j := by exact_mod_cast side_pos j
  have q := mul_le_mul_of_nonneg_left (show 1 ≤ (side j:ℝ)^2 by nlinarith) r.le
  linarith [rate_limit j]

lemma exp_limit (p : t ≤ tube j) : (1+rateAt j)^t ≤ (side j:ℝ) := by
  have c := C_pos
  have h := side_pos j
  have r := (rate_pos j).le
  have z : (↑(C*side j^2):ℝ)*rateAt j ≤ 1/2 := by
    unfold rateAt
    push_cast
    field_simp
    norm_num
  refine (pow_step r p).trans ?_
  rw [show tube j = C*side j^2*j by unfold tube; ring,pow_mul]
  have := pow_le_pow_left₀ (by positivity) (pow_bounded r z) j
  simpa only [side,Nat.cast_pow,Nat.cast_ofNat] using this

lemma slope_good (p : t ≤ tube j) :
    rateAt j ≤ slope j t ∧ slope j t ≤ 1/8 ∧ 1024 * (slope j t)^2 ≤ rateAt j := by
  have r := rate_pos j
  have d := rate_small j
  have m := unit_pow r.le t
  have e := exp_limit p
  have n : rateAt j ≤ slope j t := by unfold slope; nlinarith
  have a : 1024*(slope j t)^2 ≤ rateAt j := by
    have q := mul_self_le_mul_self (show 0 ≤ (1+rateAt j)^t by positivity) e
    have h := mul_le_mul_of_nonneg_left q (sq_nonneg (rateAt j))
    have l := mul_le_mul_of_nonneg_right (rate_limit j) r.le
    unfold slope
    linarith
  exact ⟨n,by nlinarith,a⟩

lemma rate_level (j : ℕ) : rateAt j * level j = (j:ℝ)*side j/4 := by
  have := C_pos
  have := side_pos j
  unfold level rateAt
  push_cast
  field_simp

end Gap

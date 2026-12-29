module
public import Gap.Shape

/-! Inside the central range the exponential barrier is lower than the guaranteed outside deficit. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

lemma outside_gap (p : 0 < j) (u : r ≤ level j) (v : s ≤ level j) (t : tube j ≤ sep r s) :
    (spread j:ℝ)/4 ≤ deficit r s := by
  have z : (0:ℝ) < level j := by exact_mod_cast level_pos p
  have a := baseline (by exact_mod_cast u : (r:ℝ) ≤ level j)
    (by exact_mod_cast v : (s:ℝ) ≤ level j)
  have b : (tube j:ℝ)^2 ≤ (sep r s : ℝ)^2 := by
    exact_mod_cast Nat.pow_le_pow_left t 2
  have e : (tube j:ℝ)^2 = (level j:ℝ)*spread j := by exact_mod_cast tube_eq j
  rw [sep_sq,e] at b
  apply le_of_mul_le_mul_left _ z
  linarith

lemma wall_low (p : 0 < j) (u : r ≤ level j) (v : s ≤ level j) (t : sep r s ≤ tube j) :
    wall j r s ≤ (spread j:ℝ)/16 := by
  have q : (r:ℝ)+s ≤ 2*(level j:ℝ) := by
    exact_mod_cast (show r+s ≤ 2 * level j by omega)
  have e := mul_le_mul_of_nonneg_left q (rate_pos j).le
  have a : 64 * (side j:ℝ) ≤ spread j := by exact_mod_cast side_in_spread p
  have b : (j:ℝ)*side j ≤ spread j := by exact_mod_cast j_in_spread j
  unfold wall
  linarith [rate_level j,exp_limit t,show (0:ℝ) ≤ spread j by positivity]

lemma wall_base (t : sep r s ≤ tube j) : wall j r s ≤ (r:ℝ) + s := by
  have a := pow_diff (rate_pos j).le (sep r s)
  have h := (slope_good t).2.1
  have b : (sep r s:ℝ) ≤ (r:ℝ)+s := by
    exact_mod_cast (show sep r s ≤ r+s by unfold sep; omega)
  have e := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (sep r s))
  have f := mul_le_mul_of_nonneg_right (rate_small j)
    (add_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s))
  unfold slope at e
  unfold wall
  linarith [show (0:ℝ) ≤ r by positivity,show (0:ℝ) ≤ s by positivity]

lemma slope_budget {d p a b : ℝ} (h : 0 < d) (p0 : d ≤ p) (u : p ≤ 1/8) (v : 1024*p^2 ≤ d)
    (t : 1 ≤ a-b) (k : a-b < 2*p*a) (y : 0 ≤ b) :
    d/256*(a+b)+p*(a-b) ≤ b*(b-1)*p*d/2 := by
  have nz : 0 < p := by linarith
  have ap : 0 < a := by linarith
  have ma : 4 ≤ a := by nlinarith
  have mb : a/2 ≤ b := by nlinarith
  have ma' : a/4 ≤ b-1 := by linarith
  have prod := mul_le_mul mb ma' (by linarith : 0 ≤ a/4) y
  have prod' := mul_le_mul_of_nonneg_right prod (mul_nonneg nz.le h.le)
  have lt := mul_le_mul_of_nonneg_right k.le nz.le
  have s := mul_le_mul_of_nonneg_right v ap.le
  have big := mul_le_mul_of_nonneg_right (show 1 ≤ 2*p*a by linarith) (mul_nonneg ap.le h.le)
  have eq := mul_le_mul_of_nonneg_left (show b ≤ a by linarith) h.le
  linarith [mul_pos ap h]

end Gap

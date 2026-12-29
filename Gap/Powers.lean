module
public import Gap.Tier

/-! Two elementary inequalities on powers, including the quadratic term. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {d : ℝ}

lemma lin_pow (p : 0 ≤ d) (n : ℕ) : 1+n*d ≤ (1+d)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1+d) n,Nat.cast_add,Nat.cast_one]
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+d by linarith)
    linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg d)]

lemma quad_pow (p : 0 ≤ d) (n : ℕ) :
    1+n*d+n*((n:ℝ)-1)*d^2/2 ≤ (1+d)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1+d) n,Nat.cast_add,Nat.cast_one]
    have h := mul_le_mul_of_nonneg_right (lin_pow p n) p
    linarith

lemma unit_pow (p : 0 ≤ d) (n : ℕ) : 1 ≤ (1+d)^n :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) p)) (lin_pow p n)

lemma pow_step (p : 0 ≤ d) (w : n ≤ m) : (1+d)^n ≤ (1+d)^m :=
  pow_le_pow_right₀ (by linarith) w

lemma pow_diff (p : 0 ≤ d) (n : ℕ) :
    (1+d)^n - 1 ≤ n*d*(1+d)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+d by linarith)
    have j := mul_le_mul_of_nonneg_left (unit_pow p (n+1)) p
    rw [pow_succ (1+d) n,Nat.cast_add,Nat.cast_one]
    rw [pow_succ] at j
    linarith

lemma pow_fall (p : 0 ≤ d) (w : n ≤ m+a) :
    (1+d)^n - a*(d*(1+d)^n) ≤ (1+d)^m := by
  by_cases h : n ≤ m
  · have z := unit_pow p n
    exact le_trans (sub_le_self _ (by positivity)) (pow_step p h)
  have t := pow_diff p (n-m)
  have u := unit_pow p m
  have v := mul_le_mul_of_nonneg_right t (show 0 ≤ (1+d)^m by linarith)
  have q : (↑(n-m):ℝ) ≤ a := by exact_mod_cast (show n-m ≤ a by omega)
  have r := mul_le_mul_of_nonneg_right q (show 0 ≤ d*(1+d)^n by positivity)
  rw [sub_mul,mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : m ≤ n)] at v
  linarith

lemma pow_bounded (p : 0 ≤ d) (w : (n:ℝ)*d ≤ 1/2) :
    (1+d)^n ≤ 2 := by
  have a := pow_diff p n
  have b := mul_le_mul_of_nonneg_right w (show 0 ≤ (1+d)^n by positivity)
  linarith

end Gap

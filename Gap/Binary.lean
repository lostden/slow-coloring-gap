module
public import Gap.Lister
public import Gap.Painter
public import Mathlib.Data.Nat.Log

/-! Passing from scales to an explicit bound using the binary length of the part size. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

lemma covered (p : level 1 ≤ n) :
    ∃ j, 1 ≤ j ∧ n ≤ level j ∧ level j ≤ 16*n := by
  have e : ∃ j, n ≤ level j := by
    have w := lower_side (n+1)
    have t := side_in_spread (by omega : 0 < n+1)
    exact ⟨n+1,le_trans (by omega) (spread_level _)⟩
  classical
  let j := Nat.find e
  have h : n ≤ level j := Nat.find_spec e
  have q : 1 ≤ j := by
    by_contra! z
    rw [show j = 0 by omega] at h
    have := (by decide : level 0 < level 1)
    omega
  refine ⟨j,q,h,?_⟩
  by_cases a : j=1
  · rw [a]
    omega
  have t : level (j-1) < n := lt_of_not_ge (Nat.find_min e (by change j-1 < j; omega))
  have r := (level_ratio (j := j-1) (by omega)).2
  rw [Nat.sub_add_cancel q] at r
  omega

lemma log_up (p : 1 ≤ j) (a : n ≤ level j) : Nat.log 2 n+1 ≤ 35*j := by
  have w := Nat.log_mono_right (b := 2) (a.trans (level_upper j))
  rw [Nat.log_pow (by decide)] at w
  omega

lemma log_down (p : 1 ≤ j) (a : level j ≤ 16*n) : j ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  have t := side_in_spread p
  have w := spread_level j
  change side j ≤ n
  omega

lemma positive_short (h : 0 < n) (l : n ≤ level 1) : 1 ≤ deficit n n := by
  have z := wall_bound (by decide : 0 < 1) l l (by simp [sep])
  unfold wall at z
  rw [show sep n n = 0 by simp [sep],pow_zero] at z
  have e : 0 < deficit n n := by
    have a := rate_pos 1
    linarith [show (0:ℝ) < rateAt 1 * n by positivity]
  unfold deficit at *
  have w : (excess n n:ℝ) < (n:ℝ)+n := by linarith
  have f : excess n n < n+n := by exact_mod_cast w
  have a : (excess n n:ℝ)+1 ≤ (n:ℝ)+n := by exact_mod_cast (show excess n n+1 ≤ n+n by omega)
  linarith

lemma spread_cube (j : ℕ) : spread j ^ 3 = C^2*j^2*level j := by
  unfold spread level
  ring

lemma level_paid (a : n ≤ level j) (q : 1 ≤ j) :
    n*(Nat.log 2 n+1)^2 ≤ 2^42*(j*side j)^3 := by
  have u := Nat.mul_le_mul a (Nat.pow_le_pow_left (log_up q a) 2)
  refine u.trans ?_
  unfold level C
  linarith [show 0 ≤ j^3 * side j^3 by omega]

lemma paid_level (a : level j ≤ 16*n) (q : 1 ≤ j) :
    (131072 * spread j)^3 ≤ 2^115 * n * (Nat.log 2 n + 1)^2 := by
  rw [mul_pow,spread_cube]
  have l : j ≤ Nat.log 2 n+1 := (log_down q a).trans (by omega)
  have t := Nat.mul_le_mul (Nat.pow_le_pow_left l 2) a
  unfold C at *
  linarith

end Gap

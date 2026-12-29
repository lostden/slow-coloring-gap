module
public import Gap.Mass
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals

/-! Allocating a minimum width to each slope. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

noncomputable def reserve (j i : ℕ) : ℝ :=
  1024 * (side j:ℝ)^2 * ((i:ℝ)+2) * nearby (side j) i / level j

lemma reserve_pos (p : 0 < j) (i : ℕ) : 0 < reserve j i := by
  have g : 0 < nearby (side j) i := by
    unfold nearby
    have := den_pos (side j) i
    omega
  have := side_pos j
  have := level_pos p
  unfold reserve
  positivity

lemma total_raw (p : 8 ≤ j) (u : 1 ≤ m) (v : m ≤ 3*side j) :
    (∑ i ∈ band m, 1024 * side j ^ 2 * (i+2) * nearby (side j) i)*16
    ≤ level j * m^3 := by
  have first (i : ℕ) (h : i ∈ band m) : 1024 * side j ^ 2 * (i+2) * nearby (side j) i ≤
      1024 * side j ^ 2 * (5*m^2) * nearby (side j) i := by
    have a := (mem_Ico.mp h).2
    have b : i+2 ≤ 5*m^2 := by nlinarith
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b)
  have h := sum_le_sum first
  rw [← mul_sum] at h
  have a := h.trans (Nat.mul_le_mul_left _ (nearby_total p u v))
  refine (Nat.mul_le_mul_right 16 a).trans ?_
  have big : 16*1024*5*360 ≤ C := by decide
  have h := Nat.mul_le_mul_right (j * side j ^ 3 * m ^ 3) big
  unfold level
  linarith

lemma reserve_total (p : 8 ≤ j) (u : 1 ≤ m) (v : m ≤ 3*side j) :
    (∑ i ∈ band m, reserve j i)*16 ≤ ((m:ℝ)+1)^4 - (m:ℝ)^4 := by
  have a : (0:ℝ) < level j := by exact_mod_cast level_pos (j := j) (by omega)
  have h : (∑ i ∈ band m, 1024 * (side j:ℝ)^2 * ((i:ℝ)+2) * nearby (side j) i)*16
      ≤ (level j:ℝ) * (m:ℝ)^3 := by exact_mod_cast total_raw p u v
  unfold reserve
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv]
  have h' : (m:ℝ)^3 ≤ ((m:ℝ)+1)^4 - (m:ℝ)^4 := by
    linarith [show 0 ≤ (m:ℝ)^3 by positivity,sq_nonneg (m:ℝ),
      show (0:ℝ) ≤ m by positivity]
  refine le_trans ?_ h'
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ a).mpr (by linarith)

lemma mem_band : i ∈ band m ↔ Nat.sqrt i = m := by
  unfold band
  rw [mem_Ico,eq_comm,Nat.eq_sqrt']

lemma index_bounds (h : i ∈ band m) (u : 1 ≤ m) :
    1 ≤ i ∧ (m+1)^2 ≤ 4*i := by
  have t := (mem_Ico.mp h).1
  constructor <;> nlinarith

end Gap

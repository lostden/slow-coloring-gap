module
public import Gap.Reply

/-! Painter's deficit estimate on each dyadic range. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

lemma wall_bound (p : 0 < j) (u : r ≤ level j) (v : s ≤ level j) (t : sep r s ≤ tube j) :
    wall j r s ≤ deficit r s := by
  generalize eq : r+s = n
  induction n using Nat.strong_induction_on generalizing r s with
  | h n ih =>
    by_cases k : excess r s = 0
    · rw [deficit,k,Nat.cast_zero,sub_zero]
      exact wall_base t
    obtain ⟨a,pa,ha,b,pb,hb,ll,rr⟩ := best (r := r) (s := s) (by omega)
    have l : deficit (r-a) s + a - b ≤ deficit r s := by
      have h : (excess r s:ℝ) ≤ (excess (r-a) s:ℝ) + b := by exact_mod_cast ll
      unfold deficit
      rw [Nat.cast_sub ha]
      linarith
    have h : deficit r (s-b) + b - a ≤ deficit r s := by
      have w : (excess r s:ℝ) ≤ (excess r (s-b):ℝ) + a := by exact_mod_cast rr
      unfold deficit
      rw [Nat.cast_sub hb]
      linarith
    have spos : (0:ℝ) ≤ spread j := Nat.cast_nonneg _
    have sm := wall_low p u v t
    rcases wall_reply ha hb t with x|x
    · by_cases d : sep (r-a) s ≤ tube j
      · have := ih (r-a+s) (by omega) (by omega : r-a ≤ level j) v d rfl
        linarith
      · have far := outside_gap p (by omega : r-a ≤ level j) v (le_of_not_ge d)
        linarith [deficit_nn r (s-b)]
    · by_cases d : sep r (s-b) ≤ tube j
      · have := ih (r+(s-b)) (by omega) u (by omega : s-b ≤ level j) d rfl
        linarith
      · have far := outside_gap p u (by omega : s-b ≤ level j) (le_of_not_ge d)
        linarith [deficit_nn (r-a) s]

theorem lower_tier (jp : 0 < j) (lo : level j ≤ 16*n) (hi : n ≤ level j) :
    (j:ℝ)*side j / 8192 ≤ deficit n n := by
  have e := wall_bound jp hi hi (by simp [sep])
  unfold wall at e
  rw [show sep n n = 0 by simp [sep],pow_zero] at e
  have a : (level j:ℝ) ≤ 16*(n:ℝ) := by exact_mod_cast lo
  have r := mul_le_mul_of_nonneg_left a (rate_pos j).le
  linarith [rate_level j]

end Gap

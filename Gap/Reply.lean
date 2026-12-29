module
public import Gap.Pay

/-! For any pair of positive mark sizes, Painter has a reply that preserves the barrier. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

lemma wall_outward (u : r ≤ s) (p : a ≤ r) :
    wall j r s ≤ wall j (r-a) s := by
  have l := lin_pow (rate_pos j).le a
  have m := unit_pow (rate_pos j).le (sep r s)
  have h := mul_le_mul_of_nonneg_left l (show 0 ≤ (1+rateAt j)^sep r s by linarith)
  have t := mul_le_mul_of_nonneg_right m
    (mul_nonneg (Nat.cast_nonneg a) (rate_pos j).le)
  have d : sep (r-a) s = sep r s + a := by unfold sep; omega
  unfold wall
  rw [d,pow_add,Nat.cast_sub p]
  linarith [mul_nonneg (Nat.cast_nonneg a) (rate_pos j).le]

lemma wall_fall (p : a ≤ r) :
    wall j r s - a * (slope j (sep r s) + rateAt j / 256) ≤ wall j (r-a) s := by
  have u : sep r s ≤ sep (r-a) s + a := by unfold sep; omega
  have h := pow_fall (rate_pos j).le u
  unfold wall slope
  rw [Nat.cast_sub p]
  linarith

lemma wall_rise (u : s ≤ r) (p : b ≤ s) :
    wall j r s + b * (slope j (sep r s) - rateAt j / 256)
      + b*((b:ℝ)-1)*slope j (sep r s)*rateAt j / 2 ≤ wall j r (s-b) := by
  have l := quad_pow (rate_pos j).le b
  have m := unit_pow (rate_pos j).le (sep r s)
  have h := mul_le_mul_of_nonneg_left l (show 0 ≤ (1+rateAt j)^sep r s by linarith)
  have d : sep r (s-b) = sep r s + b := by unfold sep; omega
  unfold wall slope
  rw [d,pow_add,Nat.cast_sub p]
  linarith

lemma reply_ordered (p : a ≤ r) (q : b ≤ s) (t : sep r s ≤ tube j) (w : b ≤ a) :
    wall j r s ≤ wall j (r-a) s + a - b ∨ wall j r s ≤ wall j r (s-b) + b - a := by
  have wn : (b:ℝ) ≤ a := by exact_mod_cast w
  by_cases u : r ≤ s
  · left
    linarith [wall_outward (j := j) u p]
  have z : s ≤ r := by omega
  by_cases e : a = b
  · right
    subst a
    rw [add_sub_cancel_right,wall_symm j r s,wall_symm j r (s-b)]
    exact wall_outward z q
  have strict : (1:ℝ) ≤ (a:ℝ)-b := by
    have : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
    linarith
  obtain ⟨m,h,k⟩ := slope_good t
  have d := rate_pos j
  have g := wall_fall (j := j) (s := s) p
  by_cases l : (a:ℝ)-b < 2*slope j (sep r s)*a
  · have b' := slope_budget d m h k strict l (Nat.cast_nonneg _)
    have a' := wall_rise (j := j) z q
    by_cases y : wall j r s ≤ wall j (r-a) s + a - b
    · exact .inl y
    · exact .inr (by linarith)
  · have y := mul_le_mul_of_nonneg_right
      (show slope j (sep r s)+rateAt j/256 ≤ 2*slope j (sep r s) by linarith)
      (Nat.cast_nonneg a)
    exact .inl (by linarith)

lemma wall_reply (p : a ≤ r) (q : b ≤ s) (t : sep r s ≤ tube j) :
    wall j r s ≤ wall j (r-a) s + a - b ∨ wall j r s ≤ wall j r (s-b) + b - a := by
  rcases le_total b a with w|w
  · exact reply_ordered p q t w
  have h := reply_ordered q p (j := j) (by unfold sep at *; omega) w
  rw [wall_symm j s r,wall_symm j (s-b) r,wall_symm j s (r-a)] at h
  exact h.symm

end Gap

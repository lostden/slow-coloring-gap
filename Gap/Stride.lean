module
public import Gap.Order

/-! The exponential barrier also works when the two step lengths have different integer multipliers. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {p q : ℕ}

lemma stride_ordered (pp : 0 < p) (qp : 0 < q) (u : p*a ≤ r) (v : q*b ≤ s)
    (t : sep r s ≤ tube j) (w : b ≤ a) :
    wall j r s ≤ wall j (r-p*a) s + p*((a:ℝ)-b) ∨
    wall j r s ≤ wall j r (s-q*b) + q*((b:ℝ)-a) := by
  have pn : (0:ℝ) < p := by exact_mod_cast pp
  have qn : (0:ℝ) < q := by exact_mod_cast qp
  have wn : (b:ℝ) ≤ a := by exact_mod_cast w
  by_cases l : r ≤ s
  · left
    linarith [wall_outward (j := j) l u,mul_le_mul_of_nonneg_left wn pn.le]
  have z : s ≤ r := by omega
  by_cases e : a = b
  · right
    subst a
    rw [sub_self,mul_zero,add_zero,wall_symm j r s,wall_symm j r (s-q*b)]
    exact wall_outward z v
  have strict : (1:ℝ) ≤ (a:ℝ)-b := by
    have : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
    linarith
  obtain ⟨m,h,k⟩ := slope_good t
  have d := rate_pos j
  have g := wall_fall (j := j) (s := s) u
  push_cast at g
  by_cases y : wall j r s ≤ wall j (r-p*a) s + p*((a:ℝ)-b)
  · exact .inl y
  have f : (a:ℝ)-b < a*(slope j (sep r s)+rateAt j/256) := by
    apply (mul_lt_mul_iff_right₀ pn).mp
    linarith
  have a' := mul_le_mul_of_nonneg_right
    (show slope j (sep r s)+rateAt j/256 ≤ 2*slope j (sep r s) by linarith)
    (Nat.cast_nonneg a)
  have c : (a:ℝ)-b < 2*slope j (sep r s)*a := by linarith
  have e' := slope_budget d m h k strict c (Nat.cast_nonneg _)
  have gain : 0 ≤ (b:ℝ)*(slope j (sep r s)-rateAt j/256)
      + b*((b:ℝ)-1)*slope j (sep r s)*rateAt j/2 + ((b:ℝ)-a) := by linarith
  have y' := wall_rise (j := j) z v
  push_cast at y'
  have t' : (b:ℝ) ≤ (q:ℝ)*b := by exact_mod_cast (Nat.le_mul_of_pos_left b qp)
  have n : 0 ≤ (q:ℝ)*b*slope j (sep r s)*rateAt j := by
    have := d.trans_le m
    positivity
  exact .inr (by linarith [mul_nonneg qn.le gain,mul_le_mul_of_nonneg_right t' n])

lemma stride_reply (pp : 0 < p) (qp : 0 < q) (u : p*a ≤ r) (v : q*b ≤ s)
    (t : sep r s ≤ tube j) :
    wall j r s ≤ wall j (r-p*a) s + p*((a:ℝ)-b) ∨
    wall j r s ≤ wall j r (s-q*b) + q*((b:ℝ)-a) := by
  rcases le_total b a with w|w
  · exact stride_ordered pp qp u v t w
  have h := stride_ordered qp pp v u (j := j) (by unfold sep at *; omega) w
  rw [wall_symm j s r,wall_symm j (s-q*b) r,wall_symm j s (r-p*a)] at h
  exact h.symm

end Gap

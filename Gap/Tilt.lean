module
public import Gap.Stride

/-! A weighted deficit at a rational tangent to the square-root bound. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {p q : ℕ}

noncomputable def tilt (p q r s : ℕ) : ℝ :=
  ((p^2*r:ℕ):ℝ) + ((q^2*s:ℕ):ℝ) - (p:ℝ)*q*excess r s

lemma tilted_product (p q r s : ℕ) :
    ((p:ℝ)*q*excess r s)^2 ≤ 4*((p^2*r:ℕ):ℝ)*((q^2*s:ℕ):ℝ) := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (excess_upper r s) 2
  rw [target_sq] at h
  push_cast
  rw [mul_pow]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg ((p:ℝ)*q))]

lemma tilt_nn (p q r s : ℕ) : 0 ≤ tilt p q r s := by
  unfold tilt
  have h := tilted_product p q r s
  have a := Nat.cast_nonneg (α := ℝ) (p^2*r)
  have b := Nat.cast_nonneg (α := ℝ) (q^2*s)
  nlinarith [sq_nonneg (((p^2*r:ℕ):ℝ) - ((q^2*s:ℕ):ℝ))]

lemma tilt_outside (jp : 0 < j)
    (u : k*(p^2*r) ≤ level j) (v : k*(q^2*s) ≤ level j)
    (t : tube j ≤ sep (p^2*r) (q^2*s)) :
    (k:ℝ)*spread j / 4 ≤ tilt p q r s := by
  have n : (0:ℝ) < level j := by exact_mod_cast level_pos jp
  have a : (k:ℝ)*((p^2*r:ℕ):ℝ) ≤ level j := by exact_mod_cast u
  have b : (k:ℝ)*((q^2*s:ℕ):ℝ) ≤ level j := by exact_mod_cast v
  have h := tilt_nn p q r s
  have w : (k:ℝ)*(((p^2*r:ℕ):ℝ)+((q^2*s:ℕ):ℝ)+(p:ℝ)*q*excess r s) ≤ 4*level j := by
    have f := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h
    unfold tilt at f
    linarith
  have d : (tube j:ℝ)^2 ≤ (sep (p^2*r) (q^2*s):ℝ)^2 := by
    exact_mod_cast Nat.pow_le_pow_left t 2
  rw [sep_sq,show (tube j:ℝ)^2 = (level j:ℝ)*spread j by exact_mod_cast tube_eq j] at d
  have z := mul_le_mul_of_nonneg_right w h
  have e := mul_le_mul_of_nonneg_left (tilted_product p q r s) (Nat.cast_nonneg (α := ℝ) k)
  have f := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) k)
  apply (mul_le_mul_iff_right₀ n).mp
  unfold tilt at z ⊢
  linarith

lemma combine_exit {P D d A B : ℝ} (pp : 0 < p) (qp : 0 < q)
    (ratio : p ≤ k*q ∧ q ≤ k*p) (hp : 0 ≤ P)
    (nnA : 0 ≤ A) (nnB : 0 ≤ B)
    (ab : A+p*d ≤ D) (ba : B-q*d ≤ D)
    (out : (k:ℝ)*P/4 ≤ A ∨ (k:ℝ)*P/4 ≤ B) : P/16 ≤ D := by
  have u : (0:ℝ) < p := by exact_mod_cast pp
  have v : (0:ℝ) < q := by exact_mod_cast qp
  have l : (p:ℝ) ≤ k*(q:ℝ) := by exact_mod_cast ratio.1
  have r : (q:ℝ) ≤ k*(p:ℝ) := by exact_mod_cast ratio.2
  have g : 1 ≤ (k:ℝ) := by
    have : 0 < k := by
      by_contra! h
      have e : k = 0 := by omega
      subst k
      norm_num at l
      linarith
    exact_mod_cast this
  have a := mul_le_mul_of_nonneg_left ab v.le
  have b := mul_le_mul_of_nonneg_left ba u.le
  apply (mul_le_mul_iff_right₀ (add_pos u v)).mp
  rcases out with h|h
  · have c := mul_le_mul_of_nonneg_right g v.le
    have e := mul_le_mul_of_nonneg_right (show (p:ℝ)+q ≤ 2*k*(q:ℝ) by linarith) hp
    linarith [mul_le_mul_of_nonneg_left h v.le,mul_nonneg u.le nnB,mul_nonneg (add_pos u v).le hp]
  · have c := mul_le_mul_of_nonneg_right g u.le
    have e := mul_le_mul_of_nonneg_right (show (p:ℝ)+q ≤ 2*k*(p:ℝ) by linarith) hp
    linarith [mul_le_mul_of_nonneg_left h u.le,mul_nonneg v.le nnA,mul_nonneg (add_pos u v).le hp]

end Gap

module
public import Gap.Tangent

/-! The gap along pairs of part sizes that are fixed squares times a common parameter. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {p q : ℕ}

noncomputable def rayGap (p q n : ℕ) := 2*p*q*n-excess (q^2*n) (p^2*n)

lemma ray_target (p q n : ℕ) :
    target (q^2*n) (p^2*n) = ((2*p*q*n:ℕ):ℝ) := by
  have h := target_sq (q^2*n) (p^2*n)
  have w := target_nn (q^2*n) (p^2*n)
  have u := Nat.cast_nonneg (α := ℝ) (2*p*q*n)
  push_cast at h u ⊢
  nlinarith

lemma ray_le (p q n : ℕ) : excess (q^2*n) (p^2*n) ≤ 2*p*q*n := by
  have t := excess_upper (q^2*n) (p^2*n)
  rw [ray_target] at t
  exact_mod_cast t

lemma tilt_ray (p q n : ℕ) :
    tilt p q (q^2*n) (p^2*n) = (p:ℝ)*q*rayGap p q n := by
  rw [tilt,rayGap,Nat.cast_sub (ray_le p q n)]
  push_cast
  ring

lemma ray_wall (jp : 0 < j) (pp : 0 < p) (qp : 0 < q) (kp : 0 < k)
    (ratio : p ≤ k*q ∧ q ≤ k*p) (h : k*((p*q)^2*n) ≤ level j) :
    rateAt j * ((p:ℝ)*q)^2*n / 128 ≤ (p:ℝ)*q*rayGap p q n := by
  have e := tilt_wall (r := q^2*n) (s := p^2*n) jp pp qp kp ratio
    (by convert h using 1; ring) (by convert h using 1; ring)
    (by rw [show p^2*(q^2*n) = q^2*(p^2*n) by ring]; simp [sep])
  rw [tilt_ray,wall,show p^2*(q^2*n)=q^2*(p^2*n) by ring,
    show sep (q^2*(p^2*n)) (q^2*(p^2*n)) = 0 by simp [sep],pow_zero] at e
  push_cast at e
  linarith

lemma ray_lower (pp : 0 < p) (qp : 0 < q) (kp : 0 < k)
    (ratio : p ≤ k*q ∧ q ≤ k*p) (n : ℕ) :
    let m := k*((p*q)^2*n)
    m*(Nat.log 2 m+1)^2 ≤ 2^81*(k*p*q*rayGap p q n)^3 := by
  let m := k*((p*q)^2*n)
  change m*(Nat.log 2 m+1)^2 ≤ _
  by_cases a : level 1 ≤ m
  · obtain ⟨j,f,h,t⟩ := covered a
    have w := ray_wall f pp qp kp ratio h
    have g : (level j:ℝ) ≤ 16*((k:ℝ)*(((p:ℝ)*q)^2*n)) := by exact_mod_cast t
    have y := mul_le_mul_of_nonneg_left g (rate_pos j).le
    have d := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) k)
    have b : j * side j ≤ 8192 * (k*p*q*rayGap p q n) := by
      exact_mod_cast (by linarith [rate_level j] :
        (j:ℝ)*side j ≤ 8192*((k:ℝ)*p*q*rayGap p q n))
    exact (level_paid h f).trans (by linarith [Nat.pow_le_pow_left b 3])
  by_cases z : n = 0
  · simp [m,z]
  have nh : 0 < n := by omega
  have w := ray_wall (by decide : 0 < 1) pp qp kp ratio (show k*((p*q)^2*n) ≤ level 1 by exact le_of_not_ge a)
  have b : 0 < rayGap p q n := by
    by_contra! v
    have r := rate_pos 1
    rw [Nat.eq_zero_of_le_zero v,Nat.cast_zero,mul_zero] at w
    exact (not_lt_of_ge w) (by positivity)
  have g : 1 ≤ k*p*q*rayGap p q n := by exact Nat.succ_le_of_lt (by positivity)
  have u := level_paid (le_of_not_ge a) (by decide : 1 ≤ 1)
  have t := Nat.pow_le_pow_left g 3
  have : 2^42*(1*side 1)^3 ≤ 2^81 := by decide
  linarith

end Gap

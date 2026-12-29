module
public import Gap.Tilt

/-! Painter's estimate with a prescribed rational square-root ratio. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {p q : ℕ}

lemma tilt_left (ha : a ≤ r)
    (e : excess r s ≤ excess (r-a) s + b) (p q : ℕ) :
    tilt p q (r-a) s + p*(((p*a:ℕ):ℝ)-((q*b:ℕ):ℝ)) ≤ tilt p q r s := by
  have h : (excess r s:ℝ) ≤ (excess (r-a) s:ℝ)+b := by exact_mod_cast e
  have g := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (p:ℝ)*q by positivity)
  unfold tilt
  push_cast
  rw [Nat.cast_sub ha]
  linarith

lemma tilt_right (hb : b ≤ s)
    (e : excess r s ≤ excess r (s-b) + a) (p q : ℕ) :
    tilt p q r (s-b) - q*(((p*a:ℕ):ℝ)-((q*b:ℕ):ℝ)) ≤ tilt p q r s := by
  have h : (excess r s:ℝ) ≤ (excess r (s-b):ℝ)+a := by exact_mod_cast e
  have g := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (p:ℝ)*q by positivity)
  unfold tilt
  push_cast
  rw [Nat.cast_sub hb]
  linarith

lemma tilt_wall (jp : 0 < j) (pp : 0 < p) (qp : 0 < q) (kp : 0 < k)
    (ratio : p ≤ k*q ∧ q ≤ k*p) (u : k*(p^2*r) ≤ level j)
    (v : k*(q^2*s) ≤ level j) (t : sep (p^2*r) (q^2*s) ≤ tube j) :
    wall j (p^2*r) (q^2*s) ≤ tilt p q r s := by
  generalize eq : r+s = n
  induction n using Nat.strong_induction_on generalizing r s with
  | h n ih =>
    by_cases z : excess r s = 0
    · simpa [tilt,z] using wall_base t
    obtain ⟨a,pa,ha,b,pb,hb,l,w⟩ := best (r := r) (s := s) (by omega)
    have ca := (Nat.mul_le_mul_left k (Nat.mul_le_mul_left (p^2) (Nat.sub_le r a))).trans u
    have cb := (Nat.mul_le_mul_left k (Nat.mul_le_mul_left (q^2) (Nat.sub_le s b))).trans v
    have a' := tilt_left ha l p q
    have b' := tilt_right hb w p q
    have outside := combine_exit pp qp ratio (Nat.cast_nonneg (α := ℝ) (spread j))
      (tilt_nn _ _ _ _) (tilt_nn _ _ _ _) a' b'
    have low := wall_low jp ((Nat.le_mul_of_pos_left _ kp).trans u)
      ((Nat.le_mul_of_pos_left _ kp).trans v) t
    by_cases c : sep (p^2*(r-a)) (q^2*s) ≤ tube j
    · by_cases d : sep (p^2*r) (q^2*(s-b)) ≤ tube j
      · have f := ih (r-a+s) (by omega) ca v c rfl
        have g := ih (r+(s-b)) (by omega) u cb d rfl
        have ap : p*(p*a) ≤ p^2*r := by linarith [Nat.mul_le_mul_left (p^2) ha]
        have bp : q*(q*b) ≤ q^2*s := by linarith [Nat.mul_le_mul_left (q^2) hb]
        have h := stride_reply pp qp ap bp t
        rw [show p^2*r-p*(p*a)=p^2*(r-a) by rw [Nat.mul_sub,show p*(p*a)=p^2*a by ring],
          show q^2*s-q*(q*b)=q^2*(s-b) by rw [Nat.mul_sub,show q*(q*b)=q^2*b by ring]] at h
        rcases h with e | e <;> linarith
      exact low.trans (outside (.inr (tilt_outside jp u cb (le_of_not_ge d))))
    exact low.trans (outside (.inl (tilt_outside jp ca v (le_of_not_ge c))))

end Gap

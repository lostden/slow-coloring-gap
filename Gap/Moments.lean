module
public import Gap.Reserve

/-! Filling two moment constraints by assigning the unused length to the two endpoints. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

lemma moments {p q D E R S : ℝ} (gap : q < p) (budget : R*16 ≤ D)
    (sl : R*q ≤ S) (sh : S ≤ R*p)
    (el : D*(p+15*q) ≤ 16*E) (eh : 16*E ≤ D*(15*p+q)) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ R+x+y = D ∧ S+x*p+y*q = E := by
  have g := sub_pos.mpr gap
  have b := mul_le_mul_of_nonneg_right budget g.le
  let x := (E-S-(D-R)*q)/(p-q)
  have hx : 0 ≤ x := div_nonneg (by linarith) g.le
  have h : x*(p-q) = E-S-(D-R)*q := div_mul_cancel₀ _ g.ne'
  have hy : x ≤ D-R := (mul_le_mul_iff_left₀ g).mp (by linarith)
  exact ⟨x,D-R-x,hx,by linarith,by ring,by linarith⟩

lemma moment_interval (hm : 1 ≤ x) :
    ((x+1)^4-x^4)*(1/x^2+15*(1/(x^2+2*x))) ≤ 16*(2*((x+1)^2-x^2)) ∧
    16*(2*((x+1)^2-x^2)) ≤ ((x+1)^4-x^4)*(15*(1/x^2)+1/(x^2+2*x)) := by
  have xp : 0 < x := by linarith
  have h₂ : x ≤ x^2 := by nlinarith
  have h₃ : x^2 ≤ x^3 := by nlinarith
  have h₄ : x^3 ≤ x^4 := by nlinarith
  constructor <;> field_simp <;> linarith

lemma reserve_moment (j : ℕ) (p : 8 ≤ j) (u : 1 ≤ m) (v : m ≤ 3*side j) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      (∑ i ∈ band m, reserve j i) + x + y = ((m:ℝ)+1)^4-(m:ℝ)^4 ∧
      (∑ i ∈ band m, reserve j i / i) + x/(m:ℝ)^2 + y/((m:ℝ)^2+2*m) =
      2*(((m:ℝ)+1)^2-(m:ℝ)^2) := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast u
  have hp : 0 < (m:ℝ) := by linarith
  have interval := moment_interval hm
  have g : (1:ℝ)/((m:ℝ)^2+2*m) < 1/(m:ℝ)^2 :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have bounds (i : ℕ) (h : i ∈ band m) : (m:ℝ)^2 ≤ i ∧ (i:ℝ) ≤ (m:ℝ)^2+2*m := by
    obtain ⟨a,b⟩ := mem_Ico.mp h
    have r : i ≤ m^2+2*m := by nlinarith
    exact_mod_cast And.intro a r
  have h₁ : (∑ i ∈ band m, reserve j i) * (1 / ((m:ℝ)^2+2*m)) ≤
      (∑ i ∈ band m, reserve j i / i) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i il
    rw [← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left (reserve_pos (by omega) _).le
      ((show 0 < (m:ℝ)^2 by positivity).trans_le (bounds i il).1) (bounds i il).2
  have h₂ : (∑ i ∈ band m, reserve j i / i) ≤
      (∑ i ∈ band m, reserve j i) * (1 / (m:ℝ)^2) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i il
    rw [← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left (reserve_pos (by omega) _).le (by positivity) (bounds i il).1
  obtain ⟨x,y,a,b,c,d⟩ := moments g (reserve_total p u v) h₁ h₂ interval.1 interval.2
  exact ⟨x,y,a,b,c,by simpa only [← div_eq_mul_one_div] using d⟩

end Gap

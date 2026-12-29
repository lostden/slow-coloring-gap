module
public import Gap.Tail

/-! Total denominator and total reserve on each short interval. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

lemma doubling_sum (p : 8 ≤ l) (a b k : ℕ) :
    (∑ i ∈ Ico a b, min (den l i) (2^k*(2*l))) ≤
      2*l*(b-a)+k*(3*l*(b-a)+6*b) := by
  induction k with
  | zero =>
    have q := sum_le_sum (s := Ico a b) (fun i _ => min_le_right (den l i) (2*l))
    rw [sum_const,smul_eq_mul,Nat.card_Ico,mul_comm (b-a)] at q
    simpa using q
  | succ k ih =>
    have w : 2*l ≤ 2^k*(2*l) := Nat.le_mul_of_pos_left _ (by positivity)
    have t := cap_sum w p a b
    rw [show 2^(k+1)*(2*l)=2*(2^k*(2*l)) by ring]
    linarith

lemma total_den (p : 8 ≤ j) (a b : ℕ) :
    (∑ i ∈ Ico a b, den (side j) i) ≤
      2*side j*(b-a)+j*(3*side j*(b-a)+6*b) := by
  have h := doubling_sum (l := side j) (by have := side_size p; omega) a b j
  have t (i : ℕ) : den (side j) i ≤ 2^j*(2*side j) := by
    refine (den_max (side_pos j) i).trans ?_
    change side j ^ 2 ≤ side j * (2*side j)
    nlinarith
  simpa only [min_eq_left (t _)] using h

def band (m : ℕ) := Ico (m^2) ((m+1)^2)
def wide (m : ℕ) := Ico (m^2-1) ((m+1)^2+1)

lemma band_mass (p : 8 ≤ j) (u : 1 ≤ m) (v : m ≤ 3*side j) :
    (∑ i ∈ wide m, den (side j) i) ≤ 120*j*side j*m := by
  have x : (m+1)^2+1 ≤ 5*m^2 := by nlinarith
  have y : (m+1)^2+1-(m^2-1) ≤ 5*m := by
    have z : (m+1)^2+1 ≤ m^2+5*m-1 := by
      apply Nat.le_sub_of_add_le
      nlinarith
    omega
  have a := Nat.mul_le_mul_left (2*side j) y
  have b := Nat.mul_le_mul_left (3*side j) y
  have c := Nat.mul_le_mul_right m v
  have e : 3*side j*((m+1)^2+1-(m^2-1))+6*((m+1)^2+1) ≤ 105*side j*m := by
    linarith
  have d := Nat.mul_le_mul_left j e
  have w := Nat.mul_le_mul_right (side j*m) (show 1 ≤ j by omega)
  exact (total_den p _ _).trans (by linarith)

lemma band_subset (m : ℕ) : band m ⊆ wide m := by
  intro i h
  obtain ⟨a,b⟩ := mem_Ico.mp h
  exact mem_Ico.mpr ⟨by omega,by omega⟩

lemma shift_sum (m l : ℕ) (f : ℕ → ℕ) (inj : Set.InjOn f (↑(band m) : Set ℕ))
    (sub : ∀ i ∈ band m, f i ∈ wide m) :
    (∑ i ∈ band m, den l (f i)) ≤ ∑ i ∈ wide m, den l i := by
  rw [← sum_image inj]
  apply sum_le_sum_of_subset
  intro t h
  obtain ⟨i,u,rfl⟩ := mem_image.mp h
  exact sub i u

noncomputable def nearby (l i : ℕ) := den l (i-1) + den l i + den l (i+1)

lemma nearby_total (p : 8 ≤ j) (u : 1 ≤ m) (v : m ≤ 3*side j) :
    (∑ i ∈ band m, nearby (side j) i) ≤ 360*j*side j*m := by
  have q := band_mass p u v
  have h : 0 < m^2 := pow_pos u _
  have a : (∑ i ∈ band m, den (side j) (i-1)) ≤ ∑ i ∈ wide m, den (side j) i := by
    apply shift_sum m (side j) (fun i => i-1)
    · intro x i y k e
      have := (mem_Ico.mp i).1
      have := (mem_Ico.mp k).1
      dsimp at e
      omega
    · intro i x
      obtain ⟨b,c⟩ := mem_Ico.mp x
      exact mem_Ico.mpr ⟨by omega,by omega⟩
  have b : (∑ i ∈ band m, den (side j) (i+1)) ≤ ∑ i ∈ wide m, den (side j) i := by
    apply shift_sum m (side j) (fun i => i+1)
    · exact fun _ _ _ _ e => Nat.add_right_cancel e
    · intro i x
      obtain ⟨b,c⟩ := mem_Ico.mp x
      exact mem_Ico.mpr ⟨by omega,by omega⟩
  have c : (∑ i ∈ band m, den (side j) i) ≤ ∑ i ∈ wide m, den (side j) i :=
    sum_le_sum_of_subset (band_subset _)
  unfold nearby
  rw [sum_add_distrib,sum_add_distrib]
  linarith

end Gap

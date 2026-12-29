module
public import Gap.Binary

/-! Two absolute constants for the cube of the balanced deficit. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

noncomputable def gap (n : ℕ) : ℕ := 2*n-excess n n

lemma gap_nn (n : ℕ) : excess n n ≤ 2*n := by
  have t := deficit_nn n n
  unfold deficit at t
  have e : (excess n n:ℝ) ≤ 2*(n:ℝ) := by linarith
  exact_mod_cast e

lemma gap_cast (n : ℕ) : (gap n:ℝ) = deficit n n := by
  rw [gap,Nat.cast_sub (gap_nn n),deficit]
  push_cast
  ring

theorem lower_cube (n : ℕ) : n*(Nat.log 2 n+1)^2 ≤ 2^81 * gap n ^ 3 := by
  by_cases h : level 1 ≤ n
  · obtain ⟨j,p,u,v⟩ := covered h
    have a := lower_tier p v u
    rw [← gap_cast] at a
    have b : j * side j ≤ 8192 * gap n := by
      exact_mod_cast (by linarith : (j:ℝ)*side j ≤ 8192*(gap n:ℝ))
    exact (level_paid u p).trans (by linarith [Nat.pow_le_pow_left b 3])
  have u := level_paid (le_of_not_ge h) (by decide : 1 ≤ 1)
  by_cases z : n = 0
  · simp [z]
  have w := positive_short (by omega : 0 < n) (le_of_not_ge h)
  rw [← gap_cast] at w
  have g : 1 ≤ gap n := by exact_mod_cast w
  have t := Nat.pow_le_pow_left g 3
  have : 2^42*(1*side 1)^3 ≤ 2^81 := by decide
  linarith

theorem upper_cube (n : ℕ) : gap n ^ 3 ≤ 2^117 * n * (Nat.log 2 n+1)^2 := by
  by_cases h : level 8 ≤ n
  · obtain ⟨j,p,u,v⟩ := covered ((level_mono (by decide : 1 ≤ 8)).trans h)
    have a : 8 ≤ j := by
      by_contra! z
      have f := level_mono (show j ≤ 7 by omega)
      have := (by decide : level 7 < level 8)
      omega
    have r := deficit_tier a u
    rw [← gap_cast] at r
    have g : gap n ≤ 131072*spread j := by exact_mod_cast r
    exact (Nat.pow_le_pow_left g 3).trans ((paid_level v p).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
  have a : n ≤ 2^57 := le_trans (le_of_not_ge h) (by decide : level 8 ≤ 2^57)
  have t : gap n ≤ 2*n := Nat.sub_le _ _
  have e : (2*n)^3 ≤ 2^117*n := by
    linarith [Nat.mul_le_mul_right n (Nat.pow_le_pow_left a 2)]
  exact (Nat.pow_le_pow_left t 3).trans (e.trans
    (Nat.le_mul_of_pos_right _ (by positivity)))

variable {V : Type*} [DecidableEq V] {G : Graph V} {A B : Finset V}

theorem balanced_order (g : Bip G A B) (x : Exact G (A ∪ B) k)
    (a : A.card = n) (b : B.card = n) :
    k ≤ 4*n ∧ n*(Nat.log 2 n+1)^2 ≤ 2^81*(4*n-k)^3 ∧
      (4*n-k)^3 ≤ 2^117*n*(Nat.log 2 n+1)^2 := by
  have e := (exists_score G (A ∪ B)).unique x (exact_game g)
  rw [a,b] at e
  have := gap_nn n
  have h : 4*n-k = gap n := by unfold gap; omega
  rw [h]
  exact ⟨by omega,lower_cube n,upper_cube n⟩

end Gap

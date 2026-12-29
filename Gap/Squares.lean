module
public import Gap.Rays

/-! Two-sided bounds for every fixed rational square-root ratio. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {p q : ℕ}

lemma ray_sizes (pp : 0 < p) (qp : 0 < q) (n : ℕ) :
    n ≤ q^2*n ∧ n ≤ p^2*n ∧ q^2*n ≤ (p*q)^2*n ∧ p^2*n ≤ (p*q)^2*n :=
  ⟨Nat.le_mul_of_pos_left n (by positivity), Nat.le_mul_of_pos_left n (by positivity),
   Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ pp) _),
   Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ qp) _)⟩

lemma ray_tier (pp : 0 < p) (qp : 0 < q) (jp : 8 ≤ j)
    (h : (p*q)^2*n ≤ level j) : rayGap p q n ≤ (p*q)*(131072*spread j) := by
  obtain ⟨a,b,x,y⟩ := ray_sizes pp qp n
  by_cases w : spread j ≤ n
  · have t := upper_tier jp _ _ (w.trans a) (w.trans b) (x.trans h) (y.trans h)
    rw [ray_target] at t
    have g : 2*p*q*n ≤ excess (q^2*n) (p^2*n)+131072*spread j := by exact_mod_cast t
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (show 0 < p*q by positivity))
    unfold rayGap
    omega
  refine (show rayGap p q n ≤ 2*p*q*n from Nat.sub_le _ _).trans ?_
  have t := Nat.mul_le_mul_left (p*q) (show n ≤ spread j by omega)
  linarith [show 0 ≤ p*q*spread j by omega]

lemma ray_upper (pp : 0 < p) (qp : 0 < q) (kp : 0 < k) (n : ℕ) :
    let m := k*((p*q)^2*n)
    rayGap p q n ^ 3 ≤ (p*q)^3*(2^117*m*(Nat.log 2 m+1)^2) := by
  let m := k*((p*q)^2*n)
  change _ ≤ (p*q)^3*(2^117*m*(Nat.log 2 m+1)^2)
  have c : (p*q)^2*n ≤ m := Nat.le_mul_of_pos_left _ kp
  by_cases h : level 8 ≤ m
  · obtain ⟨j,a,u,v⟩ := covered ((level_mono (by decide : 1 ≤ 8)).trans h)
    have l : 8 ≤ j := by
      by_contra! z
      have f := level_mono (show j ≤ 7 by omega)
      have := (by decide : level 7 < level 8)
      omega
    refine (Nat.pow_le_pow_left (ray_tier pp qp l (c.trans u)) 3).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ ((paid_level v a).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
  have b : m ≤ 2^57 := le_trans (le_of_not_ge h) (by decide : level 8 ≤ 2^57)
  have d : n ≤ m := (Nat.le_mul_of_pos_left _ (by positivity)).trans c
  have t : rayGap p q n ≤ (p*q)*(2*m) :=
    (Nat.sub_le _ _).trans (by linarith [Nat.mul_le_mul_left (p*q) d] :
      2*p*q*n ≤ (p*q)*(2*m))
  have e : (2*m)^3 ≤ 2^117*m := by
    linarith [Nat.mul_le_mul_right m (Nat.pow_le_pow_left b 2)]
  refine (Nat.pow_le_pow_left t 3).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (e.trans (Nat.le_mul_of_pos_right _ (by positivity)))

variable {V : Type*} [DecidableEq V] {G : Graph V} {A B : Finset V}

theorem square_order (g : Bip G A B) (x : Exact G (A ∪ B) t)
    (a : A.card = q^2*n) (b : B.card = p^2*n)
    (pp : 0 < p) (qp : 0 < q) (kp : 0 < k) (ratio : p ≤ k*q ∧ q ≤ k*p) :
    let m := k*((p*q)^2*n)
    let h := (p+q)^2*n
    t ≤ h ∧ m*(Nat.log 2 m+1)^2 ≤ 2^81*(k*p*q*(h-t))^3 ∧
      (h-t)^3 ≤ (p*q)^3*(2^117*m*(Nat.log 2 m+1)^2) := by
  have e := (exists_score G (A ∪ B)).unique x (exact_game g)
  rw [a,b] at e
  have c := ray_le p q n
  have w : (p+q)^2*n = q^2*n+p^2*n+2*p*q*n := by ring
  have z : (p+q)^2*n-t = rayGap p q n := by unfold rayGap; omega
  dsimp only
  rw [z]
  exact ⟨by omega,ray_lower pp qp kp ratio n,ray_upper pp qp kp n⟩

end Gap

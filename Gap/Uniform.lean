module
public import Gap.Universal

/-! Global estimates for the deficit on an arbitrary complete bipartite graph. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

noncomputable def offset (n m : ℕ) :=
  (scale m/scale n)*(harmonic n/4+3/2)+harmonic n/2

lemma offset_nn (n m : ℕ) : 0 ≤ offset n m := by
  have := harmonic_nn n
  have := scale_nn n
  have := scale_nn m
  unfold offset
  positivity

lemma cap_upper (np : 0 < n) (l : n ≤ m) (p : 8 ≤ j) (u : m ≤ level j) :
    max 0 (target n m-excess n m-offset n m) ≤ 131072*(spread j:ℝ) := by
  apply max_le (by positivity)
  by_cases t : spread j ≤ n
  · linarith [upper_tier p n m t (t.trans l) (l.trans u) u,offset_nn n m]
  have h : (n:ℝ) ≤ spread j := by exact_mod_cast le_of_not_ge t
  rw [target_swap,symmetric,offset]
  linarith [skew (r := m) np, Nat.cast_nonneg (α := ℝ) n]

lemma uniform_upper (np : 0 < n) (l : n ≤ m) :
    max 0 (target n m-excess n m-offset n m)^3 ≤ 2^117*(m:ℝ)*(Nat.log 2 m+1:ℝ)^2 := by
  have nn := le_max_left (0:ℝ) (target n m-excess n m-offset n m)
  by_cases h : level 8 ≤ m
  · obtain ⟨j,a,u,v⟩ := covered ((level_mono (by decide : 1 ≤ 8)).trans h)
    have b : 8 ≤ j := by
      by_contra! z
      have f := level_mono (show j ≤ 7 by omega)
      have := (by decide : level 7 < level 8)
      omega
    refine (pow_le_pow_left₀ nn (cap_upper np l b u) 3).trans ?_
    exact_mod_cast (paid_level v a).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by decide : 2^115 ≤ 2^117)))
  have b : m ≤ 2^57 := le_trans (le_of_not_ge h) (by decide : level 8 ≤ 2^57)
  have a : (n:ℝ) ≤ m := by exact_mod_cast l
  have t : max 0 (target n m-excess n m-offset n m) ≤ 2*(m:ℝ) := by
    apply max_le (by positivity)
    linarith [target_le n m,Nat.cast_nonneg (α := ℝ) (excess n m),offset_nn n m]
  have e : (2*m)^3 ≤ 2^117*m := by
    linarith [Nat.mul_le_mul_right m (Nat.pow_le_pow_left b 2)]
  have z : (2*m)^3 ≤ 2^117*m*(Nat.log 2 m+1)^2 :=
    e.trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact (pow_le_pow_left₀ nn t 3).trans (by exact_mod_cast z)

theorem harmonic_sum (n : ℕ) :
    harmonic n = ∑ i ∈ range n, 1/((i+1:ℕ):ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [harmonic_add,ih,sum_range_succ]

variable {V : Type*} [DecidableEq V] {G : Graph V} {A B : Finset V}

theorem uniform (g : Bip G A B) (x : Exact G (A ∪ B) k)
    (a : A.card = n) (b : B.card = m) (np : 0 < n) (l : n ≤ m) :
    let d := (n:ℝ)+m+2*Real.sqrt ((n:ℝ)*m)-k
    let z := scale m/scale n
    z*(harmonic n/4) ≤ d ∧
      max 0 (d - (z*(harmonic n/4+3/2)+harmonic n/2))^3 ≤
        2^117*(m:ℝ)*(Nat.log 2 m+1:ℝ)^2 := by
  have e := (exists_score G (A ∪ B)).unique x (exact_game g)
  rw [a,b] at e
  have t : target n m = 2*Real.sqrt ((n:ℝ)*m) := by
    nlinarith [target_sq n m,target_nn n m,Real.sqrt_nonneg ((n:ℝ)*m),
      Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)*m)]
  dsimp only
  rw [← t]
  refine ⟨(second_order g x a b np).1,?_⟩
  rw [e,Nat.cast_add,Nat.cast_add,
    show (n:ℝ)+m+target n m-((n:ℝ)+m+excess n m) = target n m-excess n m by ring]
  exact uniform_upper np l

end Gap

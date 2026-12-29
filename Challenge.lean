module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.Tauto
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public import Mathlib.Data.Nat.Log

/-! Independent statements for the bipartite deficit estimates. Win is excess over
one charge per vertex. Exact uses the total score. -/
@[expose] public section
namespace Gap
open Finset

structure Graph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ {x y}, Adj x y → Adj y x
  loop : ∀ x, ¬Adj x x

section
variable {V : Type*} [DecidableEq V] {G : Graph V} {A B S M I : Finset V} {n m : ℕ}

def Free (G : Graph V) (I : Finset V) : Prop := ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ¬G.Adj x y

inductive Win (G : Graph V) : Finset V → ℕ → Prop
  | zero (S : Finset V) : Win G S 0
  | play {S M : Finset V} {n : ℕ} (sub : M ⊆ S) (ne : M.Nonempty)
      (next : ∀ I ⊆ M, I.Nonempty → Free G I →
        Win G (S \ I) (n + I.card - M.card)) :
      Win G S n

def Price (G : Graph V) (S : Finset V) (b : ℕ) : Prop :=
  ∀ k, Win G S k → S.card + k ≤ b

def tri : ℕ → ℕ
  | 0 => 0
  | i+1 => tri i + (i+1)

end

section
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

def Exact (G : Graph V) (S : Finset V) (b : ℕ) : Prop :=
  Price G S b ∧ ∃ z, S.card + z = b ∧ Win G S z

end

section
variable {V : Type*} [DecidableEq V] {G : Graph V} {A B S M I X Y : Finset V}
  {n m j k r t a b : ℕ}

structure Join (G : Graph V) (A B : Finset V) : Prop where
  apart : Disjoint A B
  right : Free G B
  edges : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → G.Adj x y

structure Bip (G : Graph V) (A B : Finset V) : Prop extends Join G A B where
  left : Free G A

end

noncomputable def scale (r : ℕ) := Real.sqrt (2 * (r:ℝ))

noncomputable def allowance : ℕ → ℝ
  | 0 => 0
  | n+1 => allowance n + 1 / (2*((n+1:ℕ):ℝ))

noncomputable def harmonic (n : ℕ) : ℝ := 2 * allowance n

section
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

theorem exists_score (G : Graph V) (S : Finset V) : ∃! b, Exact G S b := by
  sorry

theorem recurrence (r : S.Nonempty) :
    Exact G S b ↔
    (∀ M ⊆ S, M.Nonempty → ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧
      ∃ v, Exact G (S \ I) v ∧ M.card + v ≤ b) ∧
    (∃ M ⊆ S, M.Nonempty ∧ ∀ I ⊆ M, I.Nonempty → Free G I →
      ∃ v, Exact G (S \ I) v ∧ b ≤ M.card + v) := by
  sorry

end

section
variable {n m j k r t a b p q : ℕ}

theorem harmonic_sum (n : ℕ) :
    harmonic n = ∑ i ∈ range n, 1/((i+1:ℕ):ℝ) := by
  sorry

variable {V : Type*} [DecidableEq V] {G : Graph V} {A B : Finset V}

theorem balanced_order (g : Bip G A B) (x : Exact G (A ∪ B) k)
    (a : A.card = n) (b : B.card = n) :
    k ≤ 4*n ∧ n*(Nat.log 2 n+1)^2 ≤ 2^81*(4*n-k)^3 ∧
      (4*n-k)^3 ≤ 2^117*n*(Nat.log 2 n+1)^2 := by
  sorry

theorem square_order (g : Bip G A B) (x : Exact G (A ∪ B) t)
    (a : A.card = q^2*n) (b : B.card = p^2*n)
    (pp : 0 < p) (qp : 0 < q) (kp : 0 < k) (ratio : p ≤ k*q ∧ q ≤ k*p) :
    let m := k*((p*q)^2*n)
    let h := (p+q)^2*n
    t ≤ h ∧ m*(Nat.log 2 m+1)^2 ≤ 2^81*(k*p*q*(h-t))^3 ∧
      (h-t)^3 ≤ (p*q)^3*(2^117*m*(Nat.log 2 m+1)^2) := by
  sorry

theorem universal (g : Bip G A B) (x : Exact G (A ∪ B) k)
    (a : A.card = n) (b : B.card = m) (np : 0 < n) (u : n ≤ m) :
    (m:ℝ) ≤ (8192*((n:ℝ)+m+2*Real.sqrt ((n:ℝ)*m)-k))^3 := by
  sorry

theorem uniform (g : Bip G A B) (x : Exact G (A ∪ B) k)
    (a : A.card = n) (b : B.card = m) (np : 0 < n) (l : n ≤ m) :
    let d := (n:ℝ)+m+2*Real.sqrt ((n:ℝ)*m)-k
    let z := scale m/scale n
    z*(harmonic n/4) ≤ d ∧
      max 0 (d - (z*(harmonic n/4+3/2)+harmonic n/2))^3 ≤
        2^117*(m:ℝ)*(Nat.log 2 m+1:ℝ)^2 := by
  sorry

end

end Gap

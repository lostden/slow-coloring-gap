module
public import Gap.Cluster
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting the marks that need a large denominator. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {Q q : ℕ} {S : Finset ℕ}

lemma block_count (h : S.Nonempty) (w : q*Q ≤ l^2) (u : ∀ z ∈ S, i ≤ z)
    (d : ∀ z ∈ S, Q*q*(z-i) ≤ 2*l^2) : S.card*Q*q ≤ 3*l^2 := by
  let z := S.max' h
  have e : z ∈ S := S.max'_mem h
  have t : S ⊆ Icc i z := fun y v => mem_Icc.mpr ⟨u y v,S.le_max' y v⟩
  have a := card_le_card t
  rw [Nat.card_Icc] at a
  have v := u z e
  have m := Nat.mul_le_mul_left (Q*q) (show S.card ≤ z-i+1 by omega)
  linarith [d z e]

lemma tail_count (w : 2*l ≤ Q) (e : 8 ≤ l)
    (r : ∀ i ∈ S, a ≤ i ∧ i < b) (p : ∀ i ∈ S, Q < den l i) :
    S.card * Q^2 ≤ 6*l^2*(b-a) + 6*b*Q := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with emp|ne
    · simp [emp]
    let i := S.min' ne
    have x : i ∈ S := S.min'_mem ne
    obtain ⟨al,hi⟩ := r i x
    obtain ⟨q,y,f,z,t⟩ := cluster w e (p _ x)
    let U := S.filter (fun j => Q*q*(j-i) ≤ 2*l^2)
    have xu : i ∈ U := mem_filter.mpr ⟨x,by simp⟩
    have su : U ⊆ S := filter_subset _ _
    have m : ∀ j ∈ S, i ≤ j := fun j h => S.min'_le j h
    have c := block_count (show U.Nonempty from ⟨i,xu⟩) f
      (fun j h => m j (su h)) (fun _ h => (mem_filter.mp h).2)
    have sz := card_split su
    rcases (S \ U).eq_empty_or_nonempty with b0|d
    · have eq : U.card = S.card := by rw [b0,card_empty] at sz; omega
      rw [eq] at c
      have k := Nat.mul_le_mul_right (2*q) hi.le
      have j : S.card*Q ≤ 6*b := by
        apply Nat.le_of_mul_le_mul_left _ y
        linarith
      linarith [Nat.mul_le_mul_right Q j, show 0 ≤ 6*l^2*(b-a) by omega]
    let j := (S \ U).min' d
    have h : j ∈ S \ U := (S \ U).min'_mem d
    obtain ⟨k,l'⟩ := mem_sdiff.mp h
    have low := m j k
    have up := (r j k).2
    have big := (t j low (p j k)).resolve_left (fun t => l' (mem_filter.mpr ⟨k,t⟩))
    have charge : U.card*Q^2 ≤ 6*l^2*(j-i) := by
      have c1 := Nat.mul_le_mul_left (U.card*Q) big
      have c2 := Nat.mul_le_mul_right (2*(j-i)) c
      linarith
    have dep : S \ U ⊂ S := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h x)).2 xu⟩
    have recu := ih _ dep (a := j)
      (fun v b => ⟨(S \ U).min'_le _ b,(r v (sdiff_subset b)).2⟩)
      (fun v b => p v (sdiff_subset b))
    have pay := Nat.mul_le_mul_left (6*l^2) (show j-i+(b-j) ≤ b-a by omega)
    have ss := congrArg (fun z => z*Q^2) sz
    linarith

lemma cap_sum (w : 2*l ≤ Q) (e : 8 ≤ l) (a b : ℕ) :
    (∑ i ∈ Ico a b, min (den l i) (2*Q)) ≤
      (∑ i ∈ Ico a b, min (den l i) Q) + 3*l*(b-a) + 6*b := by
  let S := (Ico a b).filter (fun i => Q < den l i)
  have t := tail_count w e (S := S) (a := a) (b := b)
    (fun _ h => mem_Ico.mp (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have h : S.card*Q ≤ 3*l*(b-a) + 6*b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Q by omega)
    have z := Nat.mul_le_mul_left (3*l*(b-a)) w
    linarith
  have x : (∑ i ∈ Ico a b, min (den l i) (2*Q)) ≤
      ∑ i ∈ Ico a b, (min (den l i) Q + if Q < den l i then Q else 0) := by
    apply sum_le_sum
    intro i _
    split <;> omega
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at x
  unfold S at h
  omega

end Gap

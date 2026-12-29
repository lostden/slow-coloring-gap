module
public import Gap.Stop

/-! Switching orientation only after the first part reaches the preceding scale. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

def Estimate (j : ℕ) : Prop := ∀ r s, spread j ≤ r → spread j ≤ s →
  r ≤ level j → s ≤ level j → target r s ≤ (excess r s:ℝ)+131072*spread j

noncomputable def budget (j s : ℕ) : ℝ :=
  if s ≤ level j then 65536*spread (j+1) else 65600*spread (j+1)

lemma budget_mono (j : ℕ) (h : t ≤ s) : budget j t ≤ budget j s := by
  have a : (0:ℝ) ≤ spread (j+1) := Nat.cast_nonneg _
  unfold budget
  split_ifs <;> first | omega | linarith

lemma budget_low (j s : ℕ) : 65536*(spread (j+1):ℝ) ≤ budget j s := by
  unfold budget
  split <;> linarith [Nat.cast_nonneg (α := ℝ) (spread (j+1))]

lemma budget_high (j s : ℕ) : budget j s + 33*spread (j+1) ≤ 131072*(spread (j+1):ℝ) := by
  unfold budget
  split <;> linarith [Nat.cast_nonneg (α := ℝ) (spread (j+1))]

def Oriented (j n : ℕ) : Prop := ∀ r s, r+s < n → level j < r →
  64*spread (j+1) ≤ s → r ≤ level (j+1) → s ≤ level (j+1) →
    ∀ i, Valid (j+1) i → Cell (j+1) i (coord (j+1) r s) →
      plane (j+1) i r s ≤ (excess r s:ℝ) + budget j s

lemma active_of (p : 8 ≤ j) (l : level j < r) (h : 64*spread (j+1) ≤ s)
    (u : r ≤ level (j+1)) (v : s ≤ level (j+1)) : Active (j+1) r s :=
  ⟨by omega,(level_ratio (j := j) (by omega)).2.trans (by omega),h,u,v⟩

lemma switch_bound (p : 8 ≤ j) (e : Estimate j) (o : Oriented j n) (m : r+s < n)
    (a : spread (j+1) ≤ r) (b : spread (j+1) ≤ s)
    (u : r ≤ level j) (v : s ≤ level (j+1)) :
    target r s ≤ (excess r s:ℝ)+budget j s := by
  have q := spread_ratio j
  by_cases h : s ≤ level j
  · have t := e r s (by omega) (by omega) u h
    have k : 2*(spread j:ℝ) ≤ spread (j+1) := by exact_mod_cast q
    linarith [budget_low j s]
  have d : r ≤ level (j+1) := u.trans (level_mono (by omega))
  rw [target_swap r s,symmetric r s]
  by_cases w : r ≤ 64*spread (j+1)
  · linarith [small_bound (by omega) v a w,budget_low j s,Nat.cast_nonneg (α := ℝ) (spread (j+1))]
  have g := active_of p (not_le.mp h) (le_of_not_ge w) v d
  obtain ⟨i,x,c⟩ := g.cell
  have y := o s r (by omega) (by omega) (by omega) v d i x c
  have z := (plane_bounds g.tier x g.pos v c).1
  rw [budget,ite_eq_left u] at y
  rw [budget,ite_eq_right h]
  linarith [Nat.cast_nonneg (α := ℝ) (spread (j+1))]

lemma continuation (p : 8 ≤ j) (e : Estimate j) (o : Oriented j n) (m : r+s < n)
    (a : spread (j+1) ≤ r) (b : spread (j+1) ≤ s)
    (u : r ≤ level (j+1)) (v : s ≤ level (j+1)) (w : Valid (j+1) i)
    (c : Cell (j+1) i (coord (j+1) r s)) :
    plane (j+1) i r s ≤ (excess r s:ℝ)+budget j s := by
  have f := spread_pos (by omega : 0 < j+1)
  have l := (plane_bounds (by omega) w (by omega) u c).2
  by_cases h : r ≤ level j
  · exact l.trans (switch_bound p e o m a b h v)
  by_cases d : s ≤ 64*spread (j+1)
  · linarith [small_bound (by omega) u b d,budget_low j s,Nat.cast_nonneg (α := ℝ) (spread (j+1))]
  exact o r s m (by omega) (by omega) u v i w c

end Gap

module
public import Gap.Switch

/-! Double induction for Lister's lower estimate on the score. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

lemma oriented (p : 8 ≤ j) (e : Estimate j) (n : ℕ) : Oriented j n := by
  induction n with
  | zero => intro r s h; omega
  | succ n ih =>
    intro r s m q w u v i z c
    have h := active_of p q w u v
    obtain ⟨a,b,t⟩ := h.marks z c
    obtain ⟨k,vk,ck,ak⟩ := h.move_left z c t
    obtain ⟨l,vl,cl,bl⟩ := h.move_right z c t
    have pa := t.pa
    have pb := t.pb
    have hb := t.hb
    have d := continuation p e ih (by omega : r-a+s < n) t.lowr (by omega)
      (by omega) v vk ck
    have f := h.remain (a := 0) (by omega)
    have g := continuation p e ih (by omega : r+(s-b) < n) (by omega) t.lows
      u (by omega) vl cl
    rw [← sub_le_iff_le_add]
    apply move t.pa t.ha t.pb t.hb
    · linarith
    · linarith [budget_mono j (Nat.sub_le s b)]

lemma estimate_first : Estimate 8 := by
  intro r s _ _ a b
  have q := Nat.add_le_add a b
  have f : (r:ℝ)+s ≤ 131072*spread 8 := by
    exact_mod_cast q.trans (by decide : level 8 + level 8 ≤ 131072*spread 8)
  exact (target_le _ _).trans (by linarith [Nat.cast_nonneg (α := ℝ) (excess r s)])

theorem upper_tier (p : 8 ≤ j) : Estimate j := by
  induction j,p using Nat.le_induction with
  | base => exact estimate_first
  | succ j p ih =>
    intro r s a b u v
    have o := oriented p ih (r+s+1)
    have high := budget_high j s
    have nn := Nat.cast_nonneg (α := ℝ) (spread (j+1))
    by_cases h : r ≤ level j
    · linarith [switch_bound p ih o (by omega) a b h v]
    by_cases d : s ≤ 64*spread (j+1)
    · linarith [small_bound (by omega) u b d]
    have g := active_of p (not_le.mp h) (le_of_not_ge d) u v
    obtain ⟨i,t,c⟩ := g.cell
    have f := o r s (by omega) (by omega) (by omega) u v i t c
    linarith [(plane_bounds g.tier t g.pos u c).1]

theorem deficit_tier (p : 8 ≤ j) (a : n ≤ level j) :
    deficit n n ≤ 131072*spread j := by
  unfold deficit
  by_cases h : spread j ≤ n
  · have t := upper_tier p n n h h a a
    rw [target_diag] at t
    linarith
  have u : (n:ℝ) ≤ spread j := by exact_mod_cast (le_of_not_ge h)
  linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) (excess n n)]

end Gap

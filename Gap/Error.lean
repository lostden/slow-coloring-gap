module
public import Gap.Wedge

/-! Uniform error of the polygonal approximation. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

lemma tangent_bound (h : 0 < x) (y : ℝ) : 2*y ≤ x+y^2/x := by
  rw [← sub_le_iff_le_add']
  exact (le_div_iff₀ h).mpr (by nlinarith [sq_nonneg (x-y)])

lemma wedge_error {u v w : ℝ} (l : 0 < u) (a : u ≤ v)
    (b : (v-u)^2 ≤ 9*u) (p : 0 ≤ y) (d : u^2 ≤ y^2) (e : y^2 ≤ v^2)
    (f : 2*u+(y^2-u^2)/v ≤ w) (g : w ≤ 2*u+(y^2-u^2)/u) :
    2*y-9 ≤ w ∧ w ≤ 2*y+9 := by
  have hv := l.trans_le a
  have yl : u ≤ y := by nlinarith
  have yh : y ≤ v := by nlinarith
  have q : (y-u)^2 ≤ 9*u := le_trans (by nlinarith) b
  have r := sq_nonneg (v-y)
  constructor
  · refine le_trans ?_ f
    rw [← sub_le_iff_le_add']
    apply (le_div_iff₀ hv).mpr
    nlinarith
  · refine g.trans ?_
    rw [← le_sub_iff_add_le']
    apply (div_le_iff₀ l).mpr
    nlinarith

lemma line_error (p : 8 ≤ j) (v : Valid j i) (c : Cell j i x) (a : 0 ≤ y) (d : y^2=x) :
    2*y-9 ≤ line j i x ∧ line j i x ≤ 2*y+9 := by
  subst x
  obtain ⟨m,hm,_,b,e,f,g⟩ := band_info p v c
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  apply wedge_error (u := (m:ℝ)^2) (v := ((m:ℝ)+1)^2)
  · exact pow_pos (by linarith) _
  · nlinarith
  · nlinarith
  · exact a
  · linarith
  · linarith
  · convert f using 1
    ring
  · convert g using 1
    ring

lemma line_eq (j i : ℕ) (x : ℝ) : line j i x = intercept j i + x/i := by
  rw [line,intercept,sub_div]
  ring

lemma intercept_le (p : 8 ≤ j) (v : Valid j i) :
    intercept j i ≤ (i:ℝ)+9 := by
  have c : Cell j i (edge j i) := ⟨le_rfl,edge_mono (by omega) v.1 (by omega)⟩
  have nn : 0 ≤ edge j i := by
    have a := edge_mono (by omega : 0 < j) (le_rfl : 4 ≤ 4) v.1
    exact le_trans (by norm_num [edge]) a
  have b := (line_error p v c (Real.sqrt_nonneg _) (Real.sq_sqrt nn)).2
  have t := tangent_bound (show (0:ℝ) < i by exact_mod_cast (by have := v.1; omega : 0 < i))
    (Real.sqrt (edge j i))
  rw [Real.sq_sqrt nn] at t
  rw [line_eq] at b
  linarith

lemma cell_limits (p : 8 ≤ j) (v : Valid j i) (c : Cell j i x) :
    x ≤ 16*(i:ℝ)^2 ∧ (i:ℝ)^2 ≤ 16*x := by
  obtain ⟨m,h,il,b,e,_⟩ := band_info p v c
  obtain ⟨l,u⟩ := mem_Ico.mp il
  have t : ((m:ℝ)+1)^2 ≤ 4*(i:ℝ) := by exact_mod_cast (index_bounds il (by omega)).2
  have w : i ≤ 4*m^2 := by nlinarith
  have w' : (i:ℝ) ≤ 4*(m:ℝ)^2 := by exact_mod_cast w
  constructor
  · linarith [pow_le_pow_left₀ (by positivity) t 2]
  · linarith [pow_le_pow_left₀ (by positivity) w' 2]

end Gap

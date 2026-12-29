module
public import Gap.Planes

/-! Two adjacent affine expressions agree at their shared endpoint. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

lemma line_back (j : ℕ) (a : 4 ≤ i) (x : ℝ) :
    line j i x = height j (i+1) + (x-edge j (i+1))/i := by
  rw [line,height_next j a,edge_next j a]
  simp only [sub_div,add_div]
  ring

lemma line_forward (a : 4 ≤ i) (h : x ≤ edge j (i+1)) :
    line j i x ≤ line j (i+1) x := by
  rw [line_back j a,line,show x-edge j (i+1) = -(edge j (i+1)-x) by ring,neg_div,neg_div]
  have p : (0:ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have w : (i:ℝ) ≤ ((i+1:ℕ):ℝ) := by push_cast; linarith
  linarith [div_le_div_of_nonneg_left (sub_nonneg.mpr h) p w]

lemma line_backward (a : 4 ≤ i) (h : edge j (i+1) ≤ x) :
    line j (i+1) x ≤ line j i x := by
  rw [line_back j a,line]
  have p : (0:ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have w : (i:ℝ) ≤ ((i+1:ℕ):ℝ) := by push_cast; linarith
  linarith [div_le_div_of_nonneg_left (sub_nonneg.mpr h) p w]

lemma plane_compare (a : 0 < r) (h : line j i (coord j r s) ≤ line j k (coord j r s)) :
    plane j i r s ≤ plane j k r s := by
  rw [plane_line j _ _ a,plane_line j k _ a]
  have := mesh_pos j
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma horizontal_cost (p : 8 ≤ j) (ha : a ≤ r) (v : Valid j k) (c : k ≤ i+1)
    (h : (i:ℝ)*a ≤ mesh j*b + 4*a) (s : ℕ) :
    plane j k r s ≤ plane j k (r-a) s + b := by
  have m := mesh_pos j
  have x : intercept j k - 24 ≤ (i:ℝ)-4 := by
    have e : (k:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast c
    linarith [intercept_le p v]
  have y : (a:ℝ)*(intercept j k - 24)/mesh j ≤ b := by
    apply (div_le_iff₀ m).mpr
    linarith [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℝ) a)]
  unfold plane
  rw [Nat.cast_sub ha]
  simp only [div_eq_mul_inv] at y ⊢
  linarith

lemma vertical_cost (hb : b ≤ s) (v : Valid j k) (c : i ≤ k+1)
    (h : mesh j*b + 2*a ≤ (i:ℝ)*a) (r : ℕ) :
    plane j k r s ≤ plane j k r (s-b) + a := by
  have k0 : (0:ℝ) < k := by exact_mod_cast (by have := v.1; omega : 0 < k)
  have e : (i:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast c
  have y : mesh j * b / k ≤ (a:ℝ) := by
    apply (div_le_iff₀ k0).mpr
    linarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) a)]
  unfold plane
  rw [Nat.cast_sub hb,mul_sub (mesh j),sub_div]
  linarith

end Gap

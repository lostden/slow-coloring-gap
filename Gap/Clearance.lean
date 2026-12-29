module
public import Gap.Legal

/-! A single move can cross at most one boundary. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

lemma clearance (p : 8 ≤ j) (h : a ≤ nearby (side j) k) (u : i ≤ k+2) :
    1024*mesh j*i*a ≤ width j k * level j := by
  have f : (0:ℝ) < level j := by exact_mod_cast level_pos (j := j) (by omega)
  have x : (i:ℝ)*a ≤ ((k:ℝ)+2)*nearby (side j) k := by exact_mod_cast (Nat.mul_le_mul u h)
  have y := mul_le_mul_of_nonneg_left x (show 0 ≤ 1024*mesh j by have := mesh_pos j; positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (width_ge _ _) f.le)
  unfold reserve mesh
  rw [div_mul_cancel₀ _ f.ne']
  unfold mesh at y
  linarith

lemma advance (p : 8 ≤ j) (ip : 1 ≤ i) (h : a = den (side j) i) :
    1024*mesh j*i*a ≤ width j (i+1)*level j ∧
    1024*mesh j*i*a ≤ width j (i-1)*level j := by
  subst a
  constructor
  · apply clearance p _ (by omega)
    unfold nearby
    rw [Nat.add_sub_cancel]
    omega
  · apply clearance p _ (by omega)
    unfold nearby
    rw [Nat.sub_add_cancel ip]
    omega

lemma Active.horizontal (h : Active j r s) (v : Valid j i) (c : Cell j i (coord j r s))
    (t : Marks j i r s a b) :
    coord j r s ≤ coord j (r-a) s ∧ coord j (r-a) s ≤ coord j r s + width j (i+1) := by
  have p := h.tier
  have d := t.lowr
  have d' := spread_pos (j := j) (by omega)
  have ar : 0 < r-a := by omega
  have rp : (0:ℝ) < ((r-a:ℕ):ℝ) := by exact_mod_cast ar
  have l := coord_id j s h.pos
  have x : (coord j (r-a) s-coord j r s) * ((r-a:ℕ):ℝ) = coord j r s * a := by
    rw [sub_mul, coord_id j s ar,Nat.cast_sub t.ha]
    linarith
  have cn : 0 ≤ coord j r s := by unfold coord; positivity
  have f := mul_le_mul_of_nonneg_right (h.product v c) (Nat.cast_nonneg (α := ℝ) a)
  have y := (advance p (by have := v.1; omega) t.deneq).1
  have w : (level j:ℝ) ≤ 32*((r-a:ℕ):ℝ) := by exact_mod_cast t.range
  have b := mul_le_mul_of_nonneg_left w (width_pos (by omega : 0 < j) (i+1)).le
  have u := mul_nonneg cn (Nat.cast_nonneg (α := ℝ) a)
  constructor <;> apply (mul_le_mul_iff_left₀ rp).mp <;> linarith

lemma Active.vertical (h : Active j r s) (v : Valid j i) (t : Marks j i r s a b) :
    coord j r (s-b) ≤ coord j r s ∧ coord j r s ≤ coord j r (s-b) + width j (i-1) := by
  have p := h.tier
  have rp : (0:ℝ) < r := by exact_mod_cast h.pos
  have f := t.right
  have x : (coord j r s-coord j r (s-b)) * r = mesh j ^ 2 * b := by
    rw [sub_mul,coord_id j s h.pos,coord_id j (s-b) h.pos,Nat.cast_sub t.hb]
    ring
  have g := mul_le_mul_of_nonneg_left f (mesh_pos j).le
  have y := (advance p (by have := v.1; omega) t.deneq).2
  have w : (level j:ℝ) ≤ 16*(r:ℝ) := by exact_mod_cast h.large
  have z := mul_le_mul_of_nonneg_left w (width_pos (by omega : 0 < j) (i-1)).le
  have u : 0 ≤ mesh j ^ 2 * b := by positivity
  have d : 0 ≤ mesh j * a := mul_nonneg (mesh_pos j).le (Nat.cast_nonneg _)
  constructor <;> apply (mul_le_mul_iff_left₀ rp).mp <;> linarith

end Gap

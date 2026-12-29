module
public import Gap.Error

/-! Affine estimates for a pair of part sizes. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

noncomputable def mesh (j : ℕ) : ℝ := (side j:ℝ)^2
noncomputable def coord (j r s : ℕ) : ℝ := mesh j ^ 2 * s / r
noncomputable def plane (j i r s : ℕ) : ℝ :=
  (r:ℝ)/mesh j * (intercept j i - 24) + mesh j * s / i

lemma mesh_pos (j : ℕ) : 0 < mesh j := by
  have := side_pos j
  unfold mesh
  positivity

lemma grid_id (j : ℕ) : (spread j:ℝ) * mesh j = level j := by
  unfold mesh
  exact_mod_cast level_eq j

lemma mesh_sq (j : ℕ) : mesh j ^ 2 = (side j:ℝ)^4 := by
  unfold mesh
  ring

lemma coord_id (j s : ℕ) (a : 0 < r) : coord j r s * r = mesh j ^ 2 * s :=
  div_mul_cancel₀ _ (by positivity)

lemma plane_line (j i s : ℕ) (a : 0 < r) :
    plane j i r s = (r:ℝ)/mesh j * (line j i (coord j r s) - 24) := by
  have p := mesh_pos j
  rw [plane,line_eq,coord]
  by_cases e : i = 0
  · simp [e]
  field_simp
  ring

lemma rescale (j s : ℕ) (a : 0 < r) :
    (r:ℝ)/mesh j * (2*Real.sqrt (coord j r s)) = target r s := by
  have p := mesh_pos j
  have nn : 0 ≤ coord j r s := by unfold coord; positivity
  have e : ((r:ℝ)/mesh j * (2*Real.sqrt (coord j r s)))^2 = target r s ^ 2 := by
    rw [target_sq,mul_pow,mul_pow,Real.sq_sqrt nn,coord]
    field_simp
    ring
  have nn' : 0 ≤ (r:ℝ)/mesh j * (2*Real.sqrt (coord j r s)) := by positivity
  nlinarith [target_nn r s]

lemma plane_bounds (p : 8 ≤ j) (v : Valid j i) (a : 0 < r) (h : r ≤ level j)
    (c : Cell j i (coord j r s)) :
    target r s - 33 * spread j ≤ plane j i r s ∧ plane j i r s ≤ target r s := by
  have u := mesh_pos j
  have w : (r:ℝ)/mesh j ≤ spread j := by
    apply (div_le_iff₀ u).mpr
    rw [grid_id]
    exact_mod_cast h
  have nn : 0 ≤ coord j r s := by unfold coord; positivity
  have nn' : 0 ≤ (r:ℝ)/mesh j := by positivity
  obtain ⟨b,d⟩ := line_error p v c (Real.sqrt_nonneg _) (Real.sq_sqrt nn)
  have f := mul_le_mul_of_nonneg_left b nn'
  have g := mul_le_mul_of_nonneg_left d nn'
  rw [plane_line j _ _ a,← rescale j s a]
  constructor <;> linarith

end Gap

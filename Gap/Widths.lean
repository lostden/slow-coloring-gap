module
public import Gap.Moments

/-! Cell widths and the exact sums over square-indexed intervals. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

def Permitted (j m : ℕ) : Prop := 8 ≤ j ∧ 1 ≤ m ∧ m ≤ 3*side j

def Suitable (j m : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ i, reserve j i ≤ w i) ∧ (Permitted j m →
    (∑ i ∈ band m, w i) = ((m:ℝ)+1)^4-(m:ℝ)^4 ∧
    (∑ i ∈ band m, w i/i) = 2*(((m:ℝ)+1)^2-(m:ℝ)^2))

lemma suitable_exists (j m : ℕ) : ∃ w, Suitable j m w := by
  by_cases h : Permitted j m
  · obtain ⟨x,y,hx,hy,a,b⟩ := reserve_moment j h.1 h.2.1 h.2.2
    have hm := h.2.1
    have u : m^2 ∈ band m := mem_Ico.mpr ⟨le_rfl,by nlinarith⟩
    have v : m^2+2*m ∈ band m := mem_Ico.mpr ⟨by omega,by nlinarith⟩
    refine ⟨fun i => reserve j i + (if i=m^2 then x else 0) +
      (if i=m^2+2*m then y else 0), ?_, fun _ => ⟨?_,?_⟩⟩
    · intro i
      dsimp
      split_ifs <;> linarith
    · simpa [sum_add_distrib,u,v] using a
    · simp only [add_div, sum_add_distrib, ite_div,zero_div]
      simpa [u,v] using b
  · exact ⟨reserve j, fun i => le_rfl, fun e => False.elim (h e)⟩

noncomputable def width (j i : ℕ) := (suitable_exists j (Nat.sqrt i)).choose i

lemma width_ge (j i : ℕ) : reserve j i ≤ width j i :=
  (suitable_exists j (Nat.sqrt i)).choose_spec.1 i

lemma width_pos (p : 0 < j) (i : ℕ) : 0 < width j i :=
  (reserve_pos p i).trans_le (width_ge j i)

lemma width_totals (h : Permitted j m) :
    (∑ i ∈ band m, width j i) = ((m:ℝ)+1)^4-(m:ℝ)^4 ∧
    (∑ i ∈ band m, width j i/i) = 2*(((m:ℝ)+1)^2-(m:ℝ)^2) := by
  have a (i : ℕ) (il : i ∈ band m) : width j i = (suitable_exists j m).choose i := by
    have := mem_band.mp il
    subst m
    rfl
  have b := (suitable_exists j m).choose_spec.2 h
  exact ⟨(sum_congr rfl a).trans b.1, (sum_congr rfl (fun i h => by rw [a i h])).trans b.2⟩

end Gap

module
public import Gap.Widths

/-! Coordinates of the consecutive pieces and their square-index anchors. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

noncomputable def edge (j i : ℕ) : ℝ := 16 + ∑ k ∈ Ico 4 i, width j k
noncomputable def height (j i : ℕ) : ℝ := 8 + ∑ k ∈ Ico 4 i, width j k / k
noncomputable def line (j i : ℕ) (x : ℝ) := height j i + (x-edge j i)/i
noncomputable def intercept (j i : ℕ) := height j i - edge j i/i

lemma edge_next (j : ℕ) (h : 4 ≤ i) : edge j (i+1) = edge j i + width j i := by
  rw [edge,edge,sum_Ico_succ_top h,add_assoc]

lemma height_next (j : ℕ) (h : 4 ≤ i) : height j (i+1) = height j i + width j i/i := by
  rw [height,height,sum_Ico_succ_top h,add_assoc]

lemma edge_interval (j : ℕ) (l : 4 ≤ a) (h : a ≤ b) :
    edge j b = edge j a + ∑ i ∈ Ico a b, width j i := by
  rw [edge,edge,add_assoc, sum_Ico_consecutive _ l h]

lemma height_interval (j : ℕ) (l : 4 ≤ a) (h : a ≤ b) :
    height j b = height j a + ∑ i ∈ Ico a b, width j i/i := by
  rw [height,height,add_assoc, sum_Ico_consecutive _ l h]

lemma edge_mono (p : 0 < j) (l : 4 ≤ a) (h : a ≤ b) :
    edge j a ≤ edge j b := by
  rw [edge_interval j l h]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => (width_pos p i).le)

lemma anchors (p : 8 ≤ j) (l : 2 ≤ m) (h : m ≤ 3*side j+1) :
    edge j (m^2) = (m:ℝ)^4 ∧ height j (m^2) = 2*(m:ℝ)^2 := by
  induction m, l using Nat.le_induction with
  | base => norm_num [edge,height]
  | succ m hm ih =>
    obtain ⟨e,r⟩ := ih (by omega)
    obtain ⟨a,b⟩ := width_totals (show Permitted j m from ⟨p,by omega,by omega⟩)
    have u : 4 ≤ m^2 := by nlinarith
    have v : m^2 ≤ (m+1)^2 := by nlinarith
    unfold band at a b
    rw [edge_interval j u v,height_interval j u v,e,r,a,b]
    push_cast
    constructor <;> ring

def Cell (j i : ℕ) (x : ℝ) := edge j i ≤ x ∧ x ≤ edge j (i+1)
def Valid (j i : ℕ) := 4 ≤ i ∧ i < (3*side j+1)^2

lemma locate {l : ℕ} (h : l < u) (a : edge j l ≤ x) (b : x ≤ edge j u) :
    ∃ i, l ≤ i ∧ i < u ∧ Cell j i x := by
  induction u, h using Nat.le_induction with
  | base => exact ⟨l,le_rfl,by omega,a,b⟩
  | succ u v ih =>
    rcases le_total x (edge j u) with hx|hx
    · obtain ⟨i,d,e,t⟩ := ih hx
      exact ⟨i,d,by omega,t⟩
    · exact ⟨u,by omega,by omega,hx,b⟩

lemma cell_exists (p : 8 ≤ j) (l : 16 ≤ x) (u : x ≤ 16*(side j:ℝ)^4) :
    ∃ i, Valid j i ∧ Cell j i x := by
  have b := side_size p
  have h : 4 < (3*side j+1)^2 := by nlinarith
  have a : edge j 4 ≤ x := by simpa [edge] using l
  have e := (anchors (m := 3*side j+1) p (by omega) le_rfl).1
  have t : x ≤ edge j ((3*side j+1)^2) := by
    rw [e]
    push_cast
    have g : 2*(side j:ℝ) ≤ 3*side j+1 := by linarith [Nat.cast_nonneg (α := ℝ) (side j)]
    have w := pow_le_pow_left₀ (by positivity) g 4
    linarith
  obtain ⟨i,d,f,c⟩ := locate h a t
  exact ⟨i,⟨d,f⟩,c⟩

lemma Valid.band (v : Valid j i) :
    ∃ m, 2 ≤ m ∧ m ≤ 3*side j ∧ i ∈ Gap.band m := by
  have h := mem_band.mpr (rfl : Nat.sqrt i = Nat.sqrt i)
  obtain ⟨l,u⟩ := mem_Ico.mp h
  obtain ⟨a,b⟩ := v
  refine ⟨_,?_,?_,h⟩
  · by_contra! e
    nlinarith
  · by_contra! e
    nlinarith

end Gap

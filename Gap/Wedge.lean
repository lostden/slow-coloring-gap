module
public import Gap.Edges

/-! Bounding the polygonal curve between the two extreme slopes. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

lemma piece_bounds (a : 0 < u) (l : u ≤ i) (h : i ≤ v) (g : 0 ≤ x) :
    x / v ≤ x / i ∧ x / i ≤ x / u := by
  have u0 : (0:ℝ) < u := by exact_mod_cast a
  have l' : (u:ℝ) ≤ i := by exact_mod_cast l
  have h' : (i:ℝ) ≤ v := by exact_mod_cast h
  exact ⟨div_le_div_of_nonneg_left g (u0.trans_le l') h',div_le_div_of_nonneg_left g u0 l'⟩

lemma wedge (p : 0 < j) (a : 4 ≤ u) (l : u ≤ i) (h : i < v) (c : Cell j i x) :
    edge j u ≤ x ∧ x ≤ edge j v ∧
    height j u + (x-edge j u)/v ≤ line j i x ∧
    line j i x ≤ height j u + (x-edge j u)/u := by
  have lo := (edge_mono p a l).trans c.1
  have hi := c.2.trans (edge_mono p (by omega) (show i+1 ≤ v from h))
  have q (k : ℕ) (hk : k ∈ Ico u i) :
      width j k/v ≤ width j k/k ∧ width j k/k ≤ width j k/u := by
    obtain ⟨t,w⟩ := mem_Ico.mp hk
    exact piece_bounds (by omega) t (by omega) (width_pos p k).le
  have s := sum_le_sum (fun k h => (q k h).1)
  have t := sum_le_sum (fun k h => (q k h).2)
  have aux (n : ℕ) : (∑ k ∈ Ico u i, width j k/n) = (edge j i-edge j u)/n := by
    rw [edge_interval j a l,add_sub_cancel_left]
    simp_rw [div_eq_mul_inv]
    rw [sum_mul]
  rw [aux] at s t
  have r := height_interval j a l
  obtain ⟨b,d⟩ := piece_bounds (by omega : 0 < u) l h.le (sub_nonneg.mpr c.1)
  refine ⟨lo,hi,?_,?_⟩
  · unfold line
    rw [r,show x - edge j u = edge j i - edge j u + (x-edge j i) by ring,add_div]
    linarith
  · unfold line
    rw [r,show x - edge j u = edge j i - edge j u + (x-edge j i) by ring,add_div]
    linarith

lemma band_info (p : 8 ≤ j) (v : Valid j i) (c : Cell j i x) :
    ∃ m, 2 ≤ m ∧ i ∈ band m ∧ (m:ℝ)^4 ≤ x ∧ x ≤ ((m:ℝ)+1)^4 ∧
      2*(m:ℝ)^2 + (x-(m:ℝ)^4)/((m:ℝ)+1)^2 ≤ line j i x ∧
      line j i x ≤ 2*(m:ℝ)^2 + (x-(m:ℝ)^4)/(m:ℝ)^2 := by
  obtain ⟨m,l,h,hi⟩ := v.band
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  have w := wedge (by omega : 0 < j) (by nlinarith) a b c
  obtain ⟨d,e⟩ := anchors p l (by omega)
  rw [d,e,(anchors (m := m+1) p (by omega) (by omega)).1] at w
  push_cast at w
  exact ⟨m,l,hi,w⟩

end Gap

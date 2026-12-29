module
public import Gap.Clearance

/-! Transporting the score estimate through either possible response. -/
@[expose] public section
namespace Gap
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

lemma Active.move_left (h : Active j r s) (v : Valid j i) (c : Cell j i (coord j r s))
    (t : Marks j i r s a b) :
    ∃ k, Valid j k ∧ Cell j k (coord j (r-a) s) ∧
      plane j i r s ≤ plane j k (r-a) s + b := by
  obtain ⟨l,u⟩ := h.horizontal v c t
  rcases le_total (coord j (r-a) s) (edge j (i+1)) with e|e
  · exact ⟨i,v,⟨c.1.trans l,e⟩,
      horizontal_cost h.tier t.ha v (by omega : i ≤ i+1) t.left s⟩
  · have f := (h.inside v c).2.2
    have g := plane_compare h.pos (line_forward v.1 c.2)
    refine ⟨i+1,f,⟨e,?_⟩,g.trans (horizontal_cost h.tier t.ha f le_rfl t.left s)⟩
    rw [edge_next j f.1]
    linarith [c.2]

lemma Active.move_right (h : Active j r s) (v : Valid j i) (c : Cell j i (coord j r s))
    (t : Marks j i r s a b) :
    ∃ k, Valid j k ∧ Cell j k (coord j r (s-b)) ∧
      plane j i r s ≤ plane j k r (s-b) + a := by
  obtain ⟨l,u⟩ := h.vertical v t
  rcases le_total (edge j i) (coord j r (s-b)) with e|e
  · exact ⟨i,v,⟨e,l.trans c.2⟩,vertical_cost t.hb v (by omega : i ≤ i+1) t.right r⟩
  · have f := (h.inside v c).2.1
    have eq : i-1+1 = i := by have := v.1; omega
    have g := line_backward f.1 (show edge j (i-1+1) ≤ coord j r s by rw [eq]; exact c.1)
    rw [eq] at g
    refine ⟨i-1,f,⟨?_,by rw [eq]; exact e⟩,
      (plane_compare h.pos g).trans (vertical_cost t.hb f eq.ge t.right r)⟩
    have z := edge_next j f.1
    rw [eq] at z
    linarith [c.1]

end Gap

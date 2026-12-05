import OMAStatements.S_mo_455541
import Mathlib
open OMA.S_mo_455541
private theorem zero_wedge {p q : ℕ} (hq : 0 < q) (A : Coeff p (p+q)) :
    wedgeCoeff A (0 : Fin q → Covector (p+q)) = 0 := by
  have hm (a : Fin p → Fin (p+q)) : minor a (0 : Fin q → Covector (p+q)) = 0 := by
    unfold minor
    apply Matrix.det_eq_zero_of_row_eq_zero (Fin.natAdd p ⟨0, hq⟩)
    intro j
    rw [Matrix.of_apply, Fin.addCases_right]
    simp
  simp [wedgeCoeff, hm]
theorem OMA.solution : type_of% @OMA.S_mo_455541.main := by
  intro p q hp hq X S ev z hz A
  have hn : DefTwo A ev → IsEmpty X := by
    intro h
    constructor
    intro x
    have hh := h (fun _ => z) x
    have he : (fun j : Fin q => ev z x) = 0 := by
      funext j
      exact hz x
    rw [he, zero_wedge hq] at hh
    exact (lt_irrefl 0) hh.2
  refine ⟨⟨hn, ?_⟩, ?_⟩
  · intro h s x
    exact (h.false x).elim
  · intro h x t ht
    exact ((hn h).false x).elim

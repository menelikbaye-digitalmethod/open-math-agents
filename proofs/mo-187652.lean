import OMAStatements.S_mo_187652
import Mathlib

open OMA.S_mo_187652

theorem OMA.solution : type_of% @OMA.S_mo_187652.main := by
  intro n m _ _ f _
  constructor
  · rintro ⟨g, _, hg⟩ x hx
    by_contra h
    push_neg at h
    apply hg x hx
    simp [map_sum, h]
  · intro h
    refine ⟨f, fun i => le_rfl, fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := h x hx
    rw [map_sum]
    simp only [map_mul]
    have hpos : 0 < ∑ k, MvPolynomial.eval x (f k) * MvPolynomial.eval x (f k) := by
      apply lt_of_lt_of_le (mul_self_pos.mpr hi)
      exact Finset.single_le_sum (f := fun k => MvPolynomial.eval x (f k) * MvPolynomial.eval x (f k))
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact hpos.ne'

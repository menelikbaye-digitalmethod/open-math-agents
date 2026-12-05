import OMAStatements.S_mo_324762
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324762.main := by
  intro A _ B I
  have h : I.comap B.subtype = RingHom.ker ((Ideal.Quotient.mk I).comp B.subtype) := by
    ext b
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  rw [h]
  exact ⟨RingHom.quotientKerEquivRange _⟩

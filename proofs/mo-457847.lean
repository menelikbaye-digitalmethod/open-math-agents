import OMAStatements.S_mo_457847
import Mathlib
open OMA.S_mo_457847

theorem OMA.solution : type_of% @OMA.S_mo_457847.main := by
  intro B hB t ht
  have h (p : (Fin 2 → ℤ) × Bool) : ‖starHeat B t p‖ = 1 := by
    rcases p with ⟨k,b⟩
    cases b <;> simp [starHeat, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  simp_rw [h]
  exact fun hs => one_ne_zero ((summable_const_iff _).mp hs)

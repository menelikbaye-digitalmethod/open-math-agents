import OMAStatements.S_mo_266445
import Mathlib
open OMA.S_mo_266445 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_266445.main := by
  refine ⟨3, X 2 ^ 2 * X 1 ^ 5, X 0, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro he
    have hh := congrArg (eval (fun _ : Fin 4 => (1 : ℂ))) he
    simpa using hh
  · intro a b ha hb v
    simp [scale] <;> ring
  · intro a b ha hb v
    simp [scale]
  · refine ⟨![1,0,0,1], ?_, ?_, ?_⟩ <;> norm_num [locus]
    aesop

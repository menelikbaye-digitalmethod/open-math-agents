import OMAStatements.S_mo_294222
import Mathlib

open OMA.S_mo_294222

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294222.main) := by
  classical
  intro h
  let K := CyclotomicField 4 ℚ
  have hcard : 1 < Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card]
    change 1 < Module.finrank ℚ (CyclotomicField 4 ℚ)
    have hh := @IsCyclotomicExtension.finrank 4 inferInstance ℚ (CyclotomicField 4 ℚ) _ _ _ _
      (CyclotomicField.isCyclotomicExtension 4 ℚ) (Polynomial.cyclotomic.irreducible_rat (by decide))
    rw [hh]
    decide
  obtain ⟨e, f, hef⟩ := Fintype.one_lt_card_iff.mp hcard
  let c : (K →ₐ[ℚ] ℂ) →₀ ℚ := Finsupp.single e 1 - Finsupp.single f 1
  have hc : c ≠ 0 := by
    intro hz
    have he := congrArg (fun z : (K →ₐ[ℚ] ℂ) →₀ ℚ => z e) hz
    simp [c, hef] at he
  apply h K 1 c one_ne_zero hc
  simp [c, period, Finsupp.linearCombination_single]

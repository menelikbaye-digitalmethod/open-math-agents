import OMAStatements.S_mo_350015
import Mathlib
open OMA.S_mo_350015
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_350015.main := by
  constructor
  · intro c P
    by_cases hc : c = 0
    · subst c
      haveI : Subsingleton (Localization.Away (0 : ℂ)) := IsLocalization.subsingleton (S := Localization.Away (0 : ℂ)) (Submonoid.mem_powers (0 : ℂ))
      exact ⟨1, 0, Subsingleton.elim _ _, P.isPrime.one_notMem, fun Q _ => Q.asIdeal.zero_mem⟩
    · exact ⟨1, 1, rfl, P.isPrime.one_notMem, fun Q h => False.elim ((Ideal.IsPrime.ne_top Q.isPrime) (Ideal.eq_top_of_isUnit_mem _ h (isUnit_iff_ne_zero.mpr hc)))⟩
  · intro h
    let P : PrimeSpectrum (Polynomial ℂ) := ⟨RingHom.ker (evalRingHom (0 : ℂ)), RingHom.ker_isPrime _⟩
    obtain ⟨a,b,e,ha,hb⟩ := h P
    have hinj := IsLocalization.injective (Localization.Away (X : Polynomial ℂ)) (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero : (X : Polynomial ℂ) ≠ 0))
    apply ha
    rw [hinj e]
    apply hb P
    change eval 0 X = (0 : ℂ)
    simp

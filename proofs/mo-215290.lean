import OMAStatements.S_mo_215290
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215290.main := by
  intro R _ _ M _ _ _
  classical
  let S := nonZeroDivisors R
  have : Module.Free (FractionRing R) (LocalizedModule S M) := Module.Free.of_divisionRing _ _
  obtain ⟨f, hf, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers S
    (LocalizedModule.mkLinearMap S M) (FractionRing R)
  have hf' : f ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hf
  have : IsDomain (Localization.Away f) := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (Submonoid.powers_le.mpr hf)
  have : Module.Finite (Localization.Away f) (LocalizedModule.Away f M) :=
    Module.Finite.of_isLocalizedModule (Submonoid.powers f) (LocalizedModule.mkLinearMap (Submonoid.powers f) M)
  refine ⟨f, hf', PrimeSpectrum.isOpen_basicOpen.dense ?_, _, ⟨(Module.finBasis _ _).equivFun⟩⟩
  exact ⟨⟨⊥, Ideal.isPrime_bot⟩, (PrimeSpectrum.mem_basicOpen _ _).mpr hf'⟩

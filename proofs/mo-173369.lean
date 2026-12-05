import OMAStatements.S_mo_173369
import Mathlib

/-!
# `R[[X]]` is flat over `R[X]` for Noetherian `R`

`R[[X]]` is the completion of the Noetherian ring `R[X]` at the ideal `(X)`, and the adic
completion of a Noetherian ring is flat over it. In Mathlib both facts are available for
multivariate polynomials (`MvPowerSeries.toAdicCompletionAlgEquiv`,
`AdicCompletion.flat_of_isNoetherian`), so we use one variable indexed by `Unit` and transport
along the ring isomorphism `R[X] ≃ MvPolynomial Unit R`, checking that the composite ring map
`R[X] → MvPolynomial Unit R → MvPowerSeries Unit R = R[[X]]` is the canonical inclusion.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_173369.main := by
  intro R _ _
  have h1 : Module.Flat (MvPolynomial Unit R) (MvPowerSeries Unit R) :=
    Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv Unit R).toLinearEquiv
  have h1' : (algebraMap (MvPolynomial Unit R) (MvPowerSeries Unit R)).Flat :=
    RingHom.flat_algebraMap_iff.mpr h1
  obtain ⟨e, he⟩ : ∃ e : R[X] ≃+* MvPolynomial Unit R,
      e = (MvPolynomial.uniqueAlgEquiv (R := R) Unit).symm.toRingEquiv := ⟨_, rfl⟩
  have h2 : (e : R[X] →+* MvPolynomial Unit R).Flat := RingHom.Flat.of_bijective e.bijective
  have h3 := h2.comp h1'
  have heq : (algebraMap (MvPolynomial Unit R) (MvPowerSeries Unit R)).comp
      (e : R[X] →+* MvPolynomial Unit R) = algebraMap R[X] (PowerSeries R) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [he]
      simp [MvPowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply']
      rfl
    · rw [he]
      simp [MvPowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply']
      rfl
  rw [heq] at h3
  exact RingHom.flat_algebraMap_iff.mp h3

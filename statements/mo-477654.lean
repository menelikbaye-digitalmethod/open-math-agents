import Mathlib

/-!
# Galois cohomology of imaginary abelian fields

Source: https://mathoverflow.net/questions/477654 (A. Maarefparvar, 2024-08-26; CC BY-SA).
Credit: @Toolbloxindex

The degree of every imaginary abelian number field divides the order of its first Galois cohomology group with coefficients in the units of its ring of integers. “More precisely, can we show that for an imaginary abelian field $K$, the order of the first cohomology group $H^1(Gal(K/\mathbb{Q}),U_K)$ is divisible by $[K:\mathbb{Q}]$?”

Conventions: The quantifier runs over fields in `Type` with Mathlib's `NumberField` instance and its canonical rational algebra. Imaginary means `NumberField.IsTotallyComplex`, and abelian means `IsAbelianGalois ℚ K`. The group `K ≃ₐ[ℚ] K` acts on the units of `NumberField.RingOfIntegers K` by restriction of automorphisms. `Additive` writes those units as a ℤ-module, and `Rep` packages the resulting action. `groupCohomology` at degree `1` gives the cohomology group as a ℤ-module. Its cardinality is expressed by `Nat.card` with finiteness required explicitly. The extension degree is `Module.finrank ℚ K`, and divisibility is in ℕ.

Not stated here: Zantema's separately cited biquadratic result and the answer's class-number-one formula and ramification-index argument.
-/

namespace OMA.S_mo_477654

/-- The ring-of-integers units, written additively, with the natural Galois action. -/
noncomputable def unitRepresentation (K : Type) [Field K] [NumberField K] :
    Rep ℤ (K ≃ₐ[ℚ] K) :=
  Rep.of (X := Additive (NumberField.RingOfIntegers K)ˣ)
    { toFun := fun σ =>
        (Units.map
          (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom.toMonoidHom
        ).toAdditive.toIntLinearMap
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
      [IsAbelianGalois ℚ K],
      let H := groupCohomology (unitRepresentation K) 1
      Finite H ∧ (Module.finrank ℚ K ∣ Nat.card H) := by
  sorry

end OMA.S_mo_477654

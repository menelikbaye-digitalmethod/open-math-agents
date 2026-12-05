import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture

/-!
# Reduction `ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one.R1`

Reduces Artin's conjecture on primitive roots (power variant, `b_0 ≡ 1 [MOD 4]`) to the Extended
Riemann Hypothesis (`H1`) and Hooley's conditional theorem (`H2`).
-/

-- Reduction ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one.R1 of Artin's Conjecture on Primitive Roots
-- Credit: @Prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Route: Hooley's conditional theorem. H2 is the solved statement
-- ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one
-- (the same claim assuming HooleyHypothesis a). H1 is the open Extended Riemann Hypothesis for
-- every number field, which gives HooleyHypothesis a for every a, since the splitting field of
-- X^k - a is a number field. main discharges the hypothesis of H2 with H1.

open ERH ArtinPrimitiveRootsConjecture

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_modeq_one_R1

/-- The Extended Riemann Hypothesis (`ERH.extended_riemann_hypothesis`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ExtendedRiemannHypothesis K

/-- Hooley's conditional Artin theorem
(`ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one`). -/
def H2 : Prop :=
  ∀ (a m b : ℕ), a = b ^ m → (∀ u v, 1 < u → b ≠ v ^ u) → 1 < m →
    Odd m → b.squarefreePart ≡ 1 [MOD 4] →
    HooleyHypothesis a →
    (S a).HasDensity
      (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p | p.Prime}

theorem main : H1 → H2 → type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one := by
  intro h1 h2
  intro a m b ha hb hm₁ hm₂ hb'
  exact h2 a m b ha hb hm₁ hm₂ hb' (fun k _ => @h1 _ _ (NumberField.of_module_finite ℚ _))

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_modeq_one_R1

import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture

/-!
# Reduction `ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i.R2`

Reduces Artin's conjecture on primitive roots (first half) to the Extended Riemann Hypothesis
(`H1`) and Hooley's conditional theorem (`H2`).
-/

-- Reduction ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i.R2 of Artin's Conjecture on Primitive Roots
-- Credit: @Prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Route: Hooley's conditional theorem. H2 is the solved statement
-- ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.i (Artin's conjecture,
-- first half, assuming HooleyHypothesis a). H1 is the open Extended Riemann Hypothesis for
-- every number field, which gives HooleyHypothesis a for every a, since the splitting field of
-- X^k - a is a number field. main discharges the hypothesis of H2 with H1.

open ERH ArtinPrimitiveRootsConjecture

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R2

/-- The Extended Riemann Hypothesis (`ERH.extended_riemann_hypothesis`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ExtendedRiemannHypothesis K

/-- Hooley's conditional Artin theorem, first half
(`ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.i`). -/
def H2 : Prop :=
  ∀ (a : ℤ), ¬IsSquare a → a ≠ -1 → HooleyHypothesis a →
    ∃ x > 0, (S a).HasDensity x {p | p.Prime}

theorem main : H1 → H2 → type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i := by
  intro h1 h2 a ha ha'
  exact h2 a ha ha' (fun k _ => @h1 _ _ (NumberField.of_module_finite ℚ _))

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R2

import Mathlib

/-! Source: https://mathoverflow.net/questions/240379 -/

namespace OMA.S_mo_240379

open CategoryTheory

universe u

abbrev idealQuotient {R : Type u} [CommRing R] (I J : Ideal R) : ModuleCat.{u} R :=
  ModuleCat.of R (J.map (Ideal.Quotient.mk I))

/-- The short exact sequence of the ideal quotient and the two ring quotients gives projective dimension bounds. -/
theorem main : ∀ (R : Type u) [CommRing R] (I J : Ideal R), I ≤ J →
  ∀ n : ℕ,
    (HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n →
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ J)) (n + 1) →
      HasProjectiveDimensionLE (idealQuotient I J) n) ∧
    (HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) (n + 1) →
      HasProjectiveDimensionLE (idealQuotient I J) n →
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ J)) (n + 1)) ∧
    (HasProjectiveDimensionLE (idealQuotient I J) n →
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ J)) n →
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n) := by sorry

end OMA.S_mo_240379

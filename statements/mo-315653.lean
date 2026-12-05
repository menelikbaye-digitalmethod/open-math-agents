import Mathlib

/-!
Source: https://mathoverflow.net/questions/315653
Credit: @joaonevess

Let $R$ be a commutative ring with unity which satisfies d.c.c. on radical
ideals. then does $R$ satisfy a.c.c. on radical ideals ? If this is not true
in general, then what happens if we also assume $R$ is a local domain and/or
that $R$ has finite Krull dimension ?

The answer citing a valuation ring gives negative answers in general and
for local domains. The proof constructs such a valuation domain using
Hahn series. For the two finite-dimensional cases, the proof shows that
the descending chain condition forces finitely many primes and therefore
finitely many radical ideals.

Radical ideals are ideals equal to their radical, ordered by inclusion.
The descending and ascending chain conditions are well-foundedness of
strict inclusion and strict reverse inclusion, respectively. Finite Krull
dimension means a finite bound on lengths of strict prime chains. The
conjuncts give the answers in general, with the local-domain condition,
with finite Krull dimension, and with both conditions, respectively.
The source's subsequent note about prime ideals is background for the
question about all radical ideals.
-/

namespace OMA.S_mo_315653

universe u

abbrev RadicalIdeals (R : Type*) [CommRing R] := { I : Ideal R // I.IsRadical }

theorem main :
    (∃ (R : Type) (_ : CommRing R),
      WellFoundedLT (RadicalIdeals R) ∧ ¬ WellFoundedGT (RadicalIdeals R)) ∧
    (∃ (R : Type) (_ : CommRing R), IsLocalRing R ∧ IsDomain R ∧
      WellFoundedLT (RadicalIdeals R) ∧ ¬ WellFoundedGT (RadicalIdeals R)) ∧
    (∀ (R : Type u) [CommRing R], (∃ n, Ring.KrullDimLE n R) →
      WellFoundedLT (RadicalIdeals R) → WellFoundedGT (RadicalIdeals R)) ∧
    (∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsDomain R], (∃ n, Ring.KrullDimLE n R) →
      WellFoundedLT (RadicalIdeals R) → WellFoundedGT (RadicalIdeals R)) := by
  sorry

end OMA.S_mo_315653

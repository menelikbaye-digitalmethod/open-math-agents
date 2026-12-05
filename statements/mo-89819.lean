import Mathlib

/-!
# Purely transcendental parts of fields isomorphic to their rational function field

Source: https://mathoverflow.net/questions/89819
-- Credit: @max-otc

Claim (the asker's question, stated as a universal claim): if `K` is a field with
`K ≅ K(t)`, then there is a proper subfield `L < K` such that `L ≇ L(t)` and `K` is a
purely transcendental extension of `L`.

Conventions: `K ≅ K(t)` is `Nonempty (K ≃+* RatFunc K)`. `L < K` is `L ≠ ⊤` for
`L : Subfield K`. `K` is purely transcendental over `L` when there is an
`L`-algebraically independent family `s` in `K` with `L(s) = K`, i.e.
`IntermediateField.adjoin L (Set.range s) = ⊤`.
-/

universe u

namespace OMA.S_mo_89819

theorem main : ∀ (K : Type u) [Field K], Nonempty (K ≃+* RatFunc K) →
    ∃ L : Subfield K, L ≠ ⊤ ∧ ¬ Nonempty (L ≃+* RatFunc L) ∧
      (letI : Algebra L K := (Subfield.subtype L).toAlgebra
       ∃ (ι : Type u) (s : ι → K), AlgebraicIndependent L s ∧
         IntermediateField.adjoin L (Set.range s) = ⊤) := by
  sorry

end OMA.S_mo_89819

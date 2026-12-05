import Mathlib

/-!
# Lie algebras with "trivial" Killing form

Source: https://mathoverflow.net/questions/495981
Credit: @thomasfredrickson

The question: let `g` be a finite-dimensional Lie algebra over a field of characteristic
`p ≠ 0, 2, 3`, whose Killing form `Tr(ad_x ad_y)` vanishes identically. Is `g` solvable?

Formalization notes:
* `main` is the claim asked about: every such Lie algebra is solvable.
* The field `K` and the Lie algebra `L` live in `Type`; the characteristic is `ringChar K`,
  and `ringChar K ≠ 0, 2, 3` is the hypothesis `p ≠ 0, 2, 3` of the question.
* `killingForm K L` is Mathlib's Killing form `(x, y) ↦ trace (ad x ∘ ad y)`, and
  `killingForm K L = 0` says it is identically zero. `LieAlgebra.IsSolvable L` is Mathlib's
  solvability (the derived series reaches `⊥`).
-/

namespace OMA.S_mo_495981

theorem main :
    ∀ (K : Type) [Field K], ringChar K ≠ 0 → ringChar K ≠ 2 → ringChar K ≠ 3 →
      ∀ (L : Type) [LieRing L] [LieAlgebra K L] [FiniteDimensional K L],
        killingForm K L = 0 → LieAlgebra.IsSolvable L := by
  sorry

end OMA.S_mo_495981

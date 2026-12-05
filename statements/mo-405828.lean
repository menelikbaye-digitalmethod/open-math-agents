import Mathlib

/-!
# Index of norm $ 1 $ subgroup in a cyclic extension

Source: https://mathoverflow.net/questions/405828 (Sky, 9 October 2021)
Credit: @sobrien032

Question: “Now what is the index of the subgroup $ U $ of $ L^{\times} $?”

`main` states that the index is exactly `ℵ₀`. LSpice identifies the quotient with the norm
image and proves infinitude in the comments, and GH from MO gives the exact countable index.
See https://mathoverflow.net/questions/405828#comment1040506_405828 and
https://mathoverflow.net/questions/405828#comment1040556_405828.

Conventions:
* `L` ranges over finite-dimensional Galois field extensions of `ℚ`. The natural number `n`
  satisfies `[L : ℚ] = 2n`. The degree of a field extension is positive, which excludes `n = 0`.
* The chosen `σ : L ≃ₐ[ℚ] L` generates the entire Galois group, expressed by
  `Subgroup.zpowers σ = ⊤`. This also expresses cyclicity.
* `Lˣ` is the group of nonzero field elements as units. `normOne L` is the kernel of the
  field norm on units, so its elements are exactly those with norm `1`.
* The index is `Cardinal.mk` of the type of left cosets of `normOne L` in `Lˣ`.
* The Hilbert 90 isomorphism in the note is background. The question in the body asks for the
  index. Sky later asks in a comment which rationals occur as norms, a separate question at
  https://mathoverflow.net/questions/405828#comment1040582_405828.
-/

namespace OMA.S_mo_405828

open scoped Cardinal

/-- The subgroup of units of `L` whose norm to `ℚ` is `1`. -/
noncomputable def normOne (L : Type*) [Field L] [Algebra ℚ L] : Subgroup Lˣ :=
  (Units.map (Algebra.norm ℚ : L →* ℚ)).ker

/-- The norm-one subgroup has countably infinite index. -/
theorem main : ∀ (L : Type*) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (n : ℕ), Module.finrank ℚ L = 2 * n →
    ∀ σ : L ≃ₐ[ℚ] L, Subgroup.zpowers σ = ⊤ →
    Cardinal.mk (Lˣ ⧸ normOne L) = ℵ₀ := by
  sorry

end OMA.S_mo_405828

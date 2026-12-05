import Mathlib

/-!
# Filtration over tensor product

Source: https://mathoverflow.net/questions/384776 (Pierre21, 23 February 2021)
Credit: @sobrien032

Question (MathOverflow 384776, Pierre21). Let
`M ⊃ M_1 ⊃ … ⊃ M_n ⊃ …` and `N ⊃ N_1 ⊃ … ⊃ N_n ⊃ …`
be exhaustive decreasing filtrations of modules over a commutative integral ring `R`.
Is there a filtration on `M ⊗_R N` such that
`Gr_k(M ⊗_R N) = ⨁_{i + j = k} (M_i / M_{i + 1}) ⊗_R (N_j / N_{j + 1})`?

`main` states the affirmative answer.

Conventions:
* A commutative integral ring is a commutative ring with no zero divisors (`CommRing` and
  `IsDomain`): the Bourbaki reading of the asker's integral ring.
* A filtration is `F : ℕ → Submodule R _`. The displayed module is step `0`, and the displayed
  `M_n` is step `n`. Decreasing means `Antitone`. The symbol `⊃` in the question is the usual
  non-strict filtration display. Steps need not drop at every index: the finite-dimensional
  vector-space case described in the question stabilizes, and a comment on the question uses a
  proper-inclusion symbol when a step is meant to be strict.
* Exhaustive means `F 0 = ⊤`. For a decreasing filtration indexed by `ℕ`, the union of the steps
  is the first step, which is the standard meaning of exhaustive in Bourbaki and in Deligne
  (the sources named in the comments). Separatedness, the intersection of the steps being `0`,
  is not assumed.
* The output is a filtration in that same sense: antitone, and equal to the whole tensor product
  at step `0`.
* `Gr_k = F k / F (k + 1)` is the quotient of the submodule `F k` by the preimage of
  `F (k + 1)` along the inclusion of `F k`. When the filtration is antitone, that preimage is
  `F (k + 1)` itself.
* The displayed equality is an isomorphism of `R`-modules (`LinearEquiv`). No preferred map is
  required. The direct sum is indexed by `i : Fin (k + 1)`, sent to the pair
  `(i, k - i)`. For such an `i` one has `i ≤ k`, so the natural-number subtraction is exact and
  runs once through every pair of natural numbers adding to `k`. The Lean name of the degree-`k`
  piece is `grPiece`; Mathlib already uses the name `grade` for graded orders.
* The quantifiers range over `Type`, the universe of sets. A module in this question is a set
  with its operations, and the claim is already false for those modules.
* The subscript `r` on one tensor product in the question is read as `R`.
* Not stated: the request for a reference or an exposition, and the reminder that the equality
  holds for finite-dimensional vector spaces via the sum of pure tensors. The flatness variant
  asked about in the comments is a different claim.
-/

namespace OMA.S_mo_384776

open scoped TensorProduct

/-- The degree-`k` piece `F k / F (k + 1)` of a filtration `F`. -/
abbrev grPiece {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (k : ℕ) : Type _ :=
  F k ⧸ (F (k + 1)).comap (F k).subtype

/-- `⨁_{i + j = k} (M_i / M_{i + 1}) ⊗_R (N_j / N_{j + 1})`. -/
abbrev gradedSum {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (FM : ℕ → Submodule R M) (FN : ℕ → Submodule R N) (k : ℕ) : Type _ :=
  DirectSum (Fin (k + 1)) fun i =>
    grPiece FM (i : ℕ) ⊗[R] grPiece FN (k - (i : ℕ))

/-- Every exhaustive decreasing filtration of `M` and of `N` admits an exhaustive decreasing
filtration of `M ⊗[R] N` whose degree-`k` piece is the degree-`k` piece of the tensor product of
the two associated graded modules. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R]
      (M : Type) [AddCommGroup M] [Module R M]
      (N : Type) [AddCommGroup N] [Module R N]
      (FM : ℕ → Submodule R M) (FN : ℕ → Submodule R N),
      Antitone FM → Antitone FN → FM 0 = ⊤ → FN 0 = ⊤ →
      ∃ FT : ℕ → Submodule R (M ⊗[R] N),
        Antitone FT ∧ FT 0 = ⊤ ∧
        ∀ k : ℕ, Nonempty (grPiece FT k ≃ₗ[R] gradedSum FM FN k) := by
  sorry

end OMA.S_mo_384776

import Mathlib

/-!
# Existence of a block design

Xi Wu asks for an ordered family of blocks with two consecutive chunks of
predecessors. Each chunk must avoid its own forbidden subset of the new block.
Source: https://mathoverflow.net/questions/215361
Credit: @olenzma

This is the initial two-chunk question. We take the universal fraction β < 1
to be positive, as in the source's constructions. Allowing β = 0 would let
both forbidden subsets be empty. The source explicitly allows empty chunks.
-/

namespace OMA.S_mo_215361

/-- A cut at c assigns predecessor indices below c to the first chunk and
those from c through t - 1 to the second chunk, using zero-based indices. -/
def HasTwoChunkDesign (d m ℓ : ℕ) (β : ℝ) : Prop :=
  ∃ S : Fin m → Finset (Fin d),
    (∀ t, (S t).card = ℓ) ∧
    ∀ t, ∃ (A B : Finset (Fin d)) (c : ℕ),
      A ⊆ S t ∧ B ⊆ S t ∧ Disjoint A B ∧
      β * ℓ ≤ A.card ∧ β * ℓ ≤ B.card ∧ c ≤ t.val ∧
      (∀ j : Fin m, j.val < c → Disjoint (S j) A) ∧
      (∀ j : Fin m, c ≤ j.val → j < t → Disjoint (S j) B)

/-- A fixed constant C witnesses the linear bound on the universe size. -/
theorem main :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∃ C L : ℕ, ∀ ℓ ≥ L,
      ∃ d : ℕ, d ≤ C * ℓ ∧ HasTwoChunkDesign d (ℓ ^ 2) ℓ β := by
  sorry

end OMA.S_mo_215361

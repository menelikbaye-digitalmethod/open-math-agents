import Mathlib

open scoped Kronecker

namespace OMA.S_mo_362373

/-- Matrix-level ingredients for the projective tensor-product map in the
    question: Kronecker product preserves multiplication and changing either
    representative by a nonzero scalar changes the result by a nonzero scalar.
    The induced map on PGL and the Galois-cohomology identification are not
    constructed here.
    Source: https://mathoverflow.net/questions/362373
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (K : Type) [Field K] (m n : ℕ)
    (A A' : Matrix (Fin m) (Fin m) K) (B B' : Matrix (Fin n) (Fin n) K)
    (a b : K), a ≠ 0 → b ≠ 0 →
    ((A * A') ⊗ₖ (B * B') = (A ⊗ₖ B) * (A' ⊗ₖ B')) ∧
    (∃ c : K, c ≠ 0 ∧ (a • A) ⊗ₖ (b • B) = c • (A ⊗ₖ B)) := by
  sorry

end OMA.S_mo_362373
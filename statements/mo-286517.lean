import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Maximizing a subset of the binary vector space such that no sum of four distinct elements is zero

Source: https://mathoverflow.net/questions/286517 (Joakim Færgeman, 20 November 2017).
Credit: @yhay81

The question asks for the largest size of a subset of the `2k`-dimensional vector space over
`𝔽₂` in which no four distinct elements sum to zero.

A comment on the question gives an explicit lower bound: view the space as the plane
`𝔽_{2^k} × 𝔽_{2^k}` over the field with `2^k` elements and take all vectors `(x, 1/x)` with
`x ≠ 0`; this gives `2^k - 1` vectors with no four distinct ones summing to zero. That claim is
stated here, with `GaloisField 2 k` as the field with `2^k` elements: the plane
`GaloisField 2 k × GaloisField 2 k` has dimension `2k` over `ZMod 2`, and it contains a set of
`2^k - 1` vectors in which no four distinct elements sum to zero.

Not stated here: the exact maximum, which the question asks for and which stays open in the
thread, and the other bounds discussed in the comments.
-/

namespace OMA.S_mo_286517

/-- For `k ≥ 1`, the `2k`-dimensional `𝔽₂`-space `𝔽_{2^k} × 𝔽_{2^k}` contains `2^k - 1` vectors
no four distinct of which sum to zero. -/
theorem main :
    ∀ k : ℕ, k ≠ 0 →
      Module.finrank (ZMod 2) (GaloisField 2 k × GaloisField 2 k) = 2 * k ∧
      ∃ S : Finset (GaloisField 2 k × GaloisField 2 k), S.card = 2 ^ k - 1 ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a + b + c + d ≠ 0 := by
  sorry

end OMA.S_mo_286517

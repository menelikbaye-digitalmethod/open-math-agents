import Mathlib

/-!
# 'Center' of a set of binary strings

Source: https://mathoverflow.net/questions/480289

Credit: @max-otc

Claim (the asker's expected direction): for n ≥ 1, if A ⊆ {0,1}^(4n) has |A| ≤ 2n+1 and all pairwise Hamming distances in A are at most 2n, then some binary string s of length 4n is within Hamming distance 2n-1 of every element of A.
Conventions: n ≥ 1 (for n = 0 the claim would be false or meaningless, and the asker checked n = 1, 2). The center s is required to lie in the Hamming cube.
-/

namespace OMA.S_mo_480289

/-- For n ≥ 1, any set of at most 2n+1 binary strings of length 4n with diameter at most 2n
has a binary string within distance 2n-1 of all of them. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ A : Finset (Fin (4 * n) → Bool),
    A.card ≤ 2 * n + 1 →
    (∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ 2 * n) →
    ∃ s : Fin (4 * n) → Bool, ∀ x ∈ A, hammingDist s x ≤ 2 * n - 1 := by
  sorry

end OMA.S_mo_480289

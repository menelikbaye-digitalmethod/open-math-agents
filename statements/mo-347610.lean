import Mathlib

/-! # A nonasymptotic bound for the proposed 3-colouring search
The number of candidate subsets of size at most floor(n/3) obeys
`2^(n-floor(n/3)) * count ≤ 3^n`. Hence the enumeration cost is bounded by
approximately `(3 / 2^(2/3))^n`, apart from polynomial work per candidate.
This bounds the candidate enumeration; it does not analyze the counting code.
Source: https://mathoverflow.net/questions/347610
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_347610

theorem main : ∀ n : ℕ,
  2^(n - n/3) * (∑ k ∈ Finset.range (n/3+1), Nat.choose n k) ≤ 3^n := by sorry

end OMA.S_mo_347610
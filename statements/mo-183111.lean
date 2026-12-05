import Mathlib

/-!
# Zero's in the decimal representation of powers of 3

Source: https://mathoverflow.net/questions/183111
Credit: @JeremyDevs

Question (MathOverflow 183111, 2014). A friend asked for a way to prove that the decimal
representation of `3^k` always contains a zero for `k ≥ k_0`. Experimentally all the numbers
`3^k` for `69 ≤ k ≤ 20000` have a zero in their decimal representation, which suggests that
maybe `k_0 = 69`.

`main` states the claim to be proved: there is `k_0` such that for every `k ≥ k_0` the decimal
representation of `3^k` contains the digit `0`.

Conventions:
* The decimal digits of `3^k` are `Nat.digits 10 (3 ^ k)`.
-/

namespace OMA.S_mo_183111

/-- There is `k₀` such that the decimal representation of `3^k` contains a zero for all
`k ≥ k₀`. -/
theorem main : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 0 ∈ Nat.digits 10 (3 ^ k) := by
  sorry

end OMA.S_mo_183111

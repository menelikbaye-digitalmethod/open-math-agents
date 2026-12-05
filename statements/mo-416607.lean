import Mathlib

/-!
# No perfect patterns in the primes

Source: https://mathoverflow.net/questions/416607
Credit: @Stewasev

The source states the claim that the residues modulo 4 of consecutive primes cannot be
eventually alternating: there is no `n₀ ∈ ℕ` such that for all `n > n₀` one has
`p_{n+1} ≡ -p_n (mod 4)`, where `p_n` is the `n`-th smallest prime. The question asks for an
easy (unconditional) proof of this claim; the claim itself is stated here.

Here `p n = Nat.nth Nat.Prime n`, so the primes are indexed from `0` (`p 0 = 2`). The source
indexes from `1`; the shift by one does not change the statement, since it only asks whether
the congruence holds for all large enough indices.
-/

namespace OMA.S_mo_416607

/-- The `n`-th smallest prime, indexed from `0`. -/
noncomputable abbrev p (n : ℕ) : ℕ := Nat.nth Nat.Prime n

/-- There is no `n₀` such that `p (n+1) ≡ -p n (mod 4)` for all `n > n₀`. -/
theorem main :
    ¬ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → ((p (n + 1) : ℤ) ≡ -(p n : ℤ) [ZMOD 4]) := by
  sorry

end OMA.S_mo_416607

import Mathlib

/-!
# Coefficients for expansions of 1 - zeta_p

Source: https://mathoverflow.net/questions/404727

Let `p` be a prime and `ζ` be a primitive `p`-th root of unity in a field `K` of
characteristic zero (such as `ℚ_p(ζ_p)` or `ℂ`), so that `∑ i ∈ Finset.range p, ζ ^ i = 0`.
For every natural number `n`, `(1 - ζ) ^ n` can be written uniquely as an integer
linear combination `∑ i ∈ Finset.range (p - 1), c i * ζ ^ i`, and the coefficients
admit the closed form `c i = S i - S (p - 1)`, where
`S r = ∑_{k ≤ n, k % p = r} (-1)^k * choose n k`.
-/

namespace OMA.S_mo_404727

theorem main :
    ∀ {K : Type} [Field K] [CharZero K] (p : ℕ), p.Prime →
      ∀ (ζ : K), IsPrimitiveRoot ζ p → ∀ (n : ℕ),
        let S : ℕ → ℤ := fun r =>
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p = r),
            (-1 : ℤ) ^ k * (Nat.choose n k : ℤ)
        (1 - ζ) ^ n = ∑ i ∈ Finset.range (p - 1), ((S i - S (p - 1) : ℤ) : K) * ζ ^ i ∧
        ∀ (c : ℕ → ℤ),
          (1 - ζ) ^ n = ∑ i ∈ Finset.range (p - 1), (c i : K) * ζ ^ i →
          ∀ i < p - 1, c i = S i - S (p - 1) := by
  sorry

end OMA.S_mo_404727

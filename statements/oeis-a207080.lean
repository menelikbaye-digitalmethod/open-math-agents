import Mathlib

/-!
# OEIS A207080: smallest Carmichael k with phi(k) not dividing (k-1)^n

Source: https://oeis.org/A207080
Credit: Sudharsan Rajendiran

A207080(n) (offset 1, José María Grau Ribas, Feb 2012) is the smallest Carmichael number `k` such
that `phi(k)` does not divide `(k-1)^n`. The entry conjectures that `phi(a(n))` divides
`(a(n)-1)^(n+1)`. We state: for every `n ≥ 1` and every `k` that is the least Carmichael number
with `phi(k) ∤ (k-1)^n`, we have `phi(k) ∣ (k-1)^(n+1)`. (Phrasing it via `IsLeast` makes the
statement about `a(n)` whenever `a(n)` exists.)

Conventions: a Carmichael number is a composite `k > 1` with `b^(k-1) ≡ 1 (mod k)` for every `b`
coprime to `k`; `phi` is `Nat.totient`.
-/

namespace OMA.S_oeis_a207080

/-- `k` is a Carmichael number. -/
def IsCarmichael (k : ℕ) : Prop :=
  1 < k ∧ ¬ k.Prime ∧ ∀ b : ℕ, Nat.Coprime b k → b ^ (k - 1) ≡ 1 [MOD k]

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
      IsLeast {m | IsCarmichael m ∧ ¬ (Nat.totient m ∣ (m - 1) ^ n)} k →
      Nat.totient k ∣ (k - 1) ^ (n + 1) := by
  sorry

end OMA.S_oeis_a207080

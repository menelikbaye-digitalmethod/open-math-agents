import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# On odd perfect numbers and a GCD - Part II

Source: https://mathoverflow.net/questions/378402 (2020).
Credit: @yhay81

The question considers an odd perfect number `m = q^k n^2` in Eulerian form: `q` is the special
prime, `q ≡ k ≡ 1 (mod 4)` and `gcd(q, n) = 1`, and it studies `gcd(σ(q^k), σ(n^2))`, where
`σ = σ₁` is the sum of divisors. In a comment the asker states without proof: "If `n ∣ σ(n^2)`,
then it is easy to show that `gcd(σ(q^k), σ(n^2)) = σ(q^k)/2`."

That claim is stated here. Perfection is `σ(m) = 2m`; the hypotheses are exactly the ones the
question lists (`m` odd and perfect, `q` prime, `q ≡ k ≡ 1 (mod 4)`, `gcd(q, n) = 1`) together
with the comment's assumption `n ∣ σ(n^2)`. No odd perfect number is known, so the statement may
be vacuous; it is the conditional implication that is stated.

Not stated here: the question's request for a linear-combination formula for
`gcd(σ(q^k), σ(n^2))` in general, and the existence of odd perfect numbers.
-/

namespace OMA.S_mo_378402

/-- For an odd perfect number `q^k n^2` in Eulerian form with `n ∣ σ(n^2)`,
`gcd(σ(q^k), σ(n^2)) = σ(q^k)/2`. -/
theorem main :
    ∀ q k n : ℕ, q.Prime → q % 4 = 1 → k % 4 = 1 → Nat.Coprime q n → Odd (q ^ k * n ^ 2) →
      ArithmeticFunction.sigma 1 (q ^ k * n ^ 2) = 2 * (q ^ k * n ^ 2) →
      n ∣ ArithmeticFunction.sigma 1 (n ^ 2) →
      Nat.gcd (ArithmeticFunction.sigma 1 (q ^ k)) (ArithmeticFunction.sigma 1 (n ^ 2)) =
        ArithmeticFunction.sigma 1 (q ^ k) / 2 := by
  sorry

end OMA.S_mo_378402

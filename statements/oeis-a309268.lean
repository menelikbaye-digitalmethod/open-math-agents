import Mathlib

/-!
# OEIS A309268: Carmichael numbers m with A309132(m) < m

Source: https://oeis.org/A309268
Credit: Sudharsan Rajendiran

A309268 lists the Carmichael numbers `m` such that `A309132(m) < m`, where A309132(n) is the
denominator of `F(n) = A027641(n-1)/n + A027642(n-1)/n^2`, with `A027641(k)/A027642(k)` the `k`-th
Bernoulli number in lowest terms. The entry asks whether there are Carmichael numbers `m` such that
A309132(m) is prime (none exist below 2^64) and conjectures that there are no such Carmichael
numbers. We state this conjecture.

Conventions: a Carmichael number is a composite `m > 1` with `b^(m-1) ≡ 1 (mod m)` for every `b`
coprime to `m`. `B(k) = bernoulli k` (Mathlib's sign convention only affects `B(1)`, and `m - 1` is
even for every Carmichael number `m`); its numerator is `Rat.num` and denominator `Rat.den`, and
`F(m)` is computed in `ℚ`, whose `Rat.den` is the reduced denominator.
-/

namespace OMA.S_oeis_a309268

/-- `m` is a Carmichael number. -/
def IsCarmichael (m : ℕ) : Prop :=
  1 < m ∧ ¬ m.Prime ∧ ∀ b : ℕ, Nat.Coprime b m → b ^ (m - 1) ≡ 1 [MOD m]

/-- A309132(n): the denominator of `num(B(n-1))/n + den(B(n-1))/n^2`. -/
def A309132 (n : ℕ) : ℕ :=
  (((bernoulli (n - 1)).num : ℚ) / n + ((bernoulli (n - 1)).den : ℚ) / (n : ℚ) ^ 2).den

theorem main : ∀ m : ℕ, IsCarmichael m → ¬ (A309132 m).Prime := by
  sorry

end OMA.S_oeis_a309268

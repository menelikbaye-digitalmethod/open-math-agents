import Mathlib

/-!
# OEIS A189760: Iterated arithmetic derivatives ending in 5 -> 1 -> 0

Source: https://oeis.org/A189760
Credit: Antti Karttunen (Oct 02 2019)

The arithmetic derivative (OEIS A003415) is the function `D : ℕ → ℕ` given by `D(0) = D(1) = 0`,
`D(p) = 1` for prime `p`, and the Leibniz rule `D(a * b) = D(a) * b + a * D(b)`. Equivalently,
for every `n : ℕ`, `D(n) = ∑ p ∈ n.primeFactors, v_p(n) * (n / p)`.

OEIS A189760 lists the least nonnegative integer whose `n`-th arithmetic derivative is `0` while all
lower derivatives are nonzero. Observing that almost all known terms of A189760 reach `0` via the
tail `... -> 5 -> 1 -> 0`, Antti Karttunen asks whether there are indefinitely long sequences of
iterations of A003415 ending with steps `... -> 5 -> 1 -> 0`.

Conventions:
- If `arithmeticDerivative^[n] m = 5`, then automatically `arithmeticDerivative^[n + 1] m = 1`,
  `arithmeticDerivative^[n + 2] m = 0`, and `arithmeticDerivative^[k] m ≠ 0` for all `k ≤ n + 1`.
- Because every `x ≥ 2` has only finitely many preimages under `arithmeticDerivative` (any composite
  `m` has `D(m) ≥ √m`), the existence of arbitrarily long finite sequences ending at `5` is
  equivalent by König's lemma to the existence of an infinite backward sequence ending at `5`.
-/

namespace OMA.S_oeis_a189760

/-- The arithmetic derivative (OEIS A003415): `D(0) = D(1) = 0`, `D(p) = 1` for prime `p`,
and `D(a * b) = D(a) * b + a * D(b)`. -/
noncomputable def arithmeticDerivative (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- Antti Karttunen's question on OEIS A189760: there exist arbitrarily long sequences of
iterations of the arithmetic derivative ending with `... -> 5 -> 1 -> 0`. -/
theorem main : ∀ n : ℕ, ∃ m : ℕ, arithmeticDerivative^[n] m = 5 := by
  sorry

end OMA.S_oeis_a189760

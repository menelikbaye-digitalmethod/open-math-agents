import Mathlib

/-!
# OEIS A373490: arithmetic derivative a multiple of the primorial base log-function

Source: https://oeis.org/A373490
Credit: Sudharsan Rajendiran

A373490 lists the numbers `k` for which A003415(k) (the arithmetic derivative) is a multiple of
A276085(k) (the primorial base log-function: for `k = Prod p_i^(e_i)`, `A276085(k) = Sum e_i *
A002110(i-1)`, where `A002110(i-1)` is the product of the primes below `p_i`). The entry
(Antti Karttunen) conjectures: if a term is squarefree, then it must be a term of A369650
(1, 2, 10, 15, 5005, and possibly no others); in other words, if `A003415(k) = e * A276085(k)` with
`e > 1`, then `k` cannot be squarefree. We state the second (in other words) form, for `k ≥ 2`.

Conventions: `A003415(k) = Sum_{p | k} v_p(k) * (k / p)`; `A276085(k) = Sum_{p | k} v_p(k) * Prod_{q
prime, q < p} q`. For `k = 1` both vanish and the statement is void, so `k ≥ 2` is required.
-/

namespace OMA.S_oeis_a373490

/-- The arithmetic derivative A003415. -/
def ader (k : ℕ) : ℕ := ∑ p ∈ k.primeFactors, k.factorization p * (k / p)

/-- The primorial base log-function A276085. -/
def plog (k : ℕ) : ℕ :=
  ∑ p ∈ k.primeFactors, k.factorization p * ∏ q ∈ (Finset.range p).filter Nat.Prime, q

theorem main : ∀ k : ℕ, 2 ≤ k → Squarefree k → ∀ e : ℕ, 1 < e → ader k ≠ e * plog k := by
  sorry

end OMA.S_oeis_a373490

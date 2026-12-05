import Mathlib

/-!
# He's first supercongruence (from Gasper and Rahman's summation formula)

Source: https://arxiv.org/abs/2111.07595
Credit: @vincentmele

The desk statement is the abstract of Wei, "q-Supercongruences from Gasper and
Rahman's summation formula" (arXiv:2111.07595). The open conjecture named there
is the first of the two conjectures He proposed in [Proc. Amer. Math. Soc. 145
(2017), 501--508], restated as equation (1.5) of Wei's paper:

  for every prime `p ≡ 3 [MOD 4]`,
  `∑_{k=0}^{p-1} (6k+1) (1/2)_k^3 (1/4)_k / (k!^4 4^k) ≡ 0 (mod p^4)`,

where `(x)_k = x (x+1) ⋯ (x+k-1)` is the rising factorial.

Status note for reviewers: Wei's paper itself proves this conjecture
(Corollary 1.2 with `r = 1`: for every odd prime `p` with `p^r ≡ 3 [MOD 4]`
the same sum vanishes modulo `p^(r+3)`; the sentence right after Corollary 1.2
identifies the `r = 1` case with equation (1.5), i.e. He's first conjecture).
The statement below therefore formalizes a theorem of the literature, which
matches how this project treats literature-proved results: proving it in Lean
can follow Wei's route (creative microscoping plus the Chinese remainder
theorem for coprime polynomials, via Theorem 1.1 specialized at `n = p` and
`q → 1`).

Conventions of this translation:
* `poch x k` is the rising factorial `(x)_k`, computed over `ℚ`.
* `heSum p` is the truncated hypergeometric sum above, as a rational number.
* A congruence modulo `p^4` of a rational number is expressed through its
  reduction `ratMod p` in `ZMod (p^4)`: the rational is written in lowest
  terms and sent to numerator times inverse of denominator. This is
  meaningful here because for `k < p` the denominator `k!^4 4^k` is coprime
  to the odd prime `p`, so every summand, hence the whole sum, has
  denominator coprime to `p`; for such rationals `ratMod p q = 0` is exactly
  the supercongruence `q ≡ 0 (mod p^4)`.

Sanity check: verified numerically for the primes 3, 7, 11, 19, 23, 31, 43,
47, 59 (the numerator of the reduced sum is divisible by `p^4`, with `p = 3`
even by `p^5`), while the primes 5, 13, 17 with `p ≡ 1 [MOD 4]` fail (the sum
is only divisible by `p`), confirming that the mod-4 hypothesis is
load-bearing.
-/

namespace OMA.S_arxiv_2111_07595

/-- The rising factorial (Pochhammer symbol) `(x)_k = x (x+1) ⋯ (x+k-1)` over `ℚ`. -/
def poch (x : ℚ) (k : ℕ) : ℚ := ∏ j ∈ Finset.range k, (x + j)

/-- He's truncated hypergeometric sum
`∑_{k=0}^{p-1} (6k+1) (1/2)_k^3 (1/4)_k / (k!^4 4^k)`, as a rational number. -/
def heSum (p : ℕ) : ℚ :=
  ∑ k ∈ Finset.range p,
    (6 * k + 1 : ℚ) * poch (1 / 2 : ℚ) k ^ 3 * poch (1 / 4 : ℚ) k
      / ((Nat.factorial k : ℚ) ^ 4 * (4 : ℚ) ^ k)

/-- Reduction of a rational number modulo `p ^ 4`
(meaningful when `p` does not divide the denominator). -/
noncomputable def ratMod (p : ℕ) (q : ℚ) : ZMod (p ^ 4) :=
  (q.num : ZMod (p ^ 4)) * (q.den : ZMod (p ^ 4))⁻¹

/-- He's first conjecture (2017), equation (1.5) of arXiv:2111.07595: for
every prime `p ≡ 3 [MOD 4]`, the sum `heSum p` is `0` modulo `p ^ 4`. -/
theorem main :
    ∀ p : ℕ, p.Prime → p % 4 = 3 → ratMod p (heSum p) = 0 := by
  sorry

end OMA.S_arxiv_2111_07595

import Mathlib

/-!
# The actual size of the least quadratic non-residue

Source: https://mathoverflow.net/questions/419177
Credit: @journeyseeker29-dotcom

For an odd prime `p` let `n(p)` be the least positive quadratic non-residue modulo `p`. Under GRH,
`n(p) ≤ (log p)^2` (Ankeny; Lamzouri, Li and Soundararajan), and Montgomery showed that
`n(p) ≫ (log p)(log log p)` for infinitely many primes. The question asks for the correct exponent
`c` in `n(p) ≪ (log p)^c`.

Reading choice: the question has no stated conjectured value, so we state the standard precise
conjecture from the literature on its order of magnitude, which matches Montgomery's lower bound
(H. L. Montgomery, Topics in Multiplicative Number Theory, LNM 227, 1971; A. Granville and
K. Soundararajan, The distribution of values of L(1, chi_d), GAFA 13 (2003), where the heuristic
upper bound `n(p) ≪ log p · log log p` is discussed): there is a constant `C` with
`n(p) ≤ C · log p · log log p` for every odd prime `p`. In the question's terms this says the correct
exponent is `1`, up to the `log log p` factor.

Conventions: `n(p)` is the least `a > 0` such that `a` is not a square in `ZMod p` (for an odd prime
such an `a < p` exists). For every odd prime `p ≥ 3`, `log log p > 0`, so the bound for all odd primes
is equivalent to the asymptotic bound (finitely many primes are absorbed into `C`).
-/

namespace OMA.S_mo_419177

/-- The least positive quadratic non-residue modulo `p`. -/
noncomputable def leastNonResidue (p : ℕ) : ℕ :=
  sInf {a : ℕ | 0 < a ∧ ¬ IsSquare (a : ZMod p)}

/-- Conjecture: `n(p) = O(log p · log log p)` over the odd primes. -/
theorem main : ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → 3 ≤ p →
    (leastNonResidue p : ℝ) ≤ C * Real.log p * Real.log (Real.log p) := by
  sorry

end OMA.S_mo_419177

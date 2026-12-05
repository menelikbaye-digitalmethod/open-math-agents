import Mathlib

/-!
# Squarefree part of Mersenne numbers (MathOverflow 203502)

Source: https://mathoverflow.net/questions/203502 (CC BY-SA 4.0)

Question. Write `M_p = 2^p - 1 = a_p b_p^2` with `a_p` positive and squarefree, `p` prime. A paper
of Le Maohua ("On Mersenne numbers") is quoted as stating that the squarefree part of `M_p` is
greater than `(π p / log p)^2`; the asker asks how this result is obtained. `main` states the quoted
result as written: for every prime `p`, the squarefree part `a_p` exceeds `(π p / log p)^2`.

Formalization notes:
* The squarefree part is described relationally: for every factorization `2^p - 1 = a * b^2` with
  `a` squarefree, `a > (π p / log p)^2`. Such a factorization is unique (`b^2` is the largest square
  divisor), so this is exactly the quoted inequality for `a_p`.
* The comparison is made in `ℝ`; `log` is the natural logarithm.
* Status: as written, without a lower bound on `p`, the inequality fails for the small primes
  `p = 2, 3, 5, 7` (e.g. `p = 2`: `a_2 = 3` while `(2π / log 2)^2 > 36`). Whether it holds for all
  sufficiently large primes (the intended reading of the cited result) is not decided by this file.
-/

namespace OMA.S_mo_203502

theorem main : ∀ p : ℕ, p.Prime → ∀ a b : ℕ, 2 ^ p - 1 = a * b ^ 2 → Squarefree a →
    (Real.pi * p / Real.log p) ^ 2 < (a : ℝ) := by
  sorry

end OMA.S_mo_203502

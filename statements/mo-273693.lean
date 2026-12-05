import Mathlib

/-!
# irreducibility of a scheme; a 'continuous' property or a 'limit' property?

Source: https://mathoverflow.net/questions/273693
Credit: @Aryan-Poonacha

(1) Under the above assumptions, is there a sufficiently large integer $N>0$ such that the image of the ideal, $\bar{I} \subset (\widehat{A}/(t^N))[y_1, \cdots, y_n]$ defines an irreducible scheme?
The displayed closed subset is the underlying space of the scheme defined modulo t^N: its primes contain both I and t^N. Questions (2) and (3), about truncating generators, are omitted. The comments give a different counterexample to (1). The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_273693

theorem main : ∀ (k : Type) [Field k] [CharZero k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) (PowerSeries k))), I.IsPrime →
      ∃ N : ℕ, 0 < N ∧ IsIrreducible
        {p : PrimeSpectrum (MvPolynomial (Fin n) (PowerSeries k)) |
          I ≤ p.asIdeal ∧ (MvPolynomial.C (PowerSeries.X : PowerSeries k)) ^ N ∈ p.asIdeal} := by
  sorry

end OMA.S_mo_273693

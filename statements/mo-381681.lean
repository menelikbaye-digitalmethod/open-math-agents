import Mathlib

/-!
# Divergence of the series of prime reciprocals

The question asks whether Euler's theorem that `∑_p p^(-s)` tends to infinity as `s → 1⁺`, which
reproves that there are infinitely many primes, is the first result of analytic number theory.
Formalized here: Euler's result at `s = 1`: the series of the reciprocals of the primes is not
summable.

Source: https://mathoverflow.net/questions/381681
-/

namespace OMA.S_mo_381681

theorem main : ¬ Summable (fun p : Nat.Primes => (1 / p : ℝ)) := by
  sorry

end OMA.S_mo_381681

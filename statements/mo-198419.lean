import Mathlib

/-!
# Divergence of the harmonic series

The question discusses Euler's theorem that the sum of the reciprocals of the primes diverges, but
infinitely more slowly than the harmonic series. Formalized here: the divergence of the harmonic
series it is compared with: `∑ 1/n` is not summable.

Source: https://mathoverflow.net/questions/198419
-/

namespace OMA.S_mo_198419

theorem main : ¬ Summable (fun n : ℕ => (n : ℝ)⁻¹) := by
  sorry

end OMA.S_mo_198419

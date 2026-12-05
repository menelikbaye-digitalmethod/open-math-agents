import Mathlib

/-!
# Reciprocals of primes followed by a short gap

Source: https://mathoverflow.net/questions/184918
Credit: @MBMMurad

The original question asks for the least even k such that ∑ 1/p diverges over primes p having
another prime within distance k (Brun: the twin-prime sum converges; comments give heuristics that
the sum converges for every fixed k). An edit (by S.K.) turns it into the on-topic question: "does
the series still converge if we take the sum over all reciprocals of primes p whose distance to the
next prime is less than log p / log log p?" We state this convergence.

Conventions: primes are enumerated as `Nat.nth Nat.Prime n` (so p₀ = 2); the next prime after pₙ is
pₙ₊₁ and the distance is pₙ₊₁ - pₙ. The series is ∑ₙ 1/pₙ over those n with pₙ₊₁ - pₙ < log pₙ /
log log pₙ (for p = 2 the right side is negative, so that term is absent).
-/

namespace OMA.S_mo_184918

/-- The gap `pₙ₊₁ - pₙ` after the `n`-th prime (zero-based). -/
noncomputable def gap (n : ℕ) : ℕ := Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n

/-- The sum of `1/p` over primes `p` whose next prime is closer than `log p / log log p`
converges. -/
theorem main : Summable (fun n : ℕ =>
    if (gap n : ℝ) < Real.log (Nat.nth Nat.Prime n) / Real.log (Real.log (Nat.nth Nat.Prime n))
    then (1 : ℝ) / (Nat.nth Nat.Prime n : ℝ) else 0) := by
  sorry

end OMA.S_mo_184918

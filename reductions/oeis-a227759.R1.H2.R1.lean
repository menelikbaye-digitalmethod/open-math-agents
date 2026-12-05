import OMAReductions.R_oeis_a227759_R1

-- Reduction oeis-a227759.R1.H2.R1 of step oeis-a227759.R1.H2
-- Credit: @PetrouilFan

/-!
# Integer-form reduction of the composite non-cancellation step

The step asks that no positive composite `n` satisfies
`σ(σ(n)) = σ(n) + n`.  The parent reduction already proves the bridge
`f_eq_zero`: `f n = 0 ↔ σ(σ(n)) = σ(n) + n`, where `f` is the integer
A227758 value `σ(σ(n)) - σ(n) - n`.

`H1` is the separable open core in integer form: every positive composite
`n` has `f n ≠ 0` (the original OEIS formulation of the conjecture).
`H2` is the upstream-proved bridge `f_eq_zero`, whose right-hand side is the
verbatim equality negated in the step.  The glue takes the contrapositive of
that equivalence, so `H1` transfers directly to the step.  Neither hypothesis
mentions the target, `main`, or the other hypothesis.
-/

namespace OMA.R_oeis_a227759_R1_H2_R1

open OMA.S_oeis_a227759

/-- Open core: the integer A227758 value never vanishes at a positive composite. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ n.Prime → OMA.S_oeis_a227759.f n ≠ 0

/-- Upstream-proved bridge: `f_eq_zero` from the parent reduction R1.lean. -/
def H2 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a227759.f n = 0 ↔
    ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 n) =
      ArithmeticFunction.sigma 1 n + n

theorem main : H1 → H2 → OMA.R_oeis_a227759_R1.H2 := by
  intro hOpen hBridge
  intro n hn hnp
  exact (not_congr (hBridge n)).mp (hOpen n hn hnp)

end OMA.R_oeis_a227759_R1_H2_R1

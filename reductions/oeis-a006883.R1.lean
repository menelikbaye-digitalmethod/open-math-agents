import OMAStatements.S_oeis_a006883

-- Reduction oeis-a006883.R1 of A006883: Long period primes: the decimal expansion of 1/p has period p-1.
-- Credit: @hafidh561
-- The OEIS claim is Artin's conjecture for a = 10: the proportion of primes p with
-- orderOf (10 : ZMod p) = p - 1 is conjectured to be Artin's constant
-- prod_q (1 - 1/(q(q-1))). The reduction splits it along the standard division of
-- Artin's conjecture into the existence half (formal-conjectures
-- artin_primitive_roots.parts.i) and the value half (parts.ii), instantiated at a = 10.

namespace OMA.R_oeis_a006883_R1

open Filter
open scoped Topology BigOperators

/-- Artin's conjecture for a = 10, existence half: the relative density of the
long-period primes among the primes exists and is positive. -/
def H1 : Prop :=
  ∃ x : ℝ, 0 < x ∧ Tendsto OMA.S_oeis_a006883.primeProportion atTop (𝓝 x)

/-- Artin's conjecture for a = 10, value half: every limiting density of the
long-period primes among the primes equals Artin's constant. -/
def H2 : Prop :=
  ∀ x : ℝ, Tendsto OMA.S_oeis_a006883.primeProportion atTop (𝓝 x) →
    x = ∏' q : Nat.Primes, (1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006883.main := by
  rintro ⟨x, -, hx⟩ hval
  rw [hval x hx] at hx
  exact hx

end OMA.R_oeis_a006883_R1

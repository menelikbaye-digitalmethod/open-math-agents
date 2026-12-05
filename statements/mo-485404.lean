import Mathlib

/-!
# A global bound for positive derivatives of integer-order Bessel functions

Source: https://mathoverflow.net/questions/485404
Credit: @matteson

This is Conjecture 1 of the full source: for every integer n and derivative
order d≥1, the smallest allowed constant C≥1 in the displayed envelope is 1,
except for (n,d)=(0,1). The latter exception is expressed as failure of the
constant-1 bound at some argument. The source gives only a numerical
approximation to the exceptional best constant, with no exact tolerance, so no
rounded decimal is asserted as an equality or as an invented rigorous bound.
The separate logarithmic-growth Conjecture 2 for d=0 is not part of this target.

The pinned Mathlib has no ordinary Bessel J definition. For nonnegative integer
order we use its standard entire factorial series (NIST DLMF 10.2.2), and for
negative integer order the identity J_{-m}=(-1)^m J_m (DLMF 10.4.1):
https://dlmf.nist.gov/10.2.E2 and https://dlmf.nist.gov/10.4.E1.
All derivatives are complex argument derivatives, using `iteratedDeriv`.

The source's envelope sqrt(2/(π|z|)) cosh(Im z) is infinite at z=0 in the usual
extended-value reading. The bound is therefore imposed at every nonzero complex
argument. It would be incorrect to impose Lean's totalized reciprocal at zero,
where it gives 0 instead of that limiting infinite envelope. No restriction to
real arguments, sectors, large arguments, or finitely many orders is imposed.
Since the source restricts candidate constants to C≥1, the constant-1 inequality
is exactly its claim that the smallest admissible C is 1.
-/

namespace OMA.S_mo_485404

/-- Standard entire Bessel series for a nonnegative integer order. -/
noncomputable def besselJNat (m : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * (z / 2) ^ (2 * k + m) /
    ((Nat.factorial k : ℂ) * (Nat.factorial (k + m) : ℂ))

/-- Integer-order Bessel J, including the negative-order parity identity. -/
noncomputable def besselJ (n : ℤ) (z : ℂ) : ℂ :=
  (if n < 0 then (-1 : ℂ) ^ n.natAbs else 1) * besselJNat n.natAbs z

noncomputable def envelope (z : ℂ) : ℝ :=
  Real.sqrt (2 / (Real.pi * ‖z‖)) * Real.cosh z.im

theorem main :
    (∀ n : ℤ, ∀ d : ℕ, 1 ≤ d → (n ≠ 0 ∨ d ≠ 1) →
      ∀ z : ℂ, z ≠ 0 → ‖iteratedDeriv d (besselJ n) z‖ ≤ envelope z) ∧
    (∃ z : ℂ, z ≠ 0 ∧ envelope z < ‖iteratedDeriv 1 (besselJ 0) z‖) := by
  sorry

end OMA.S_mo_485404

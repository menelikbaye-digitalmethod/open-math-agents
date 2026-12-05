import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# OEIS A400473: qualifying divisors of primorials

Source: https://oeis.org/A400473
Conjectures: Alain Rocchelli.

The prime index is one-based. For the n-th primorial P, a(n) is the
least positive divisor d for which either P/d+d or P/d-d is prime.
Natural subtraction preserves this test because a nonpositive difference
cannot be prime. The bound below the n-th prime is expressed by the
existence of a qualifying divisor below that prime. This avoids treating
the default infimum of an empty set as a genuine sequence value.
-/

namespace OMA.S_oeis_a400473

noncomputable def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

noncomputable def primorial (n : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 n, primeAt i

def Qualifies (P d : ℕ) : Prop :=
  0 < d ∧ d ∣ P ∧ ((P / d + d).Prime ∨ (P / d - d).Prime)

noncomputable def a (n : ℕ) : ℕ := sInf {d : ℕ | Qualifies (primorial n) d}

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, Qualifies (primorial n) d ∧ d < primeAt n) ∧
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) /
        (∑ n ∈ Finset.Icc 1 N, (primeAt n : ℝ))) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a400473

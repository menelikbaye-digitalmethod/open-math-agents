import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# A series over strong primes

Formalization of the convergence question for the infinite series in part B of
https://mathoverflow.net/questions/337808, posed by MathOverflow user142929.
The strong primes are those in https://oeis.org/A051634.
-/

namespace OMA.S_mo_337808

/-- The middle prime of three consecutive primes is strong if it exceeds
the arithmetic mean of its neighbors. Indexing by the preceding prime
excludes the first prime, which has no predecessor. -/
def StrongPrimeIndex (n : ℕ) : Prop :=
  Nat.nth Nat.Prime n + Nat.nth Nat.Prime (n + 2) <
    2 * Nat.nth Nat.Prime (n + 1)

/-- Does the series of `1/p + 1/(p+2)` over the strong primes converge? -/
theorem main : Summable (fun n : {n : ℕ // StrongPrimeIndex n} =>
    let p : ℝ := Nat.nth Nat.Prime (n.val + 1)
    1 / p + 1 / (p + 2)) := by
  sorry

end OMA.S_mo_337808

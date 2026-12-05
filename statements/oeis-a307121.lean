import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A307121: Relative density of Lucasian primes among Sophie Germain primes

Source: https://oeis.org/A307121 (Rodolfo Ruiz-Huidobro)
Credit: @Alienchisel

A Sophie Germain prime p is prime with 2*p+1 also prime. The Lucasian
primes are those Sophie Germain primes congruent to 3 modulo 4. The
conjectured fraction of one half is expressed as the limit of the ratio
of the two counting functions with a common cutoff.
-/

namespace OMA.S_oeis_a307121

def sophieGermainPrimesBelow (x : ℕ) : Finset ℕ :=
  (Finset.range x).filter (fun p => p.Prime ∧ (2 * p + 1).Prime)

def lucasianPrimesBelow (x : ℕ) : Finset ℕ :=
  (sophieGermainPrimesBelow x).filter (fun p => p % 4 = 3)

theorem main :
    Filter.Tendsto
      (fun x : ℕ => ((lucasianPrimesBelow x).card : ℝ) /
        ((sophieGermainPrimesBelow x).card : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) ∧
    (∀ p : ℕ, p.Prime → (2 * p + 1).Prime → p % 4 ≠ 3 → p = 2 ∨ p % 4 = 1) := by
  sorry

end OMA.S_oeis_a307121

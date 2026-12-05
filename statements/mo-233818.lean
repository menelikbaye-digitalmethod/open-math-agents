import Mathlib
/-! # Can primes be (almost) random sequence in von Mises sense?
https://mathoverflow.net/questions/233818

Counterexample to Conjecture 2 as printed: use the machine that immediately accepts,
with no oracle queries. Its accepted set is all positive integers.
-/
namespace OMA.S_mo_233818
open Filter Finset
open scoped Topology BigOperators
noncomputable def sieveFreq (s : Finset ℕ) (n : ℕ) : ℝ :=
  (((Icc 1 n).filter fun m => ∀ p ∈ s, ¬ p ∣ m).card : ℝ) / n
noncomputable def ratio (n : ℕ) : ℝ :=
  (((range n).filter Nat.Prime).card : ℝ) / ∑ m ∈ Icc 1 n, Real.log m
theorem main :
    (∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → Tendsto (sieveFreq s) atTop
      (𝓝 (∏ p ∈ s, (1 - 1 / (p : ℝ))))) ∧ ¬ Tendsto ratio atTop (𝓝 1) := by sorry
end OMA.S_mo_233818

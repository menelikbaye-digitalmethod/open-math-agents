import Mathlib

/-!
# Burgess with an integer variable whose prime divisors are restricted?

Source: https://mathoverflow.net/questions/504128
Credit: @fengerzh

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_504128

open scoped BigOperators Topology
open Filter

/-- The positive integers up to the written cutoff whose prime divisors have
residues in the allowed set. The integer 1 is included. -/
def greenIntegers (m : ℕ) (residues : Finset ℕ) (cutoff : ℕ) : Finset ℕ :=
  (Finset.Icc 1 cutoff).filter fun n =>
    ∀ p ∈ n.primeFactors, p % m ∈ residues

noncomputable def meanJacobi (m : ℕ) (residues : Finset ℕ) (q : ℕ) : ℝ :=
  let green := greenIntegers m residues q
  (∑ n ∈ green, (jacobiSym (n : ℤ) q : ℝ)) / (green.card : ℝ)

/-- The limit question for the source’s example (residues 1 and 5 modulo 7),
with the explicit cutoff n ≤ q.
The preceding auxiliary parameter N does not occur in this written cutoff.
We use positive odd square-free denominators for the classical Jacobi symbol. -/
theorem main :
    Tendsto (meanJacobi 7 {1, 5})
      (atTop ⊓ principal {q : ℕ | Odd q ∧ Squarefree q}) (𝓝 0) := by
  sorry

end OMA.S_mo_504128

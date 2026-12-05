import Mathlib

/-!
# A sieve-type statement for residues in short initial intervals

Source: https://mathoverflow.net/questions/479382
Credit: Sudharsan Rajendiran

The asker proposes the following statement and asks whether it is true (and whether it follows
easily from known sieve methods): for every fixed `ε > 0` there is `0 < δ < ε` such that for all
sufficiently large `k` the following holds. Let `M` be the product of the primes `p` with
`√k < p < k`, and for each such `p` let `I_p = {1, 2, …, ⌈p^(1-δ)⌉}`. Then among every `M^ε`
consecutive integers there is an `x` with `x mod p ∈ I_p` for every prime `√k < p < k`.
We state this proposed statement.

Formalization conventions:
* `√k < p` is written as `k < p²` (equivalent for natural numbers).
* The residue `x mod p` is the least nonnegative residue `x % p` of the integer `x`.
* Among every `M^ε` consecutive integers is read as: every half-open real interval
  `[a, a + M^ε)` with integer left end point `a` contains such an integer `x`.
-/

namespace OMA.S_mo_479382

/-- The primes `p` with `√k < p < k`. -/
def bigPrimes (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun p => p.Prime ∧ k < p ^ 2)

/-- `M = ∏_{√k < p < k} p`. -/
def bigM (k : ℕ) : ℕ := ∏ p ∈ bigPrimes k, p

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∀ a : ℤ, ∃ x : ℤ, a ≤ x ∧ (x : ℝ) < (a : ℝ) + (bigM k : ℝ) ^ ε ∧
        ∀ p ∈ bigPrimes k, 1 ≤ x % (p : ℤ) ∧
          ((x % (p : ℤ) : ℤ) : ℝ) ≤ (⌈(p : ℝ) ^ (1 - δ)⌉ : ℝ) := by
  sorry

end OMA.S_mo_479382

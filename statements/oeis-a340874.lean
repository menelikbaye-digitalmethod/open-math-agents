import Mathlib

/-!
# A340874: Square roots of square determinants of matrices of nine consecutive primes
Source: https://oeis.org/A340874
The prime k-tuples conjecture implies that, for example, there are infinitely many k for which the matrix is of the form [x, x+4, x+10; x+22, x+24, x+30; x+34, x+36, x+42], in which case the determinant is 12^2.
No other ask is omitted. On 2026-11-29 UTC the entry gave no accepted proof.
The answer and proof here are my own.
Credit: @Aryan-Poonacha
Prime indices start at 1 and entries are filled row by row. The prime k-tuples
conjecture asserts arbitrarily large prime translates of every admissible finite set.
-/
namespace OMA.S_oeis_a340874

open Matrix

def primeTuples : Prop :=
  ∀ H : Finset ℕ,
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r) →
    ∀ B : ℕ, ∃ x : ℕ, B < x ∧ ∀ h ∈ H, (x + h).Prime

noncomputable def primeMatrix (k : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => (Nat.nth Nat.Prime (k - 1 + 3 * i.val + j.val) : ℤ)

def pattern (x : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  let z : ℤ := x
  !![z, z + 4, z + 10; z + 22, z + 24, z + 30; z + 34, z + 36, z + 42]

theorem main :
    (primeTuples →
      ({k : ℕ | 0 < k ∧ ∃ x : ℕ, primeMatrix k = pattern x} : Set ℕ).Infinite) ∧
      ∀ k x : ℕ, 0 < k → primeMatrix k = pattern x →
        (primeMatrix k).det = (12 : ℤ) ^ 2 := by
  sorry

end OMA.S_oeis_a340874

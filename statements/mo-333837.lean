import Mathlib

/-!
MathOverflow 333837. Invertible binary matrices with exactly k ones.
https://mathoverflow.net/questions/333837
Credit: @marcusbuffett

For a set S of nonzero binary vectors, form the weight enumerator of
the binary row vectors orthogonal to S. Raise it to the nth power and
use inclusion-exclusion on S. The coefficient of X^k counts exactly the
invertible n by n matrices with k ones.
-/
namespace OMA.S_mo_333837
open Matrix Polynomial
abbrev Row (n : ℕ) := Fin n → ZMod 2
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)

def weight {n} (r : Row n) := (Finset.univ.filter fun i ↦ r i ≠ 0).card

def ones {n} (A : Mat n) := ∑ i, weight (A i)

noncomputable def rowPoly {n} (S : Finset (Row n)) : Polynomial ℤ :=
  ∑ r : Row n, if ∀ v ∈ S, r ⬝ᵥ v = 0 then X^(weight r) else 0

theorem main : ∀ n k : ℕ,
    ((Finset.univ.filter fun A : Mat n ↦ A.det ≠ 0 ∧ ones A = k).card : ℤ) =
      (∑ S ∈ (Finset.univ.erase (0 : Row n)).powerset,
        (-1 : Polynomial ℤ)^S.card * (rowPoly S)^n).coeff k := by sorry
end OMA.S_mo_333837

import Mathlib

/-!
# Growth of the number of factorization lengths of repeated sumsets

Source: https://mathoverflow.net/questions/269229

For every finite subset X of the natural numbers containing zero and different
from the singleton zero, does the number of factorization lengths of nX tend
to infinity as n tends to infinity?

Formalization notes:
* Pointwise addition of finite sets is the sumset operation, with singleton zero
  as the identity. Natural scalar multiplication is repeated sumset addition.
* An atom is a nonidentity finite set containing zero that cannot be written
  as the sum of two nonidentity sets containing zero.
* A list of atoms whose sum is X represents a factorization of X. Its length
  counts the factors, including repeats. The empty list has sum singleton zero.
* Set.ncard counts the distinct lengths. The statement gives the eventual
  lower bound for every natural number, which is the stated divergence.
-/

open scoped Pointwise

namespace OMA.S_mo_269229

def IsAtom (A : Finset ℕ) : Prop :=
  0 ∈ A ∧ A ≠ 0 ∧
    ∀ B C : Finset ℕ, 0 ∈ B → 0 ∈ C → B + C = A → B = 0 ∨ C = 0

def HasLength (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ L : List (Finset ℕ), L.length = k ∧ (∀ B ∈ L, IsAtom B) ∧ L.sum = A

theorem main : ∀ X : Finset ℕ, 0 ∈ X → X ≠ 0 →
    ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, K ≤ Set.ncard {k | HasLength (n • X) k} := by
  sorry

end OMA.S_mo_269229

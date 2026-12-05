import Mathlib

/-!
# A366032: Replacing the last prime in a Gilbreath triangle

Source: https://oeis.org/A366032
Credit: @harryxo

The sequence starts at index 3. At index n the last entry of the first n
primes is replaced by the least odd integer above the preceding prime for
which the bottom entry of the absolute-difference triangle differs from 1.
The sequence term is that integer minus the n-th prime. The entry observes
that a zero term would refute Gilbreath's conjecture and computes a(3) = 2,
with 7 as the least replacement.

Formalization notes

* `primeAt` uses one-based prime indices. `primePrefix m` contains the first
  m primes in order.
* `replacementBottom n k` consists of n - 1 rounds of taking absolute
  differences of adjacent entries of the first n - 1 primes followed by k.
  At the indices in the statement the last row has exactly one entry.
* `IsTerm n d` uses the least eligible replacement and a signed difference
  d, so that a negative term is meaningful.
* `GilbreathConjecture` uses the unmodified prime list at each index n ≥ 2.
  The first conjunct of main is the source's zero-term implication. The
  second and third give the least replacement and sequence term at index 3.

A disproof would refute the implication or the worked example.
-/

namespace OMA.S_oeis_a366032

noncomputable def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

noncomputable def primePrefix : ℕ → List ℕ
  | 0 => []
  | n + 1 => primePrefix n ++ [Nat.nth Nat.Prime n]

def bottom : ℕ → List ℕ → ℕ
  | 0, row => row.headD 0
  | n + 1, row => bottom n (row.zipWith Nat.dist row.tail)

noncomputable def replacementBottom (n k : ℕ) : ℕ :=
  bottom (n - 1) (primePrefix (n - 1) ++ [k])

def replacements (n : ℕ) : Set ℕ :=
  {k | primeAt (n - 1) < k ∧ Odd k ∧ replacementBottom n k ≠ 1}

def IsTerm (n : ℕ) (d : ℤ) : Prop :=
  ∃ k : ℕ, IsLeast (replacements n) k ∧ d = (k : ℤ) - (primeAt n : ℤ)

def GilbreathConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → replacementBottom n (primeAt n) = 1

theorem main :
    (∀ n : ℕ, 3 ≤ n → IsTerm n 0 → ¬ GilbreathConjecture) ∧
      IsLeast (replacements 3) 7 ∧ IsTerm 3 2 := by
  sorry

end OMA.S_oeis_a366032

import Mathlib

/-!
# A379402: Type 2 runlength index array of A039701 (primes mod 3)

Source: https://oeis.org/A379402
Credit: @max-otc

Claim: every column of the array is eventually increasing.
Conventions: indices are 1-based positions in the primes. Row 0 is all positions. Row n (n ≥ 1) is the set of
positions that end a run (of equal residues mod 3) in the remaining positions R (n-1), and R n = R (n-1) minus row n.
A n k is the k-th smallest element of row n (n, k ≥ 1). Column k is the sequence n ↦ A n k.
'Eventually increasing' means: there is N such that A n k < A (n+1) k for all n ≥ N.
-/

namespace OMA.S_oeis_a379402

/-- Residue mod 3 of the i-th prime (1-based), as in A039701. -/
noncomputable def val (i : ℕ) : ℕ := (Nat.nth Nat.Prime (i - 1)) % 3

/-- The next element of the set R strictly after i (sInf; 0 if none). -/
noncomputable def nextIn (R : Set ℕ) (i : ℕ) : ℕ := sInf {j | i < j ∧ j ∈ R}

/-- Positions in R that are the last term of a run of equal residues, among the elements of R in order. -/
def ends (R : Set ℕ) : Set ℕ := {i | i ∈ R ∧ val i ≠ val (nextIn R i)}

/-- Remaining positions after removing rows 1..n. -/
noncomputable def R : ℕ → Set ℕ
  | 0 => {i | 1 ≤ i}
  | n + 1 => R n \ ends (R n)

/-- Entry in row n, column k (n, k ≥ 1): the k-th smallest element of row n. -/
noncomputable def A (n k : ℕ) : ℕ := Nat.nth (ends (R (n - 1))) (k - 1)

theorem main : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → A n k < A (n + 1) k := by
  sorry

end OMA.S_oeis_a379402

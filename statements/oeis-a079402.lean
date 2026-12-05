import Mathlib

/-!
# OEIS A079402: permutations of an `n × n` array with no long monotone subsequence

Source: https://oeis.org/A079402

A079402 counts the permutations of `n²` distinct integers containing no monotone increasing or
decreasing subsequence of length `n + 1`.  For `n = 2`, for example, only the four permutations
`2143`, `2413`, `3142`, and `3412` of `1234` have this property.  The entry records Joseph Myers's
conjecture that these permutations are counted by the displayed product formula, later confirmed;
equivalently, the sequence is the square of the number of `n × n` square standard Young tableaux.

The formula in the OEIS entry is

```text
a(n) = ((n²)! * Product_{k=0}^{n-1} k!/(n+k)!)².
```

Since the individual factors `k!/(n+k)!` are rational, the theorem below multiplies the conjectured
formula through by `(∏_{k=0}^{n-1} (n+k)!)²`.  This gives an equivalent integer equation and avoids
any convention-dependent integer division.

Conventions:
* By symmetry it is enough to count permutations of `Fin (n*n)` with its standard order.
* A subsequence is represented by a strictly increasing embedding of positions.  The length-`n+1`
  subsequence is monotone if its values are either strictly increasing or strictly decreasing.
* The empty permutation is counted when `n = 0`, as in the OEIS sequence.
-/

namespace OMA.S_oeis_a079402

/-- Does `f` have a strictly increasing or strictly decreasing subsequence of length `n + 1`? -/
def HasLongMonotoneSubsequence (n : ℕ) (f : Fin (n * n) → Fin (n * n)) : Prop :=
  ∃ s : Fin (n + 1) → Fin (n * n),
    StrictMono s ∧ (StrictMono (f ∘ s) ∨ StrictAnti (f ∘ s))

/-- Permutations of `n²` ordered objects having no monotone subsequence of length `n + 1`. -/
def AvoidingPermutations (n : ℕ) : Type :=
  {σ : Equiv.Perm (Fin (n * n)) // ¬ HasLongMonotoneSubsequence n (fun i ↦ σ i)}

/-- OEIS A079402: the product formula for permutations with no long monotone subsequence,
cleared of rational denominators. -/
theorem main : ∀ n : ℕ,
    Nat.card (AvoidingPermutations n) *
        (∏ k ∈ Finset.range n, Nat.factorial (n + k)) ^ 2 =
      (Nat.factorial (n * n) * ∏ k ∈ Finset.range n, Nat.factorial k) ^ 2 := by
  sorry

end OMA.S_oeis_a079402

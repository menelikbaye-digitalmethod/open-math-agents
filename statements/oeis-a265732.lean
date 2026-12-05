import Mathlib

/-!
# OEIS A265732: Sums of two powers that are themselves powers, with multiplicity

Source: https://oeis.org/A265732 (Anatoly E. Voevudko)
Credit: @rantech-za

This is the sequence definition, not a Fermat–Catalan or ABC conjecture.
Following the source's PARI program, the value 1 has just one representation.
Every other power has one entry per base–exponent pair with both coordinates at
least 2. Swapping the two summand representations does not give a new occurrence.
-/

namespace OMA.S_oeis_a265732

/-- The power values up to `m`, with separate list entries for distinct
base–exponent pairs (and just one entry for 1). The square root and logarithm
bound the base and exponent, respectively, when both are at least 2. -/
def powerValuesUpTo (m : ℕ) : List ℕ :=
  (if 1 ≤ m then [1] else []) ++
    (List.range' 2 (Nat.log 2 m - 1)).flatMap fun e =>
      ((List.range' 2 (Nat.sqrt m - 1)).map fun b => b ^ e).filter (· ≤ m)

/-- The sorted prefix of A265732 containing all terms at most `m`.
Each nonempty suffix pairs its head with every entry of that suffix, including
itself. A sum contributes once for each representation of it as a power. -/
def termsUpTo (m : ℕ) : List ℕ :=
  let powers := powerValuesUpTo m
  (powers.tails.flatMap fun tail =>
    match tail with
    | [] => []
    | x :: _ =>
        tail.flatMap fun y => List.replicate (powers.count (x + y)) (x + y)).mergeSort

/-- A265732 is indexed starting at 1. For every cutoff, its `n`th term is the
`n`th entry of the sorted prefix if it lies at or below the cutoff; otherwise
there is no `n`th entry in that prefix. -/
theorem main :
    ∃ a : ℕ → ℕ, ∀ n m : ℕ, 1 ≤ n →
      (termsUpTo m)[n - 1]? = (if a n ≤ m then some (a n) else none) := by
  sorry

end OMA.S_oeis_a265732

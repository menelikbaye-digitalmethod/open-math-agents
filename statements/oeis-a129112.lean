import Mathlib

/-!
# OEIS A129112: the constant formed by concatenating the semiprimes

Source: https://oeis.org/A129112
-- Credit: @max-otc

A129112 is the decimal expansion of the constant obtained by concatenating the semiprimes
4, 6, 9, 10, 14, 15, 21, 22, 25, 26, ... (offset 1, so the constant is 4.69101415212225...).
The source conjectures that this constant is a normal number in base 10.

Conventions: a semiprime is a natural number with exactly two prime factors, counted with
multiplicity. `digit i` is the `i`-th decimal digit of the constant (0-indexed, starting with
the leading 4). It is read from the concatenation, in increasing order, of the decimal
expansions (most significant digit first) of the semiprimes up to `2 ^ (i + 2)`. By Bertrand's
postulate there are at least `i + 1` semiprimes in that range, so position `i` exists and the
default value of `getD` is never used.

Normality in base 10 means that for every `k`, every block of `k` decimal digits occurs in the
digit sequence (overlapping occurrences counted) with asymptotic frequency `1 / 10 ^ k`.
Moving the decimal point does not affect this property.

The source's further questions about the continued fraction of the constant are not precise
claims and are not formalized.
-/

namespace OMA.S_oeis_a129112

/-- `n` is a semiprime: it has exactly two prime factors, counted with multiplicity. -/
def IsSemiprime (n : ℕ) : Prop := n.primeFactorsList.length = 2

instance : DecidablePred IsSemiprime := fun n =>
  inferInstanceAs (Decidable (n.primeFactorsList.length = 2))

/-- The `i`-th decimal digit (0-indexed) of the concatenation of the semiprimes. -/
def digit (i : ℕ) : ℕ :=
  (((List.range (2 ^ (i + 2) + 1)).filter (fun n => decide (IsSemiprime n))).flatMap
    (fun s => (Nat.digits 10 s).reverse)).getD i 0

/-- The number of starting positions `i < N` at which the block `w` of length `k`
occurs in the digit sequence. -/
def blockCount (k : ℕ) (w : Fin k → Fin 10) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun i => ∀ j : Fin k, digit (i + j.val) = (w j).val)).card

/-- The concatenated semiprimes constant is normal in base 10. -/
theorem main : ∀ (k : ℕ) (w : Fin k → Fin 10),
    Filter.Tendsto (fun N : ℕ => (blockCount k w N : ℝ) / (N : ℝ)) Filter.atTop
      (nhds (1 / (10 : ℝ) ^ k)) := by
  sorry

end OMA.S_oeis_a129112

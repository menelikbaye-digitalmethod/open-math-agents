import Mathlib

/-!
# A166407: a(n) = floor(3*(A166406(n)/A005408(n))).

Source: https://oeis.org/A166407
Credit: @xor2k

Antti Karttunen (Oct 21 2009), in the comment section of A166407:
  Conjecture: the quotient A166406(i)/A005408(i) has denominator 3 when i is one of the terms of
  A166101, and it is integral in other cases. If true, then floor in the formula is unnecessary.

Conventions:
* All sequences are defined by their own entries, with their own offsets (0 for A166100, A166405,
  A166406, A166407, A005408; A166101 is a list of integers, stated as a membership predicate).
  J(i, k) is the Jacobi symbol, Mathlib's `jacobiSym`.
  - A005408(n) = 2*n + 1.
  - A166100(n): sum of those positive i <= 2n+1 for which J(i, 2n+1) = +1.
  - A166405(n): sum of those positive i <= 2n+1 for which J(i, 2n+1) = -1.
  - A166406(n) = A166405(n) - A166100(n), an integer.
  - A166101: integers k such that A166100(k)/A005408(k) is not an integer, i.e. the k >= 0 such
    that 2*k + 1 does not divide A166100(k) (the sequences have offset 0, so k ranges over the
    natural numbers).
  - A166407(n) = floor(3*(A166406(n)/A005408(n))), the floor of a rational number.
* The quotient A166406(i)/A005408(i) is taken in ℚ; its denominator is `Rat.den` (the denominator
  in lowest terms, positive). `integral` is read as: the denominator is 1.
* The whole comment is stated, for every i >= 0, as a conjunction of three claims: the denominator
  is 3 if i is a term of A166101; it is 1 otherwise; and the floor in the formula of A166407 is
  unnecessary, i.e. 3*(A166406(i)/A005408(i)) is itself an integer, equal to A166407(i). The third
  claim is a consequence of the first two (the entry says: if true, then ...); it is included so
  that the comment is stated completely.

Numerical check: a Python copy of the definitions (own Jacobi symbol) gives
  A166100: 1, 1, 5, 7, 27, 22, 39, 15, 68, 76, 63, 92, 250, 117, 203, 186, 165, 175, 333, 156, ...
  A166406: -1, 1, 0, 7, -27, 11, 0, 30, 0, 19, 0, 69, -250, 9, 0, 93, 0, 70, 0, 156, ...
  A166407: -3, 1, 0, 3, -9, 3, 0, 6, 0, 3, 0, 9, -30, 1, 0, 9, 0, 6, 0, 12, ...
  A166101: 1, 13, 37, 121, 181, 337, 433, 793, 937, 1093, 1261, 1633, 2521, ...
compared with DATA: identical for all terms of the entries for A166100 (51 terms), A166405
(52 terms), A166406 (67 terms) and A166407 (88 terms). For A166101 the complete list of members
below 5000 is identical to the first 18 terms of DATA, and each of the 39 terms of DATA (up to
29821) was checked to be a member. The three claims were checked for all i < 3000.
-/

namespace OMA.S_oeis_a166407

/-- OEIS A166100(`n`): sum of positive integers `1 ≤ i ≤ 2*n + 1` with Jacobi symbol `J(i, 2*n + 1) = 1`. -/
def a166100 (n : ℕ) : ℕ :=
  ∑ i ∈ (Finset.Icc 1 (2 * n + 1)).filter (fun (i : ℕ) => jacobiSym (i : ℤ) (2 * n + 1) = 1), i

/-- OEIS A166405(`n`): sum of positive integers `1 ≤ i ≤ 2*n + 1` with Jacobi symbol `J(i, 2*n + 1) = -1`. -/
def a166405 (n : ℕ) : ℕ :=
  ∑ i ∈ (Finset.Icc 1 (2 * n + 1)).filter (fun (i : ℕ) => jacobiSym (i : ℤ) (2 * n + 1) = -1), i

/-- OEIS A166406(`n`) = A166405(`n`) - A166100(`n`). -/
def a166406 (n : ℕ) : ℤ := (a166405 n : ℤ) - (a166100 n : ℤ)

/-- OEIS A166101 membership: integers `k` such that `A166100(k) / A005408(k)` is not an integer. -/
def IsA166101 (k : ℕ) : Prop := ¬ (2 * k + 1) ∣ a166100 k

/-- OEIS A166407(`n`) = floor(3 * (A166406(`n`) / A005408(`n`))). -/
def a166407 (n : ℕ) : ℤ := ⌊(3 : ℚ) * ((a166406 n : ℚ) / ((2 * n + 1 : ℕ) : ℚ))⌋

/-- Karttunen's conjecture: the quotient `A166406(i) / A005408(i)` has denominator 3 when `i` is a
term of A166101, it is integral otherwise, and the floor in the formula of A166407 is unnecessary. -/
theorem main : ∀ i : ℕ,
    (IsA166101 i → ((a166406 i : ℚ) / ((2 * i + 1 : ℕ) : ℚ)).den = 3) ∧
    (¬ IsA166101 i → ((a166406 i : ℚ) / ((2 * i + 1 : ℕ) : ℚ)).den = 1) ∧
    ((a166407 i : ℚ) = 3 * ((a166406 i : ℚ) / ((2 * i + 1 : ℕ) : ℚ))) := by
  sorry

end OMA.S_oeis_a166407

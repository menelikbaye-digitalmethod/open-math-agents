import Mathlib

/-!
# A073133: Table by antidiagonals of T(n,k) = n*T(n,k-1) + T(n,k-2) starting with T(n,1) = 1.

Source: https://oeis.org/A073133
Credit: @kristianstoyl

The conjecture stated here, from the COMMENTS section of the entry (Gary W. Adamson, 2013). The
comment first extends the array above the Fibonacci row by successive INVERTi transforms,

  ...
  1, -2, 5, -12, 29, -70, ...
  1, -1, 2, -3, 5, -8, ...
  1, 0, 1, 0, 1, 0, ...
  1, 1, 2, 3, 5, 8, ...
  1, 2, 5, 12, 29, 70, ...
  ...

and continues:

  This results in an infinite array in which sequences above the (1, 0, 1, 0, ...) are
  reflections of the sequences below, except for the alternate signs. Any sequence in the
  (+ sign) row starting (1, n, ...) is the (2*n-th) INVERT transform of the same sequence but
  with alternate signs. Example: (1, 2, 5, 12, ...) is the (2*2) = fourth INVERT transform of
  (1, -2, 5, -12, ...) by inspection. Conjecture: This "reflection" principle will result from
  taking successive INVERT transforms of any aerated sequence starting 1, ... and with positive
  signs. Likewise, the rows above the aerated sequence are successive INVERTi transforms of the
  aerated sequence.

Reading choices.
* An aerated sequence starting 1 and with positive signs is a sequence a(0), a(1), a(2), ... with
  a(0) = 1, a(2k+1) = 0 and a(2k) > 0 for all k (zeros interleaved, as (1, 0, 1, 0, ...)). The
  terms are taken in ℚ, which includes all integer sequences.
* INVERT and INVERTi are the transforms used in the comment, acting on the sequence written from
  index 0 (so that (1, 0, 1, 0, ...) goes to (1, 1, 2, 3, 5, ...)). With the standard definition
  (1 + Sum_{n>=1} b_n x^n = 1/(1 - Sum_{n>=1} a_n x^n) for INVERT, and
  1 - Sum_{n>=1} b_n x^n = 1/(1 + Sum_{n>=1} a_n x^n) for INVERTi) this is, for the ordinary
  generating functions A(x) = Sum_{k>=0} a(k) x^k and B(x) of the transformed sequence,
  B = A/(1 - x*A) for INVERT and B = A/(1 + x*A) for INVERTi. They are defined on formal power
  series over ℚ (`PowerSeries`, the inverse exists because the constant coefficient is 1).
* Row n below the aerated sequence is INVERT^n of it, row n above is INVERTi^n of it. The
  reflection principle is stated as both sentences that describe it in the comment: for every
  n >= 0, (i) the n-th row above is the n-th row below with alternate signs, i.e. its k-th term
  (k >= 0) is (-1)^k times the k-th term of the n-th row below, and (ii) the n-th row below is the
  (2n)-th INVERT transform of the n-th row above.
* The hypotheses a(0) = 1 and a(2k) > 0 are kept because the conjecture states them ("starting
  1, ... and with positive signs"); the identities only depend on a(2k+1) = 0.

Checks (Python, exact rationals, the transforms computed by the recurrences
b(n) = a(n) +- Sum_{k<n} a(k)*b(n-1-k) equivalent to B = A/(1 -+ x*A)): INVERT^n of
(1, 0, 1, 0, ...) is row n of A073133 for n = 1..13 (14 terms each; rows 1, 1, 2, 3, 5, 8, ...;
1, 2, 5, 12, 29, 70, ...; 1, 3, 10, 33, 109, 360, ...), the table T(n,k) = n*T(n,k-1) + T(n,k-2)
read by antidiagonals reproduces all 66 DATA terms, and INVERTi and INVERTi^2 of (1, 0, 1, 0, ...)
give 1, -1, 2, -3, 5, -8 and 1, -2, 5, -12, 29, -70 as displayed in the comment.
-/

namespace OMA.S_oeis_a073133

open PowerSeries

/-- The INVERT transform on ordinary generating functions: `B(x) = A(x) / (1 - x*A(x))`. -/
noncomputable def invert (A : ℚ⟦X⟧) : ℚ⟦X⟧ := A * (1 - X * A)⁻¹

/-- The INVERTi (inverse INVERT) transform: `B(x) = A(x) / (1 + x*A(x))`. -/
noncomputable def inverti (A : ℚ⟦X⟧) : ℚ⟦X⟧ := A * (1 + X * A)⁻¹

/-- Adamson's reflection principle for the INVERT / INVERTi iterates of an aerated sequence. -/
theorem main : ∀ a : ℕ → ℚ, a 0 = 1 → (∀ k : ℕ, a (2 * k + 1) = 0) → (∀ k : ℕ, 0 < a (2 * k)) →
    ∀ n : ℕ,
      (∀ k : ℕ, coeff k (inverti^[n] (mk a)) = (-1) ^ k * coeff k (invert^[n] (mk a))) ∧
      invert^[2 * n] (inverti^[n] (mk a)) = invert^[n] (mk a) := by
  sorry

end OMA.S_oeis_a073133

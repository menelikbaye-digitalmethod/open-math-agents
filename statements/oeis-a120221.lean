import Mathlib

/-!
# A120221: Continued fraction expansion of one minus the Minkowski-Bower constant.

Source: https://oeis.org/A120221
Credit: @jagraj28

The source (comment of A120221, Eric W. Weisstein, Oct 08 2026): It is conjectured that
Minkowski's question mark function has exactly five fixed points on [0,1], or four modulo 1;
see Gayfulin and Shulga, Conjecture 1.

Formalization choices.
1. Minkowski's question mark function is given by its standard continued fraction formula
   (as in Gayfulin and Shulga): for x = [a_0; a_1, a_2, ...],
   ?(x) = a_0 + 2 * Sum_{k >= 1} (-1)^(k+1) * 2^(-(a_1 + ... + a_k)),
   the sum being finite when the expansion of x terminates (x rational).
2. The continued fraction of a real x is Mathlib's GenContFract.of x: its head is floor x = a_0
   and its k-th partial denominator (0-based, so k = 0 gives a_1) is cfDigit x k, which is none
   once the expansion has terminated. Terms after termination contribute 0 to the sum.
   For a rational x with two expansions both give the same value, so the choice made by
   GenContFract.of is harmless.
3. Exactly five fixed points on [0,1] is read as: the set of x in the closed interval [0,1]
   with ?(x) = x has cardinality 5 (Set.ncard, which also forces the set to be finite, since
   ncard of an infinite set is 0). The clause or four modulo 1 says the same thing, since the
   fixed points 0 and 1 are identified modulo 1, and is not stated separately.
-/

namespace OMA.S_oeis_a120221

/-- The partial denominator `a_(k+1)` of the regular continued fraction of `x` (Mathlib's
`GenContFract.of x`), or `none` if the expansion has terminated before it. -/
noncomputable def cfDigit (x : ℝ) (k : ℕ) : Option ℝ :=
  (GenContFract.of x).partDens.get? k

/-- Minkowski's question mark function:
`?(x) = a_0 + 2 * Sum_{k >= 1} (-1)^(k+1) * 2^(-(a_1 + ... + a_k))` for `x = [a_0; a_1, ...]`,
written with the index shifted by one (`k = 0` is the term with `a_1`). -/
noncomputable def minkowskiQ (x : ℝ) : ℝ :=
  ⌊x⌋ + 2 * ∑' k : ℕ,
    match cfDigit x k with
    | none => 0
    | some _ => (-1) ^ k * (2 : ℝ) ^ (-(∑ i ∈ Finset.range (k + 1), (cfDigit x i).getD 0))

/-- Conjecture 1 of Gayfulin and Shulga, as quoted in A120221 (Eric W. Weisstein,
Oct 08 2026): Minkowski's question mark function has exactly five fixed points on `[0,1]`. -/
theorem main : {x : ℝ | x ∈ Set.Icc 0 1 ∧ minkowskiQ x = x}.ncard = 5 := by
  sorry

end OMA.S_oeis_a120221

import Mathlib

/-!
# A276862: First differences of the Beatty sequence A003151 for 1 + sqrt(2).

Source: https://oeis.org/A276862
Credit: @xor2k

Michel Dekking (Feb 18 2020), in the comments of A276862:
  Conjectures: Equals both A245219 and A097509.

Conventions:
* A276862 has offset 1: `a n = ⌊(n+1)(1+√2)⌋ - ⌊n(1+√2)⌋` for n ≥ 1 (name and formula of the entry).
* A097509 (offset 0, by its name): `A097509 n` is the number of k ≥ 0 with `⌊k √2⌋ - k = n`
  (this set is finite).
* A245219 (offset 0): the continued fraction expansion of the constant c, c = sup f(n,1),
  where f(1,x) = x + 1 and thereafter f(n,x) = x + 1 if n is in A001951 (the numbers ⌊k √2⌋,
  k ≥ 1), else 1/x. Review flag: read literally as one step applied to 1, the sup would be 2;
  the DATA (and the Mathematica program of the entry) come from the orbit reading used here:
  `orbit 0 = 1` and `orbit (n+1) = orbit n + 1` if n+1 is in A001951, else `1 / orbit n`;
  c is the supremum of all orbit values (the program takes the maximum of s(1), ..., s(3000)
  with s(n) = `orbit (n-1)`). The continued fraction expansion is given by the usual
  algorithm: `cfx 0 = c`, `cfx (n+1) = 1 / fract (cfx n)`, `A245219 n = ⌊cfx n⌋`.
* Offsets: A097509 and A245219 have offset 0 and an extra initial term 3; the claim is read
  as a(n) = A097509(n) and a(n) = A245219(n) for every n ≥ 1, i.e. the two sequences equal
  the present one after the initial term is dropped (as in the entry's Theorem comment by
  Bhargava, Kedlaya and Ng, which says the initial term is omitted).

Numerical check (Python copies of the definitions, exact integer and rational arithmetic):
A276862 gives 2, 3, 2, 3, 2, 2, 3, 2, 3, 2, 2, 3, 2, 3, 2, 3, 2, 2, 3, 2, ... and agrees with all
85 DATA terms; A097509 gives 3, 2, 3, 2, 3, 2, 2, 3, ... and agrees with all 105 DATA terms;
the orbit reading of A245219 gives 3, 2, 3, 2, 3, 2, 2, 3, ... and agrees with all 86 DATA terms.
-/

namespace OMA.S_oeis_a276862

/-- A276862 (offset 1): first differences of ⌊n (1 + √2)⌋. -/
noncomputable def a (n : ℕ) : ℤ :=
  ⌊((n : ℝ) + 1) * (1 + Real.sqrt 2)⌋ - ⌊(n : ℝ) * (1 + Real.sqrt 2)⌋

/-- A097509 (offset 0): the number of times that n occurs as ⌊k √2⌋ - k, k ≥ 0. -/
noncomputable def A097509 (n : ℕ) : ℕ :=
  Set.ncard {k : ℕ | ⌊(k : ℝ) * Real.sqrt 2⌋ - k = n}

/-- Membership in A001951: n = ⌊k √2⌋ for some k ≥ 1. -/
def InA001951 (n : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ ⌊(k : ℝ) * Real.sqrt 2⌋ = n

open Classical in
/-- The orbit of 1: apply x ↦ x + 1 at steps in A001951 and x ↦ 1/x at the other steps. -/
noncomputable def orbit : ℕ → ℝ
  | 0 => 1
  | n + 1 => if InA001951 (n + 1) then orbit n + 1 else 1 / orbit n

/-- The constant c of A245218: the supremum of the orbit. -/
noncomputable def c : ℝ := sSup (Set.range orbit)

/-- The complete quotients of c in the continued fraction algorithm. -/
noncomputable def cfx : ℕ → ℝ
  | 0 => c
  | n + 1 => 1 / Int.fract (cfx n)

/-- A245219 (offset 0): the continued fraction expansion of c. -/
noncomputable def A245219 (n : ℕ) : ℤ := ⌊cfx n⌋

/-- Dekking's conjectures: A276862 equals A097509 and A245219 (initial terms dropped). -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = (A097509 n : ℤ) ∧ a n = A245219 n := by
  sorry

end OMA.S_oeis_a276862

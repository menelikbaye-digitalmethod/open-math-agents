import Mathlib

/-!
# OEIS A330162: imaginary fundamental discriminants with b(-d)^3 > d/4 > b(-d)^2

Source: https://oeis.org/A330162
Credit: Sudharsan Rajendiran

For an imaginary fundamental discriminant `-d`, let `b(-d)` be the smallest prime `p` with
Kronecker symbol `(-d/p) = 1`. A330162 lists the `d` with `b(-d)^3 > d/4 > b(-d)^2`. The entry
remarks (Jianing Song) that it seems that this sequence contains 810 terms, the largest being
1154008.

Formalization conventions: `-d` is a fundamental discriminant iff `d = 3 (mod 4)` and `d` is
squarefree, or `d = 4m` with `m = 1` or `2 (mod 4)` and `m` squarefree. The Kronecker symbol
`(D/p)` is `jacobiSym D p` for odd primes `p` (it equals the Legendre symbol), and for `p = 2` it
is `1` iff `D = 1 (mod 8)`. Such a prime always exists for fundamental `-d`; we take `sInf` of
the set. The condition `b^3 > d/4 > b^2` is written `4 b^2 < d < 4 b^3`. The conjecture is stated
as: the set of terms has exactly 810 elements and its greatest element is 1154008 (the greatest
element also gives finiteness). Checked in Python for all `d <= 1.4 * 10^6`: 810 terms, matching
the listed data, the last being 1154008.
-/

namespace OMA.S_oeis_a330162

/-- `-d` is an (imaginary) fundamental discriminant. -/
def IsFundNeg (d : ℕ) : Prop :=
  (d % 4 = 3 ∧ Squarefree d) ∨ (d % 4 = 0 ∧ ((d / 4) % 4 = 1 ∨ (d / 4) % 4 = 2) ∧ Squarefree (d / 4))

/-- The prime `p` splits for the discriminant `D`: Kronecker symbol `(D/p) = 1`. -/
def Splits (D : ℤ) (p : ℕ) : Prop :=
  if p = 2 then D % 8 = 1 else jacobiSym D p = 1

/-- `b(-d)`: the smallest prime `p` with Kronecker symbol `(-d/p) = 1`. -/
noncomputable def b (d : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ Splits (-(d : ℤ)) p}

/-- The terms of A330162. -/
def S : Set ℕ := {d | IsFundNeg d ∧ 4 * b d ^ 2 < d ∧ d < 4 * b d ^ 3}

/-- Conjecture: A330162 has exactly 810 terms, the largest being 1154008. -/
theorem main : S.ncard = 810 ∧ IsGreatest S 1154008 := by
  sorry

end OMA.S_oeis_a330162

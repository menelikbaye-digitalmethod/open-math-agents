import Mathlib

/-!
# OEIS A321136: Reduced numbers with multiplicative persistence 12 in base 14

Source: https://oeis.org/A321136
Credit: Sudharsan Rajendiran

Let `p_14(n)` be the product of the base-14 digits of `n`. Two numbers are equivalent when they
have the same digit product, and the reduced number (class representative) of a class is its
smallest element. A321136 lists the reduced numbers whose multiplicative persistence in base 14
(the number of applications of `p_14` needed to reach a single base-14 digit) equals 12; its first
term is 82092087348200531993. The entry conjectures that, for every multiplicative persistence other than 2, the set
of reduced numbers with that persistence is finite. We state the case of this sequence: the set of
reduced numbers with multiplicative persistence 12 in base 14 is finite.

Conventions: `dp n = (Nat.digits 14 n).prod` (so `dp 0 = 1` and `0` falls in the class of `1`;
this only affects numbers of persistence 0). The persistence of `n` is the least `j`
with `dp^[j] n < 14`; such `j` exists since `dp n < n` for `n ≥ 14`. `n` is reduced when `n ≤ m` for
every `m` with `dp m = dp n`.
-/

namespace OMA.S_oeis_a321136

/-- The product of the base-14 digits of `n`. -/
def dp (n : ℕ) : ℕ := (Nat.digits 14 n).prod

/-- The multiplicative persistence of `n` in base 14. -/
noncomputable def pers (n : ℕ) : ℕ := sInf {j | dp^[j] n < 14}

/-- `n` is the smallest number with its base-14 digit product (a reduced number). -/
def IsReduced (n : ℕ) : Prop := ∀ m, dp m = dp n → n ≤ m

theorem main : {n : ℕ | IsReduced n ∧ pers n = 12}.Finite := by
  sorry

end OMA.S_oeis_a321136

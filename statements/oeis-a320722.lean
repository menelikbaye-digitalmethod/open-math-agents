import Mathlib

/-!
# OEIS A320722: Reduced numbers with multiplicative persistence 10 in base 15

Source: https://oeis.org/A320722
Credit: Sudharsan Rajendiran

Let `p_15(n)` be the product of the base-15 digits of `n`. Two numbers are equivalent when they
have the same digit product, and the reduced number (class representative) of a class is its
smallest element. A320722 lists the reduced numbers whose multiplicative persistence in base 15
(the number of applications of `p_15` needed to reach a single base-15 digit) equals 10; its first
term is 140410607143. The entry conjectures that, for every multiplicative persistence other than 2, the set
of reduced numbers with that persistence is finite. We state the case of this sequence: the set of
reduced numbers with multiplicative persistence 10 in base 15 is finite.

Conventions: `dp n = (Nat.digits 15 n).prod` (so `dp 0 = 1` and `0` falls in the class of `1`;
this only affects numbers of persistence 0). The persistence of `n` is the least `j`
with `dp^[j] n < 15`; such `j` exists since `dp n < n` for `n ≥ 15`. `n` is reduced when `n ≤ m` for
every `m` with `dp m = dp n`.
-/

namespace OMA.S_oeis_a320722

/-- The product of the base-15 digits of `n`. -/
def dp (n : ℕ) : ℕ := (Nat.digits 15 n).prod

/-- The multiplicative persistence of `n` in base 15. -/
noncomputable def pers (n : ℕ) : ℕ := sInf {j | dp^[j] n < 15}

/-- `n` is the smallest number with its base-15 digit product (a reduced number). -/
def IsReduced (n : ℕ) : Prop := ∀ m, dp m = dp n → n ≤ m

theorem main : {n : ℕ | IsReduced n ∧ pers n = 10}.Finite := by
  sorry

end OMA.S_oeis_a320722

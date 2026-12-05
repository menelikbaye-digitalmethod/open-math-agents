import Mathlib

/-!
# Primes in integral domains

Source: https://mathoverflow.net/questions/198947
Credit: @yhay81

The question contrasts rings of integers of number fields, which have infinitely many
non-associated prime elements, with the power series ring `F[[x]]` over a field `F`, of which
it says: for any field `F` there is only one prime of `F[[x]]` up to associates, namely `x`.
That claim about `F[[x]]` is stated here: `x` is a prime element of `F[[x]]`, and every prime
element of `F[[x]]` is associated to `x`.

Not stated here: the claim about rings of integers, and the actual question (whether some
integral domain has an open or very difficult finiteness question for its prime elements),
which asks for examples rather than a precise statement.
-/

namespace OMA.S_mo_198947

theorem main :
    ∀ (F : Type) [Field F], Prime (PowerSeries.X : PowerSeries F) ∧
        ∀ p : PowerSeries F, Prime p → Associated p PowerSeries.X := by
  sorry

end OMA.S_mo_198947

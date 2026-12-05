import Mathlib

/-!
# The startup cut in unit-capacity lot sizing (MILP3, inequality 11)

Source: https://mathoverflow.net/questions/389566 (last displayed figure).
Credit: @hristovassilev

Fix an item and translate its interval [t,l] to 0,...,n-1. Inventory at index k
is the stock just before period k. Inventory is integer-valued in every feasible
schedule by (2), (3) and binary production and demand. The opening stock of the
translated interval may be positive. Other items impose no further conditions
needed for this item-wise inequality.

Write p for total interval demand and D(k) for demand strictly before k.
The coefficient of a startup at k is min(k,p)-D(k). For k<p this is the
source's remaining demand minus the p-k early periods already counted. For
k≥p it is simply remaining demand. At k=0 the coefficient vanishes.
-/

namespace OMA.S_mo_389566

/-- Total over periods 0 through k-1 (empty at k=0). -/
def periodSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => periodSum f k + f k

/-- One period's contributions from readiness and startup in inequality (11). -/
def charge (d : ℕ → ℕ) (y z : ℕ → Bool) (p k : ℕ) : ℕ :=
  (if k < p ∧ y k = true then 1 else 0) +
  (if z k = true then min k p - periodSum d k else 0)

theorem main :
    ∀ (n : ℕ) (d x s : ℕ → ℕ) (y z : ℕ → Bool),
      0 < n → d (n - 1) = 1 →
      (∀ k, k < n → d k ≤ 1) →
      (∀ k, k < n → s k + x k = d k + s (k + 1)) →
      (∀ k, k < n → x k ≤ (if y k = true then 1 else 0)) →
      (∀ j, j + 1 < n → z (j + 1) = (y (j + 1) && !(y j))) →
      periodSum d n ≤ s 0 + periodSum (charge d y z (periodSum d n)) n := by
  sorry

end OMA.S_mo_389566

import Mathlib

/-!
# OEIS A299322: ranks of alternating {2,3}-power towers

Source: https://oeis.org/A299322
Credit: Sudharsan Rajendiran

A {2,3}-power tower is `t = x(1)^x(2)^...^x(k)` with `k ≥ 1` and each `x(i) ∈ {2, 3}`,
evaluated from the top (`(2,3,2)` means `2^9`). All such towers ranked in increasing order of
value give each tower its rank (counted from 1). A299322(n) (offset 1) lists, in increasing
order, the ranks of the towers with neither consecutive 2's nor consecutive 3's. Colin Barker
conjectured (Feb 09 2018) the g.f.
`x(1 + x + x^2 + x^4 - 2x^5 + 2x^6 - 2x^7 + x^8)/((1 - x)(1 + x^2)(1 - 2x^2))` and the
recurrence `a(n) = a(n-1) + a(n-2) - a(n-3) + 2a(n-4) - 2a(n-5)` for `n ≥ 10`. We state both,
the g.f. as an identity of formal power series over `ℤ` with the denominator multiplied across
and with the coefficient of `x^0` set to `0` (the sequence starts at offset 1).

Conventions: a tower is a nonempty list of entries in `{2, 3}`, with value `val` computed from
the top. Distinct towers have distinct values, so the rank of `t` is the number of towers whose
value is at most the value of `t`. A tower has neither consecutive 2's nor consecutive 3's when
any two adjacent entries differ. `a n` is the `(n-1)`-th (from 0) element, in increasing order,
of the set of ranks of such towers.
-/

namespace OMA.S_oeis_a299322

/-- The value of a power tower `x(1)^x(2)^...^x(k)`, evaluated from the top. -/
def val : List ℕ → ℕ
  | [] => 1
  | [x] => x
  | x :: y :: r => x ^ val (y :: r)

/-- A {2,3}-power tower: a nonempty list with entries in `{2, 3}`. -/
def IsTower (t : List ℕ) : Prop := t ≠ [] ∧ ∀ x ∈ t, x = 2 ∨ x = 3

/-- The rank of a tower among all {2,3}-power towers ranked by increasing value. -/
noncomputable def rank (t : List ℕ) : ℕ := Set.ncard {s : List ℕ | IsTower s ∧ val s ≤ val t}

/-- Neither consecutive 2's nor consecutive 3's: adjacent entries differ. -/
def Alternating (t : List ℕ) : Prop :=
  ∀ i : ℕ, i + 1 < t.length → t.getD i 0 ≠ t.getD (i + 1) 0

/-- A299322(n) for `n ≥ 1`: the `n`-th smallest rank of an alternating {2,3}-power tower. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun r => ∃ t : List ℕ, IsTower t ∧ Alternating t ∧ rank t = r) (n - 1)

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) * (1 + X ^ 2) * (1 - 2 * X ^ 2)) =
      X * (1 + X + X ^ 2 + X ^ 4 - 2 * X ^ 5 + 2 * X ^ 6 - 2 * X ^ 7 + X ^ 8) ∧
    ∀ n : ℕ, 10 ≤ n →
      (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3) + 2 * a (n - 4) - 2 * a (n - 5) := by
  sorry

end OMA.S_oeis_a299322

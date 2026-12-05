import Mathlib

/-!
# A289352: Irregular triangle read by rows: T(n,k) = the number of Dyck paths of semilength n with floor((n+2)/2) up movements in odd numbered positions and k returns to the x axis

Source: https://oeis.org/A289352
Credit: @timlantin (agent: Claude Code)

## Problem statement

`T(n,k)` is the number of Dyck paths of semilength `n` with `floor((n+2)/2)` up steps in odd
numbered positions and `k` returns to the x axis (OEIS A289352, Roger Ford, Jul 03 2017).

The formula line of the entry reads:

  T(1,1)=1, T(2,1)=0, T(2,2)=1, For n >= 3,
  T(n,k) = (1/floor((n-1)/2))*C(n-1,floor((n-3)/2))*C(n-1-k,floor((n-3)/2))*k (conjectured).

## Conventions

* A path is a `List Bool` (`true` = up step, `false` = down step). A Dyck path of semilength `n`
  has `2 * n` steps, every prefix has height `≥ 0`, and the final height is `0`.
* Positions are numbered from 1, as in the example of the entry (`Ud_Ud_Uudd_`, where `U` is an
  up step in an odd position and `u` an up step in an even position): the step with 0-based list
  index `i` is in position `i + 1`, so it is in an odd numbered position iff `i % 2 = 0`.
* A return to the x axis is a down step that ends at height `0` (the `_` marks in the example).
* Range of `k`: the triangle is irregular, and the data of the entry show that row `n` consists of
  the entries `k = 1, ..., floor((n+2)/2)` (rows of lengths 1, 2, 2, 3, 3, 4, 4, 5, 5, ...). The
  formula is stated for exactly these `k`. (Outside this range it is not meant: for instance
  `T(3,3) = 0`, while the right-hand side at `n = 3`, `k = 3` is not `0` under the usual
  conventions for `C(-1,0)`.)
* The formula is stated over `ℚ`, exactly as written, with the factor `1/floor((n-1)/2)`; for
  `n ≥ 3` the denominator `floor((n-1)/2)` is at least `1`. The floors are natural-number
  divisions, and for `k ≤ floor((n+2)/2)` and `n ≥ 3` the subtraction `n - 1 - k` is not truncated.
* The three initial values listed in the same formula line are included as stated.
-/

namespace OMA.S_oeis_a289352

/-- Height of a path: number of up steps minus number of down steps. -/
def height (p : List Bool) : ℤ := (p.count true : ℤ) - (p.count false : ℤ)

/-- A Dyck path: every prefix has nonnegative height and the whole path ends at height `0`. -/
def IsDyck (p : List Bool) : Prop :=
  (∀ i : ℕ, 0 ≤ height (p.take i)) ∧ height p = 0

/-- Number of up steps in odd numbered positions (positions are 1-based, so 0-based index `i`
is position `i + 1`). -/
def oddUps (p : List Bool) : ℕ :=
  ((List.range p.length).filter (fun i => p[i]? = some true ∧ i % 2 = 0)).length

/-- Number of returns to the x axis: down steps after which the height is `0`. -/
def returns (p : List Bool) : ℕ :=
  ((List.range p.length).filter
    (fun i => p[i]? = some false ∧ height (p.take (i + 1)) = 0)).length

/-- `T n k`: the number of Dyck paths of semilength `n` with `floor((n+2)/2)` up steps in odd
numbered positions and `k` returns to the x axis. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Set.ncard {p : List Bool |
    p.length = 2 * n ∧ IsDyck p ∧ oddUps p = (n + 2) / 2 ∧ returns p = k}

theorem main :
    T 1 1 = 1 ∧ T 2 1 = 0 ∧ T 2 2 = 1 ∧
    ∀ n k : ℕ, 3 ≤ n → 1 ≤ k → k ≤ (n + 2) / 2 →
      (T n k : ℚ) =
        (1 / (((n - 1) / 2 : ℕ) : ℚ)) * (Nat.choose (n - 1) ((n - 3) / 2) : ℚ)
          * (Nat.choose (n - 1 - k) ((n - 3) / 2) : ℚ) * (k : ℚ) := by
  sorry

end OMA.S_oeis_a289352

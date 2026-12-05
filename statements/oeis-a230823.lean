import Mathlib

/-!
# OEIS A230823: modified skew Dyck paths and a continued fraction g.f.

Source: https://oeis.org/A230823
Credit: Sudharsan Rajendiran

A230823(n) is the number of modified skew Dyck paths of semilength `n`: paths in the first quadrant
that begin at the origin, end on the `x`-axis, and consist of steps `U = (1,1)` (up),
`D = (1,-1)` (down) and `A = (-1,1)` (anti-down), such that `A` and `D` steps do not overlap.
Ilya Gutkovskiy conjectured (Jun 2017) the continued fraction g.f.
`1/(1 - x/(1 - (x + x^2)/(1 - (x + x^2 + x^3)/(1 - (x + x^2 + x^3 + x^4)/(1 - ...)))))`.

Formalization conventions.
* A path of semilength `n` has `2n` steps (each step changes the height by `1`), encoded as
  `w : Fin (2n) → Fin 3` with `0 = U`, `1 = D`, `2 = A`. It must stay in the first quadrant
  (every partial sum of `x`- and `y`-increments is `>= 0`) and end at height `0`. Following the
  Maple and Mathematica programs of the entry, A and D do not overlap means that no `D` step is
  immediately followed by an `A` step and no `A` step is immediately followed by a `D` step. This
  reproduces the listed examples `1, 1, 2, 6, 20, 73` by brute force.
* The continued fraction is `1 / W(1)` with `W(k) = 1 - (x + ... + x^k) / W(k+1)`. Since every
  numerator has order `1`, it converges `x`-adically and truncating at depth `d` (replacing
  `W(k + d)` by `1`) changes only coefficients of order at least `d`. So the conjecture says that
  `a(n)` is the coefficient of `x^n` of the depth-`(n+1)` truncation, over `ℚ`, for all `n >= 0`
  (offset `0`). We checked this for the 27 listed terms.
-/

namespace OMA.S_oeis_a230823

open PowerSeries

/-- The `x`-increment of a step: `U` and `D` move right, `A` moves left. -/
def dx (s : Fin 3) : ℤ := if s = 2 then -1 else 1

/-- The `y`-increment of a step: `U` and `A` move up, `D` moves down. -/
def dy (s : Fin 3) : ℤ := if s = 1 then -1 else 1

/-- The position after the first `i` steps of `w` (steps past the end count as `0`). -/
def posX {m : ℕ} (w : Fin m → Fin 3) (i : ℕ) : ℤ :=
  ∑ j : Fin m, if j.val < i then dx (w j) else 0

/-- The height after the first `i` steps of `w`. -/
def posY {m : ℕ} (w : Fin m → Fin 3) (i : ℕ) : ℤ :=
  ∑ j : Fin m, if j.val < i then dy (w j) else 0

/-- `w` is a modified skew Dyck path: it stays in the first quadrant, ends at height `0`, and no
`D` step is adjacent to an `A` step (in either order). -/
def IsPath {m : ℕ} (w : Fin m → Fin 3) : Prop :=
  (∀ i ≤ m, 0 ≤ posX w i ∧ 0 ≤ posY w i) ∧ posY w m = 0 ∧
    ∀ i j : Fin m, j.val = i.val + 1 → ¬ (w i = 1 ∧ w j = 2) ∧ ¬ (w i = 2 ∧ w j = 1)

open Classical in
/-- A230823(n): the number of modified skew Dyck paths of semilength `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin (2 * n) → Fin 3 => IsPath w).card

/-- `Wd d k`: the continued fraction `W(k)` truncated after `d` levels (`W(k + d)` replaced by 1). -/
noncomputable def Wd : ℕ → ℕ → PowerSeries ℚ
  | 0, _ => 1
  | d + 1, k => 1 - (∑ i ∈ Finset.Icc 1 k, X ^ i) * (Wd d (k + 1))⁻¹

theorem main :
    ∀ n : ℕ, (a n : ℚ) = coeff n ((Wd (n + 1) 1)⁻¹) := by
  sorry

end OMA.S_oeis_a230823

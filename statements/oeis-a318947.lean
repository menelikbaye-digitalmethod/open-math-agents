import Mathlib

/-!
# OEIS A318947: valleys of altitude 2 on non-decreasing Dyck paths (column 2 of A318945)

Source: https://oeis.org/A318947
Credit: Sudharsan Rajendiran

A318945 is the triangle `T(n, k)` from Czabarka, Florez, Junes and Ramirez, Enumerations of peaks and
valleys on non-decreasing Dyck paths, Discrete Math. 341 (2018), Table 4: `T(n, k)` is the total number of
valleys of altitude `k` over all non-decreasing Dyck paths of semilength `n`, a Dyck path being
non-decreasing when the altitudes of its valleys, read from left to right, form a weakly increasing
sequence (the OEIS name abbreviates this as Dyck paths with valleys of altitude `k`). A318947 is column 2,
`a(n) = T(n, 2)` (offset 0, so `a(0) = a(1) = a(2) = a(3) = 0`). Colin Barker conjectured (Oct 2018) the
g.f. `x^4 (1 - x)^3 / ((1 - 2x)^3 (1 - 3x + x^2))` and the recurrence
`a(n) = 9a(n-1) - 31a(n-2) + 50a(n-3) - 36a(n-4) + 8a(n-5)` for `n > 7`.
We state the g.f. as an identity of formal power series over `ℤ` with the denominator multiplied across,
together with the recurrence.

Conventions: a path is a list of steps, `true` for an up step `U = (1, 1)` and `false` for a down step
`D = (1, -1)`, starting at the origin. A Dyck path of semilength `n` has `2n` steps, never goes below the
x-axis and ends on it. A valley is a down step immediately followed by an up step, and its altitude is the
height of the lattice point between these two steps.
-/

namespace OMA.S_oeis_a318947

/-- The height reached by the path `l` (number of up steps minus number of down steps). -/
def height (l : List Bool) : ℤ := (l.map fun b => if b then (1 : ℤ) else -1).sum

/-- `l` is a Dyck path: no prefix of `l` ends below the x-axis, and `l` ends on the x-axis. -/
def IsDyckPath (l : List Bool) : Prop :=
  (∀ i ≤ l.length, 0 ≤ height (l.take i)) ∧ height l = 0

instance : DecidablePred IsDyckPath := fun l => by unfold IsDyckPath; infer_instance

/-- `valleys h l`: the altitudes, from left to right, of the valleys of the path `l` started at
altitude `h`. A valley is a down step immediately followed by an up step; its altitude is the height of
the point between these two steps. -/
def valleys : ℤ → List Bool → List ℤ
  | h, false :: true :: l => (h - 1) :: valleys (h - 1) (true :: l)
  | h, true :: l => valleys (h + 1) l
  | h, false :: l => valleys (h - 1) l
  | _, [] => []

/-- The non-decreasing Dyck paths of semilength `n`: Dyck paths with `2n` steps whose sequence of
valley altitudes (from left to right) is weakly increasing. -/
def nonDecDyckPaths (n : ℕ) : Finset (List Bool) :=
  ((Finset.univ : Finset (Fin (2 * n) → Bool)).image List.ofFn).filter fun l =>
    IsDyckPath l ∧ (valleys 0 l).Pairwise (· ≤ ·)

/-- The triangle A318945: `T n k` is the total number of valleys of altitude `k` over all non-decreasing
Dyck paths of semilength `n`. -/
def T (n : ℕ) (k : ℤ) : ℕ := ∑ l ∈ nonDecDyckPaths n, (valleys 0 l).count k

/-- A318947(n) = T(n, 2): the total number of valleys of altitude 2 over all non-decreasing Dyck paths
of semilength `n`. -/
def a (n : ℕ) : ℕ := T n 2

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => (a n : ℤ)) * ((1 - 2 * X) ^ 3 * (1 - 3 * X + X ^ 2)) =
        X ^ 4 * (1 - X) ^ 3 ∧
      ∀ n, 8 ≤ n → (a n : ℤ) =
        9 * a (n - 1) - 31 * a (n - 2) + 50 * a (n - 3) - 36 * a (n - 4) + 8 * a (n - 5) := by
  sorry

end OMA.S_oeis_a318947

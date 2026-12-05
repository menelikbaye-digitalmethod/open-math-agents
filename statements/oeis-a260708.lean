import Mathlib

/-!
# OEIS A260708 equals 0 followed by A264041

Source: https://oeis.org/A260708

Credit: @max-otc

Claim: A260708(0) = 0, and for n ≥ 1, A260708(n) = A264041(n), the maximum number of diagonals
in an n X n grid of unit squares, at most one per square, with no two diagonals sharing an endpoint
(so none cross or touch).
Conventions: A260708 has offset 0 and is defined by its recurrence. A264041 has offset 1.
A diagonal is (i, j, b) with i, j < n; b = false joins corners (i,j),(i+1,j+1), b = true joins
(i+1,j),(i,j+1).
-/

namespace OMA.S_oeis_a260708

/-- A260708: a(2n) = n(2n+1), a(1)=1, a(3)=6, a(5)=16, a(2n+7) = a(2n+1) + 12n + 28. -/
def a (m : ℕ) : ℕ :=
  if h0 : m % 2 = 0 then m / 2 * (m + 1)
  else if h1 : m = 1 then 1
  else if h3 : m = 3 then 6
  else if h5 : m = 5 then 16
  else a (m - 6) + 6 * (m - 7) + 28
decreasing_by omega

/-- Endpoints (lattice corners) of a diagonal. -/
def ends (d : ℕ × ℕ × Bool) : Finset (ℕ × ℕ) :=
  if d.2.2 then {(d.1 + 1, d.2.1), (d.1, d.2.1 + 1)}
  else {(d.1, d.2.1), (d.1 + 1, d.2.1 + 1)}

/-- A set of diagonals is valid in an n X n grid: inside the grid, at most one per square,
and no two share an endpoint. -/
def Valid (n : ℕ) (S : Finset (ℕ × ℕ × Bool)) : Prop :=
  (∀ d ∈ S, d.1 < n ∧ d.2.1 < n) ∧
  ∀ d ∈ S, ∀ e ∈ S, d ≠ e → (d.1, d.2.1) ≠ (e.1, e.2.1) ∧ Disjoint (ends d) (ends e)

/-- A264041: maximum number of non-touching diagonals in an n X n grid. -/
noncomputable def maxDiag (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset (ℕ × ℕ × Bool), Valid n S ∧ S.card = k}

theorem main : a 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n → a n = maxDiag n := by
  sorry

end OMA.S_oeis_a260708

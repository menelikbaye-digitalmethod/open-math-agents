import Mathlib

/-!
# Laplace equation with mixed boundary conditions

Source: https://mathoverflow.net/questions/48366
Credit: @pankajarm

What is stated: the last part of the question, for the discrete Laplace equation with the
standard five-point Laplacian on a rectangular grid: with Dirichlet data on two opposing sides and
Neumann data on the other two sides, a solution always exists and it is unique. The grid has
interior nodes (i, j) with 1 <= i <= m and 1 <= j <= n. `IsSol m n a b c d u` says:
(1) Dirichlet sides: u 0 j = a j and u (m+1) j = b j for 1 <= j <= n;
(2) Neumann sides: u i 0 - u i 1 = c i and u i (n+1) - u i n = d i for 1 <= i <= m
    (the outward difference across each of the two other sides is prescribed);
(3) five-point Laplace equation at every interior node:
    u (i-1) j + u (i+1) j + u i (j-1) + u i (j+1) = 4 * u i j.
`main`: for all m, n >= 1 and all data a, b, c, d there is a solution u, and every solution v
agrees with u at every node (i, j) of the extended grid 0 <= i <= m+1, 0 <= j <= n+1 other than
the four corners (that is: interior nodes, Dirichlet nodes and Neumann ghost nodes).
Reading choices: the Neumann condition is discretised by the usual first-order outward difference
between a row of ghost/boundary nodes (j = 0 and j = n+1) and the adjacent interior row; the mesh
width is absorbed into the data c, d. Data are arbitrary real values (the functions a, b, c, d are
only used at the relevant indices). Grid functions are functions on all of Z x Z, constrained only
on the grid; the four corner nodes enter no equation, so uniqueness is asserted at all other nodes of the
extended grid.
Asks left out: the continuous problem on the rectangle (existence and uniqueness there depend on
the regularity class of the data and of the solution).
How it is settled: proved in the proof file; uniqueness by the discrete maximum principle
(a positive interior maximum propagates to a Dirichlet side), existence because an injective
linear map of a finite-dimensional space to itself is surjective.
-/

namespace OMA.S_mo_48366

/-- `u` solves the five-point discrete Laplace equation on the `m` by `n` grid with Dirichlet data
`a`, `b` on the sides `i = 0`, `i = m + 1` and Neumann data `c`, `d` on the sides next to the rows
`j = 1`, `j = n`. -/
def IsSol (m n : ℕ) (a b c d : ℤ → ℝ) (u : ℤ → ℤ → ℝ) : Prop :=
  (∀ j : ℤ, 1 ≤ j → j ≤ n → u 0 j = a j ∧ u (m + 1) j = b j) ∧
  (∀ i : ℤ, 1 ≤ i → i ≤ m → u i 0 - u i 1 = c i ∧ u i (n + 1) - u i n = d i) ∧
  (∀ i j : ℤ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
    u (i - 1) j + u (i + 1) j + u i (j - 1) + u i (j + 1) = 4 * u i j)

theorem main : ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ (a b c d : ℤ → ℝ),
    ∃ u : ℤ → ℤ → ℝ, IsSol m n a b c d u ∧
      ∀ v : ℤ → ℤ → ℝ, IsSol m n a b c d v →
        ∀ i j : ℤ, 0 ≤ i → i ≤ m + 1 → 0 ≤ j → j ≤ n + 1 →
          (1 ≤ i ∧ i ≤ m ∨ 1 ≤ j ∧ j ≤ n) → v i j = u i j := by sorry

end OMA.S_mo_48366

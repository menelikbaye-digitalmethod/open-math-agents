import Mathlib

/-!
# Totally positivity and the open Toda chain

Source: https://mathoverflow.net/questions/499285 (Jeanne Scott, 18 August 2025)
Credit: @sobrien032

> Question: Are there non-constant solutions $x_n = x_n(t)$ and $y_n = y_n(t)$ of the open Toda chain $(\dagger)$ for which $\mathcal{A}$ is totally positive within some continuous range of values, e.g. all $t \in (a,b)$ or, perhaps, for all $t \in (-\infty, 0]$?
>
> Ideally I would also like the solutions to be non-periodic, i.e. there should exist no integer $k>0$ such that $x_{n+k}(t) = x_n(t)$ and $y_{n+k}(t)=y_n(t)$ for all $n \in \Bbb{Z}$.

`main` states the existence of such a solution on a nonempty open time interval and the
existence on the explicitly suggested half-line.

The solution is indexed by all integers, with all real times in the domain of each coordinate.
`OpenToda` uses the two derivatives in the question at every site and real time.
`todaMatrix` has unit subdiagonal, diagonal x and superdiagonal y. Each finite minor uses
row and column indices in increasing order. `TotallyPositive` requires a positive determinant
if a permutation matches every row to a column at integer distance at most one, the criterion
for a minor to be allowed by the tridiagonal pattern. The empty minor has determinant one.
This uses the all-minors wording confirmed in the comments. In particular, it uses the
superdiagonal of the displayed bi-infinite matrix throughout.

`GoodOn` says the solution varies with time within the specified range in at least one
coordinate, and the matrix at each time in that range is totally positive and has no positive
integer spatial period. This reads the non-block-Toeplitz request pointwise in time.
The two time ranges are stated as separate existence claims.

The symmetric formulation, periodic reductions and finite and half-open examples are
background. The second addendum's request for an example reiterates the existence question.
-/

namespace OMA.S_mo_499285

/-- The two equations of the bi-infinite open Toda chain. -/
def OpenToda (x y : ℤ → ℝ → ℝ) : Prop :=
  ∀ (n : ℤ) (t : ℝ),
    HasDerivAt (x n) (y n t - y (n - 1) t) t ∧
    HasDerivAt (y n) (y n t * (x (n + 1) t - x n t)) t

/-- The tridiagonal matrix at a fixed time. -/
def todaMatrix (x y : ℤ → ℝ) : Matrix ℤ ℤ ℝ :=
  Matrix.of fun i j =>
    if j = i - 1 then 1 else if j = i then x i else if j = i + 1 then y i else 0

/-- Strict positivity of every minor permitted by the tridiagonal pattern. -/
def TotallyPositive (A : Matrix ℤ ℤ ℝ) : Prop :=
  ∀ (m : ℕ) (rows cols : Fin m → ℤ), StrictMono rows → StrictMono cols →
    (∃ σ : Equiv.Perm (Fin m), ∀ i, rows (σ i) - 1 ≤ cols i ∧ cols i ≤ rows (σ i) + 1) →
    0 < (A.submatrix rows cols).det

/-- Time variation and pointwise total positivity and spatial aperiodicity on a range. -/
def GoodOn (x y : ℤ → ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∃ (n : ℤ) (u v : ℝ), u ∈ s ∧ v ∈ s ∧ (x n u ≠ x n v ∨ y n u ≠ y n v)) ∧
  ∀ t ∈ s, TotallyPositive (todaMatrix (fun n => x n t) (fun n => y n t)) ∧
    ∀ k : ℤ, 0 < k → ∃ n : ℤ, x (n + k) t ≠ x n t ∨ y (n + k) t ≠ y n t

/-- The requested nonconstant, spatially aperiodic, totally positive solutions exist. -/
theorem main :
    (∃ (x y : ℤ → ℝ → ℝ) (a b : ℝ), a < b ∧ OpenToda x y ∧ GoodOn x y (Set.Ioo a b)) ∧
    (∃ x y : ℤ → ℝ → ℝ, OpenToda x y ∧ GoodOn x y (Set.Iic 0)) := by
  sorry

end OMA.S_mo_499285

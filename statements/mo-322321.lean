import Mathlib

/-!
# What optimization problems have solutions with few nonzeros?

Source: https://mathoverflow.net/questions/322321/what-optimization-problems-have-solutions-with-few-nonzeros
Credit: @xor2k

The question (MathOverflow 322321) starts from the linear program: maximize
c_1 x_1 + ... + c_n x_n subject to a_{i1} x_1 + ... + a_{in} x_n = b_i for i = 1, ..., m and
x_1, ..., x_n >= 0, and recalls that if it has an optimal solution, then it has an optimal
solution in which at most m variables are non-zero. It then asks:
  MY QUESTION IS: is this true in general? I.e., is it true that, if we replace each term
  $a_{ij}x_i$ in the above program with a term $f_{ij}(x_i)$, where $f_{ij}$ is a concave
  function (such as $f_{ij}(x_i) = (x_i)^{0.7}$), then there is still an optimal solution with
  at most $m$ nonzeros?

What is stated: the claim exactly as asked, for all m, n, all concave functions f_{ij}, all
right-hand sides b and all objective vectors c: if the program
  maximize sum_j c_j x_j subject to sum_j f_{ij}(x_j) = b_i (all i) and x_j >= 0 (all j)
has an optimal solution, then it has an optimal solution with at most m nonzero coordinates.

Reading choices:
* The term a_{ij} x_i of the question is the term a_{ij} x_j of the program (index misprint);
  it is replaced by f_{ij}(x_j).
* Concave means concave on the half-line [0, oo) where the variables live
  (`ConcaveOn ℝ (Set.Ici 0)`); the example (x)^{0.7} of the question is only defined there.
* An optimal solution is a feasible point at which the objective is at least its value at every
  feasible point. The number of nonzeros is the number of indices j with x_j different from 0.
-/

namespace OMA.S_mo_322321

/-- Feasibility for the program with constraint functions `f i j`, right-hand sides `b`:
`x ≥ 0` and `∑ j, f i j (x j) = b i` for every constraint `i`. -/
def Feasible {m n : ℕ} (f : Fin m → Fin n → ℝ → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, f i j (x j) = b i

/-- `x` is an optimal solution of: maximize `∑ j, c j * x j` over the feasible points. -/
def Optimal {m n : ℕ} (f : Fin m → Fin n → ℝ → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (x : Fin n → ℝ) : Prop :=
  Feasible f b x ∧ ∀ y, Feasible f b y → ∑ j, c j * y j ≤ ∑ j, c j * x j

/-- With concave constraint functions, an optimal solution, if one exists, can be chosen with at
most `m` nonzero coordinates. -/
theorem main :
    ∀ (m n : ℕ) (f : Fin m → Fin n → ℝ → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ),
      (∀ i j, ConcaveOn ℝ (Set.Ici 0) (f i j)) →
      (∃ x, Optimal f b c x) →
      ∃ x, Optimal f b c x ∧ (Finset.univ.filter fun j => x j ≠ 0).card ≤ m := by
  sorry

end OMA.S_mo_322321

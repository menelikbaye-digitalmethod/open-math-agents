import Mathlib

/-!
# Continuity of a constrained parameterized convex optimization problem

Source: https://mathoverflow.net/questions/332456

The question (MathOverflow 332456) considers the parameterized problem

    s(p) = argmin_x g(x)   subject to   A(p) x = b(p),   x_min ≼ x ≼ x_max,

where `A(p) ∈ ℝ^{m×n}`, `x ∈ ℝ^n`, `b(p) ∈ ℝ^n` (as printed) and `≼` is element-wise inequality,
under the assumptions

* A.1a `g` is strictly convex and continuously differentiable,
* A.1b `g` is 'well behaved*' (the footnote is not in the source text, see below),
* A.2 `A(p)` is full row-rank,
* A.3 the elements of `A(p)` and `b(p)` are `C¹`,
* A.4 `A(p) x = b(p)` is feasible for some `x` with `x_min ≼ x ≼ x_max`.

The asker wants to prove that `s(p)` is continuous ('I want to proove continuity of s(p)', sic) and
then gives a proof draft; the text available to us stops after 'Step 1 KKT Qualifications and
existence of an ...'.  `main` is that conjecture: under A.1a, A.2, A.3, A.4 the argmin map `s` is
continuous.

## Conventions and reading choices

* Dimensions. `n m : ℕ` are arbitrary and universally quantified inside `main`. Vectors of `ℝ^n` are
  `Fin n → ℝ` (product topology), `A(p)` is a `Matrix (Fin m) (Fin n) ℝ`, `x_min x_max : Fin n → ℝ`
  are arbitrary vectors, and `≼` is the pointwise order `≤` on `Fin n → ℝ`.
* The right-hand side is `b(p) ∈ ℝ^m`. The source prints `ℝ^n`, a typo: with `A(p) ∈ ℝ^{m×n}` the
  equation `A(p) x = b(p)` forces `b(p) ∈ ℝ^m` (for `m = n` the two agree).
* The parameter. `p` is written unbolded, so it is a real number; `A b : ℝ → ...` are defined for all
  `p : ℝ`. The source gives no domain for `p`. For any nonempty open interval of parameters the
  conjecture has the same truth value (the singular parameter value of the instance that refutes
  `main` can be moved inside the interval by a translation of `p`).
* A.1a: `StrictConvexOn ℝ Set.univ g` and `ContDiff ℝ 1 g` for `g : (Fin n → ℝ) → ℝ`.
* A.2: `(A p).rank = m` for every `p` (`Matrix.rank` is the rank of `x ↦ A x`, i.e. the number of
  linearly independent rows; `m` rows means full row rank).
* A.3: every entry function `p ↦ A p i j` and `p ↦ b p i` is `ContDiff ℝ 1`.
* A.4: for every `p` the feasible set `{x | A p x = b p, x_min ≼ x ≼ x_max}` is nonempty. (If 'some x'
  is read as one `x` working for all `p`, the hypothesis is stronger; the instance that refutes
  `main` satisfies this stronger reading as well, with `x = (0, 1)`.)
* The argmin. `s : ℝ → (Fin n → ℝ)` is a function with `s p` in the feasible set at `p` and
  `g (s p) ≤ g x` for every feasible `x` (`IsMinOn`). Under A.1a and A.4 the minimiser exists
  (continuous `g` on a nonempty compact set) and is unique (strict convexity, convex feasible set),
  so `s` is exactly the argmin map `p ↦ argmin`, and the hypothesis on `s` is satisfiable. Continuity
  of `s(p)` is `Continuous s`.
* A.1b is omitted, and this is the one gap to the source. The footnote that defines 'well behaved' is
  not part of the source text (cut off together with the proof draft). A.1b is listed next to A.1a as
  a property of `g` alone, and no property of `g` alone can restore continuity: for every strictly
  convex continuous `g` on `ℝ^n`, `n ≥ 2`, there is data with `m = 1` satisfying A.2, A.3, A.4 whose
  argmin map is discontinuous at `p = 0`. (Take `A(p) = (-p², 1, 0, ..., 0)`, `b = 1`, `x_min = 0`,
  `x_max = (1, 1, 0, ..., 0)` when the minimiser of `t ↦ g(t, 1, 0, ..., 0)` on `[0, 1]` is not at
  `t = 0`; take `A(p) = (p², 1, 0, ..., 0)`, `b = 1 + p²` otherwise. The feasible set is the segment
  `[0, 1] × {1}` at `p = 0` and one endpoint of it for `p ≠ 0`.) So, if A.1b is a condition on `g`
  that some strictly convex `C¹` function on `ℝ^n` (`n ≥ 2`) satisfies, the claim without A.1b has the
  same truth value as the claim with A.1b; this is why `main` is stated for every `g` with A.1a. If the
  footnote instead restricted the dimension or the data (`A`, `b`, `x_min`, `x_max`), `main` would not
  be the asker's claim; a condition on `g` ('well behaved') is the natural reading of A.1b.
-/

namespace OMA.S_mo_332456

/-- The feasible set `{x ∈ ℝ^n | A x = b, x_min ≼ x ≼ x_max}` of the optimization problem for fixed
data `A`, `b`, `x_min`, `x_max` (`≼` is the pointwise order). -/
def feasibleSet {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xmin xmax : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {x | A.mulVec x = b ∧ xmin ≤ x ∧ x ≤ xmax}

theorem main :
    ∀ (n m : ℕ) (g : (Fin n → ℝ) → ℝ) (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (b : ℝ → Fin m → ℝ)
      (xmin xmax : Fin n → ℝ) (s : ℝ → Fin n → ℝ),
      (StrictConvexOn ℝ Set.univ g ∧ ContDiff ℝ 1 g) →
      (∀ p, (A p).rank = m) →
      ((∀ i j, ContDiff ℝ 1 fun p => A p i j) ∧ ∀ i, ContDiff ℝ 1 fun p => b p i) →
      (∀ p, (feasibleSet (A p) (b p) xmin xmax).Nonempty) →
      (∀ p, s p ∈ feasibleSet (A p) (b p) xmin xmax ∧
        IsMinOn g (feasibleSet (A p) (b p) xmin xmax) (s p)) →
      Continuous s := by
  sorry

end OMA.S_mo_332456

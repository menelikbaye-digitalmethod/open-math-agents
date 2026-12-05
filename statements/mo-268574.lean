import Mathlib

/-!
# Shortest vector problem with a null vector constraint

Source: https://mathoverflow.net/questions/268574
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Equip `ℤⁿ` with two symmetric bilinear forms: a positive definite one with Gram matrix `A`, and
an indefinite one with Gram matrix `J`, the `p, q` signature matrix, `n = p + q`. Both `A` and `J`
have determinant `1`. Let `N_J` be the set of nonzero integer vectors `v` with `(v, v)_J = 0`, and
`μ₀(A) = min_{v ∈ N_J} (v, v)_A`. The source asks for algorithms computing `μ₀(A)` (not part of
`main`), and whether there is a decent upper bound on `μ₀(A)` as a function of the dimension `n`
and the signature `p, q`. `main` states that there is one: a function `B(p, q)` such that every
admissible `A` has a nonzero null vector `v` with `(v, v)_A ≤ B(p, q)`, that is, `μ₀(A) ≤ B(p, q)`.

Conventions.
* The `p, q` signature matrix is the diagonal matrix with `p` entries `1` followed by `q` entries
  `-1`. It is indefinite, so `p ≥ 1` and `q ≥ 1`. Its determinant is `(-1)^q`, so the hypothesis
  `det J = 1` restricts to even `q`.
* `A` is a real symmetric positive definite matrix (`Matrix.PosDef`) with determinant `1`.
* `(v, v)_M = vᵀ M v` for an integer vector `v`, viewed in `ℝⁿ`.
* `μ₀(A) ≤ B` is stated as the existence of a nonzero null vector `v` with `(v, v)_A ≤ B`. The
  minimum is attained (the vectors of `A`-length at most a given bound are finitely many), and
  `N_J` is nonempty (it contains `e₁ + e_{p+1}`), so this is the same as a bound on the minimum.
-/

namespace OMA.S_mo_268574

/-- The `p, q` signature matrix `diag(1, …, 1, -1, …, -1)`. -/
def signatureMatrix (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
  Matrix.diagonal fun i => if (i : ℕ) < p then 1 else -1

/-- The quadratic form `vᵀ M v` at an integer vector. -/
def qf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) : ℝ :=
  dotProduct (fun i => (v i : ℝ)) (M.mulVec fun i => (v i : ℝ))

/-- There is an upper bound on the shortest null vector depending only on the signature. -/
theorem main :
    ∃ B : ℕ → ℕ → ℝ, ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → (signatureMatrix p q).det = 1 →
      ∀ A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ, A.PosDef → A.det = 1 →
        ∃ v : Fin (p + q) → ℤ, v ≠ 0 ∧ qf (signatureMatrix p q) v = 0 ∧ qf A v ≤ B p q := by
  sorry

end OMA.S_mo_268574

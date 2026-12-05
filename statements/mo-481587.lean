import Mathlib

/-!
# Minimum eigenvalue of a symmetric matrix

Source: https://mathoverflow.net/questions/481587
Credit: @Aryan-Poonacha

P(n, r) is the set of injective maps [r] → [n], here `Fin r ↪ Fin n`. The matrix has entry
x ^ d(σ, τ) at (σ, τ), where d is the Hamming distance (Mathlib's `hammingDist`). Indexing the
matrix by `Fin r ↪ Fin n` instead of an enumeration σ_1, ..., σ_{nPr} only permutes rows and
columns, so the eigenvalues are unchanged. `eigs n r x` is the set of real eigenvalues and
`f n r x` is its least element, the asker's f_{(n,r)}(x). The matrix is real symmetric, so this
set is finite and nonempty when r ≤ n.

For n ≥ r > 1 and x in (-1/(n-1), 0) the question asks two things: whether the eigenvalue
(1 - x)^(r-1) (1 + (r-1) x) is the minimum f_{(n,r)}(x), and for a proof of
f_{(n,r)}(x) > f_{(n,r-1)}(x) > 1 + (n-1) x.
`main` states that the answer to the first is no and that the second fails as written.
-/

namespace OMA.S_mo_481587

/-- The matrix with entry `x ^ d(σ, τ)`, `d` the Hamming distance on `P(n, r)`. -/
noncomputable def kernel (n r : ℕ) (x : ℝ) : Matrix (Fin r ↪ Fin n) (Fin r ↪ Fin n) ℝ :=
  fun σ τ => x ^ hammingDist (σ : Fin r → Fin n) (τ : Fin r → Fin n)

/-- The real eigenvalues of `kernel n r x`. -/
def eigs (n r : ℕ) (x : ℝ) : Set ℝ :=
  {a | ∃ v : (Fin r ↪ Fin n) → ℝ, v ≠ 0 ∧ (kernel n r x).mulVec v = a • v}

/-- The minimum eigenvalue `f_{(n,r)}(x)`. -/
noncomputable def f (n r : ℕ) (x : ℝ) : ℝ := sInf (eigs n r x)

theorem main :
    ¬ (∀ n r : ℕ, 1 < r → r ≤ n → ∀ x : ℝ, -1 / ((n : ℝ) - 1) < x → x < 0 →
        IsLeast (eigs n r x) ((1 - x) ^ (r - 1) * (1 + ((r : ℝ) - 1) * x))) ∧
    ¬ (∀ n r : ℕ, 1 < r → r ≤ n → ∀ x : ℝ, -1 / ((n : ℝ) - 1) < x → x < 0 →
        f n (r - 1) x < f n r x ∧ 1 + ((n : ℝ) - 1) * x < f n (r - 1) x) := by
  sorry

end OMA.S_mo_481587

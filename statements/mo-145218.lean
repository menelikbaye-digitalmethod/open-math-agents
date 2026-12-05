import Mathlib

/-!
# Rank of the smallest rank-reducing perturbation of a general matrix

Source: https://mathoverflow.net/questions/145218
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The question (MathOverflow 145218): Let `A` be a general `m × n` matrix (not necessarily square, and
not necessarily of full rank). Let `‖·‖` be a norm for `m × n` matrices that is induced from a norm
for `m` vectors and from another norm for `n` vectors (a completely arbitrary induced norm, not
necessarily a standard Holder norm). Let `E` be an `m × n` matrix of smallest norm such that
`rank (A + E) < rank (A)`. Can `E` always be chosen to have `rank (E) = 1`?

The question has no answer on the site. We state the affirmative answer; a refutation of this
statement would answer the question in the negative.

Conventions.
* Matrices are real, of size `m × n`, and act on column vectors by `Matrix.mulVec`.
* `IsNorm N` says that `N` is a norm on `Fin k → ℝ`: nonnegative, zero only at zero, absolutely
  homogeneous, and subadditive. The two vector norms are arbitrary such functions.
* `opNorm Nm Nn E` is the induced matrix norm, the supremum of `Nm (E x)` over all `x` with
  `Nn x ≤ 1`.
* A perturbation of smallest norm among the rank-reducing ones can be chosen of rank 1 exactly when
  every rank-reducing `E` is matched by a rank-reducing `E'` of rank 1 whose norm is at most that
  of `E`; this is the statement. (For `A = 0` there is no rank-reducing perturbation and nothing is
  claimed.)
-/

namespace OMA.S_mo_145218

/-- `N` is a norm on the real vector space `Fin k → ℝ`. -/
def IsNorm {k : ℕ} (N : (Fin k → ℝ) → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 → x = 0) ∧ (∀ (c : ℝ) (x : Fin k → ℝ), N (c • x) = |c| * N x) ∧
    ∀ x y, N (x + y) ≤ N x + N y

/-- The matrix norm induced by the vector norms `Nm` (on the target) and `Nn` (on the source). -/
noncomputable def opNorm {m n : ℕ} (Nm : (Fin m → ℝ) → ℝ) (Nn : (Fin n → ℝ) → ℝ)
    (E : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {t : ℝ | ∃ x : Fin n → ℝ, Nn x ≤ 1 ∧ t = Nm (E.mulVec x)}

/-- For every induced matrix norm, a smallest rank-reducing perturbation can be taken of rank 1. -/
theorem main : ∀ (m n : ℕ) (Nm : (Fin m → ℝ) → ℝ) (Nn : (Fin n → ℝ) → ℝ),
    IsNorm Nm → IsNorm Nn →
    ∀ A E : Matrix (Fin m) (Fin n) ℝ, (A + E).rank < A.rank →
      ∃ E' : Matrix (Fin m) (Fin n) ℝ,
        E'.rank = 1 ∧ (A + E').rank < A.rank ∧ opNorm Nm Nn E' ≤ opNorm Nm Nn E := by
  sorry

end OMA.S_mo_145218

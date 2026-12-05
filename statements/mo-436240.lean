import Mathlib

/-!
# Measurability of eigenvalues-eigenvectors of a positive compact operator

Source: https://mathoverflow.net/questions/436240
Credit: @lucataco

The question (asked by user127022). Let `H` be a separable Hilbert space over `ℝ` and let `A` be
the set of positive, compact linear operators `a : H → H`. The question recalls that, by the
spectral theorem, given `a ∈ A` there are scalars `λ_{1,a} ≥ λ_{2,a} ≥ ⋯ ≥ 0` and an orthonormal
basis `Φ_a = {φ_{1,a}, φ_{2,a}, …}` of `H` such that `a(φ_{k,a}) = λ_{k,a} φ_{k,a}` for all `k`,
and asks:

1. Are the mappings `a ↦ λ_{k,a}` measurable?
2. Is it possible to choose `Φ_a` such that the mappings `a ↦ φ_{k,a}` are measurable?

On `ℝ` and `H` the Borel sigma-fields are meant, and on `A` the asker accepts any reasonable
sigma-field. The question then repeats both items for a family of Mercer kernels `k_z` on
`[0,1]^2` depending measurably on a parameter `z`.

Status on the page: no answer has been posted. In the comments Christian Remling points out that
the min-max principle gives `|λ_k(S) - λ_k(T)| ≤ ‖S - T‖`, which settles item 1; item 2 is not
settled on the page.

What `main` states: item 1, one of the questions the asker wants answered. For every assignment
`lam` of an eigenvalue sequence `lam a` to each `a ∈ A`, and every `k`, the map `a ↦ lam a k` is
measurable on `A`.

Conventions and encoding choices.

* `A` is `posCompact H`, a subset of the bounded operators `H →L[ℝ] H`: the operators that are
  compact (`IsCompactOperator`) and positive (`ContinuousLinearMap.IsPositive`, that is,
  self-adjoint with `0 ≤ ⟪a x, x⟫` for all `x`).
* The sigma-field on `A` is the Borel sigma-field of the operator norm topology (the subspace
  topology of `A` inside `H →L[ℝ] H`); on `ℝ` it is the Borel sigma-field.
* The eigenvalues are indexed from `0`: `lam a 0 ≥ lam a 1 ≥ ⋯ ≥ 0` stands for
  `λ_{1,a} ≥ λ_{2,a} ≥ ⋯ ≥ 0`.
* `IsEigenSeq a l` says that `l` lists the eigenvalues of `a` in decreasing order with
  multiplicity: `l` is antitone and nonnegative, and there is an orthonormal sequence `φ` of
  eigenvectors, `a (φ k) = l k • φ k`, such that `a` vanishes on every vector orthogonal to all
  `φ k`. When `φ` is an orthonormal basis of `H` the last condition holds automatically, so every
  decomposition as described in the question is of this form. The condition is not stated with
  an orthonormal basis because, read literally, the decomposition recalled in the question does
  not exist for every `a ∈ A`: if `a` has infinitely many positive eigenvalues and a nonzero
  kernel, a decreasing sequence cannot list the eigenvalue `0` before the positive ones. With
  the form used here the spectral theorem does give an eigenvalue sequence for every `a ∈ A`
  when `H` is infinite-dimensional, so `main` is about all of `A`.
* The sequences are infinite, as in the question, so the hypothesis of `main` can only be met
  when `H` is infinite-dimensional.

Not stated here: item 2 (a measurable choice of the eigenvectors) and the version of both items
for the kernels `k_z`.
-/

namespace OMA.S_mo_436240

open scoped InnerProductSpace MeasureTheory

universe u

/-- The class `A` of the question: the positive, compact linear operators on `H`. -/
def posCompact (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Set (H →L[ℝ] H) :=
  {a | IsCompactOperator a ∧ a.IsPositive}

/-- `IsEigenSeq a l`: the sequence `l 0 ≥ l 1 ≥ ⋯ ≥ 0` lists the eigenvalues of `a` in
decreasing order with multiplicity. There is an orthonormal sequence `φ` with
`a (φ k) = l k • φ k` for all `k`, and `a` vanishes on the vectors orthogonal to all `φ k`. -/
def IsEigenSeq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : H →L[ℝ] H) (l : ℕ → ℝ) : Prop :=
  Antitone l ∧ (∀ k, 0 ≤ l k) ∧
    ∃ φ : ℕ → H, Orthonormal ℝ φ ∧ (∀ k, a (φ k) = l k • φ k) ∧
      ∀ x : H, (∀ k, ⟪φ k, x⟫_ℝ = 0) → a x = 0

/-- If `lam a` is an eigenvalue sequence of `a` for every positive compact operator `a`, then
for every `k` the map `a ↦ lam a k` is Borel measurable on the set of positive compact
operators (with the operator norm topology). -/
theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] (lam : (H →L[ℝ] H) → ℕ → ℝ),
      (∀ a ∈ posCompact H, IsEigenSeq a (lam a)) →
        ∀ k : ℕ, Measurable[borel (posCompact H)] (fun a : posCompact H => lam a.1 k) := by
  sorry

end OMA.S_mo_436240

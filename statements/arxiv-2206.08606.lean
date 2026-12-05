import Mathlib

/-!
# The span of singular tuples of a tensor beyond the boundary format

Sodomaco and Teixeira Turatti, §2 and Conjecture 6.5, https://arxiv.org/abs/2206.08606v2
Credit: @LeoMaglanoc
-/

open scoped BigOperators

namespace OMA.S_arxiv_2206_08606

/-- Tensor coordinates in the product of the standard bases. -/
abbrev Tensor {k : ℕ} (n : Fin k → ℕ) := (∀ i, Fin (n i)) → ℂ

/-- The partial contraction in Definition 2.3 uses the complex bilinear form. -/
def contraction {k : ℕ} {n : Fin k → ℕ} (T : Tensor n)
    (x : ∀ i, Fin (n i) → ℂ) (i : Fin k) (a : Fin (n i)) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : ∀ b, Fin (n b) => j i = a),
    T j * ∏ b ∈ Finset.univ.erase i, x b (j b)

/-- Each factor vector is nonzero and every row-pair in (2.2) has rank at most one. -/
def IsSingularTuple {k : ℕ} {n : Fin k → ℕ} (T : Tensor n)
    (x : ∀ i, Fin (n i) → ℂ) : Prop :=
  (∀ i, x i ≠ 0) ∧
    ∀ i (a b : Fin (n i)), contraction T x i a * x i b = contraction T x i b * x i a

/-- The span of the affine representatives of `Z_T` gives its projective span. -/
def singularSpan {k : ℕ} {n : Fin k → ℕ} (T : Tensor n) : Submodule ℂ (Tensor n) :=
  Submodule.span ℂ {U | ∃ x : ∀ i, Fin (n i) → ℂ,
    IsSingularTuple T x ∧ U = fun j => ∏ i, x i (j i)}

/-- The property holds on a nonempty Zariski-open subset, represented by a principal open. -/
def HoldsGenerically {k : ℕ} {n : Fin k → ℕ} (P : Tensor n → Prop) : Prop :=
  ∃ p : MvPolynomial (∀ i, Fin (n i)) ℂ,
    p ≠ 0 ∧ ∀ T, MvPolynomial.eval T p ≠ 0 → P T

/-- `m` is a stabilization stage if the generic span dimension is constant from `m`
onward. Vector-space dimension differs from the projective dimension by one. -/
def IsStabilizationStage {k : ℕ} (n : Fin k → ℕ) (m : ℕ) : Prop :=
  ∃ d : ℕ, ∀ q : ℕ, m ≤ q →
    HoldsGenerically (fun T : Tensor (Fin.snoc n q) => Module.finrank ℂ (singularSpan T) = d)

/-- The stabilization conjecture is read as a claim about the first such stage. The
fixed factors are nontrivial (one-dimensional factors can be dropped). Section 2
places this stage strictly between the boundary format and the last concise format. -/
def SpanStabilizesBeyondBoundary : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (n : Fin k → ℕ), (∀ i, 2 ≤ n i) →
    ∃ m : ℕ, IsLeast {q | IsStabilizationStage n q} m ∧
      1 + (∑ i, (n i - 1)) < m ∧ m < ∏ i, n i

/-- The abstract's stabilization conjecture and the generic membership conjecture (6.5). -/
theorem main : SpanStabilizesBeyondBoundary ∧
    (∀ (k : ℕ), 0 < k → ∀ (n : Fin k → ℕ), (∀ i, 0 < n i) →
      HoldsGenerically (fun T : Tensor n => T ∈ singularSpan T)) := by
  sorry

end OMA.S_arxiv_2206_08606

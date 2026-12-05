import Mathlib

/-!
# Distributions as derivatives (MathOverflow 253004)

Source: https://mathoverflow.net/questions/253004

Question (quoted):
> Distributions can be viewed as derivatives of continuous functions, see Rudin's book on
> Functional Analysis. This representation has several drawbacks: one cannot read off the
> order of a distribution, nor the support, the representation is not unique.
> More generally, one can say that every distribution (also on manifolds and vector bundles
> thereon) can be written as a sum of derivatives of Radon measures.
> My question is: can this representation be made unique, by, say, insisting that each summand
> be of minimal order? In that case, can one read off the support as being equal to the support
> of the involved measures? Likewise for the order as being the maximal order of derivation?

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Reading choices (the model):
* We work on the real line `ℝ` (the simplest case of the question), with our own small
  definitions rather than Mathlib's distribution library.
* Test functions are `φ : ℝ → ℝ` that are `C^∞` (smoothness `(⊤ : ℕ∞)`, not analytic) and
  have compact support.
* A signed Radon measure is a difference `pos - neg` of two locally finite (Radon) measures;
  it pairs with a function `f` by `∫ f ∂pos - ∫ f ∂neg`.
* A representation of order `n` is a family `k ↦ (pos k, neg k)` for `k ≤ n`
  (entries with `k > n` are ignored), standing for the distribution `u = Σ_{k ≤ n} D^k μ_k`
  with `μ_k = pos k - neg k`. Distributional derivatives act by
  `⟨D^k μ, φ⟩ = (-1)^k ⟨μ, φ^{(k)}⟩`.
* Two representations represent the same distribution if they agree on all test functions;
  two signed measures are identified if they agree as functionals on test functions.
* The asker's normalization 'each summand of minimal order' is read in both natural ways,
  and both are imposed at once (which makes the uniqueness claim as weak as possible):
  (a) the order `n` is minimal among all representations of the same distribution;
  (b) no summand `D^k μ_k` with `1 ≤ k ≤ n` can be rewritten as `D^j ν` for a single signed
  Radon measure `ν` and some `j < k`.
* `main` is the uniqueness claim: under (a) and (b), the measures `μ_k` are determined by `u`.
  The follow-up questions (support and order) are asked 'in that case', i.e. conditionally on
  uniqueness, and are not formalized separately.
-/

open MeasureTheory

namespace OMA.S_mo_253004

/-- Test functions: smooth (`C^∞`) real functions on `ℝ` with compact support. -/
def IsTest (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ

/-- A representation `u = Σ_{k ≤ n} D^k (pos k - neg k)` of a distribution as a finite sum of
derivatives of signed Radon measures (each a difference of two locally finite measures). -/
structure Rep where
  /-- the order of the representation -/
  n : ℕ
  /-- positive parts of the signed measures -/
  pos : ℕ → Measure ℝ
  /-- negative parts of the signed measures -/
  neg : ℕ → Measure ℝ
  pos_lf : ∀ k, IsLocallyFiniteMeasure (pos k)
  neg_lf : ∀ k, IsLocallyFiniteMeasure (neg k)

/-- Pairing of the signed measure `p - q` with a function `f`. -/
noncomputable def pair (p q : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x, f x ∂p - ∫ x, f x ∂q

/-- The distribution represented by `R`, evaluated at `φ`:
`Σ_{k ≤ n} (-1)^k ⟨μ_k, φ^{(k)}⟩`. -/
noncomputable def Rep.act (R : Rep) (φ : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (R.n + 1), (-1 : ℝ) ^ k * pair (R.pos k) (R.neg k) (iteratedDeriv k φ)

/-- Two representations give the same distribution. -/
def SameDist (R R' : Rep) : Prop :=
  ∀ φ, IsTest φ → R.act φ = R'.act φ

/-- Reading (a): the order of `R` is minimal among all representations of the same
distribution. -/
def MinimalOrder (R : Rep) : Prop :=
  ∀ R' : Rep, SameDist R' R → R.n ≤ R'.n

/-- Reading (b): every summand `D^k μ_k` with `1 ≤ k ≤ n` is genuinely of order `k`: it is not
equal (as a distribution) to `D^j ν` for any signed Radon measure `ν = p - q` and `j < k`. -/
def SummandsMinimal (R : Rep) : Prop :=
  ∀ k, 1 ≤ k → k ≤ R.n → ¬ ∃ (j : ℕ) (p q : Measure ℝ), j < k ∧ IsLocallyFiniteMeasure p ∧
    IsLocallyFiniteMeasure q ∧ ∀ φ, IsTest φ →
      (-1 : ℝ) ^ k * pair (R.pos k) (R.neg k) (iteratedDeriv k φ) =
        (-1 : ℝ) ^ j * pair p q (iteratedDeriv j φ)

/-- Two signed measures `p - q` and `p' - q'` agree as functionals on test functions. -/
def SameMeasure (p q p' q' : Measure ℝ) : Prop :=
  ∀ φ, IsTest φ → pair p q φ = pair p' q' φ

/-- Uniqueness claim: two representations of the same distribution, both normalized by
(a) and (b), have the same measures `μ_k` for every `k ≤ n`. -/
theorem main : ∀ R R' : Rep, MinimalOrder R → SummandsMinimal R → MinimalOrder R' →
    SummandsMinimal R' → SameDist R R' →
    ∀ k ≤ R.n, SameMeasure (R.pos k) (R.neg k) (R'.pos k) (R'.neg k) := by
  sorry

end OMA.S_mo_253004

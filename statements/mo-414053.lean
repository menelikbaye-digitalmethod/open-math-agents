import Mathlib

/-!
# Fourier type of asymptotic-ℓ₂ Banach spaces

Source: https://mathoverflow.net/questions/414053
Credit: Sudharsan Rajendiran

A complex Banach space `X` has Fourier type `p ∈ [1, 2]` if the vector-valued Fourier transform
`f̂(s) = ∫ e^(-ist) f(t) dt` is bounded from `L_p(ℝ, X)` to `L_p'(ℝ, X)`, `p'` the Hölder conjugate
of `p`. The space `X` is asymptotic-`ℓ₂` with respect to a normalized basis `(b_k)` if there are
`C₁, C₂ > 0` such that for all `n` and all block sequences `x₁, …, x_n` of `(b_k)` with
`min supp(x₁) ≥ n`,
`C₁ (∑ ‖x_j‖²)^(1/2) ≤ ‖∑ x_j‖ ≤ C₂ (∑ ‖x_j‖²)^(1/2)`.
The asker asks whether such an `X` must have Fourier type `p` for some `p ∈ (1, 2)`, and says
they suspect the answer is no. We state this suspected negative answer: some complex Banach
space that is asymptotic-`ℓ₂` with respect to a normalized (Schauder) basis has Fourier type `p`
for no `p ∈ (1, 2)`.

Formalization conventions:
* A normalized basis is a sequence `b : ℕ → X` with `‖b k‖ = 1` such that every `x` has a unique
  coefficient sequence `a` with `∑_{k < N} a k • b k → x` (a Schauder basis, possibly conditional).
* A block sequence starting at index `≥ n` is given by a monotone `m : ℕ → ℕ` with `n ≤ m 0`
  and scalars `c`, with `x_j = ∑_{m j ≤ k < m (j+1)} c k • b k` (zero blocks are harmless).
* Fourier type `p` is stated on the dense subspace `L_1 ∩ L_p`: there is a constant `C` with
  `‖f̂‖_{p'} ≤ C ‖f‖_p` for all integrable `f` in `L_p`.
-/

namespace OMA.S_mo_414053

/-- `b` is a normalized Schauder basis of `X`. -/
def IsNormalizedBasis {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (b : ℕ → X) :
    Prop :=
  (∀ k, ‖b k‖ = 1) ∧
    ∀ x : X, ∃! a : ℕ → ℂ,
      Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, a k • b k) Filter.atTop (nhds x)

/-- The `j`-th block `∑_{m j ≤ k < m (j+1)} c k • b k`. -/
def block {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (b : ℕ → X) (m : ℕ → ℕ)
    (c : ℕ → ℂ) (j : ℕ) : X :=
  ∑ k ∈ Finset.Ico (m j) (m (j + 1)), c k • b k

/-- `X` is asymptotic-`ℓ₂` with respect to `b`. -/
def IsAsymptoticL2 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (b : ℕ → X) : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (n : ℕ) (m : ℕ → ℕ) (c : ℕ → ℂ), Monotone m → n ≤ m 0 →
      C₁ * Real.sqrt (∑ j ∈ Finset.range n, ‖block b m c j‖ ^ 2) ≤
          ‖∑ j ∈ Finset.range n, block b m c j‖ ∧
        ‖∑ j ∈ Finset.range n, block b m c j‖ ≤
          C₂ * Real.sqrt (∑ j ∈ Finset.range n, ‖block b m c j‖ ^ 2)

/-- The vector-valued Fourier transform `f̂(s) = ∫ e^(-ist) f(t) dt`. -/
noncomputable def fourierT {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℝ → X) (s : ℝ) : X :=
  ∫ t : ℝ, Complex.exp (-((s : ℂ) * (t : ℂ)) * Complex.I) • f t

/-- `X` has Fourier type `p`. -/
def HasFourierType (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (p : ℝ) : Prop :=
  ∃ C : NNReal, ∀ f : ℝ → X, MeasureTheory.Integrable f →
    MeasureTheory.MemLp f (ENNReal.ofReal p) →
      MeasureTheory.eLpNorm (fourierT f) (ENNReal.ofReal (p / (p - 1))) MeasureTheory.volume ≤
        (C : ENNReal) * MeasureTheory.eLpNorm f (ENNReal.ofReal p) MeasureTheory.volume

theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X), CompleteSpace X ∧
      ∃ b : ℕ → X, IsNormalizedBasis b ∧ IsAsymptoticL2 b ∧
        ∀ p : ℝ, 1 < p → p < 2 → ¬ HasFourierType X p := by
  sorry

end OMA.S_mo_414053

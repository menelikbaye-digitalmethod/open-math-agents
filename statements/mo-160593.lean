import Mathlib

/-!
# concentration of random matrices involving normal random variables

Source: https://mathoverflow.net/questions/160593 (mohi, 17 March 2014)
Credit: @sobrien032

Question (MathOverflow 160593).
> Now let $\mathbf{A}_r$ for $r=1,2,\ldots,m$ be i.i.d. samples from $\mathbf{A}$.
> I'm interested in showing that
> \begin{align*}
> \|\frac{1}{m}\sum_{r=1}^m\mathbf{A}_r-\mathbb{E}[\mathbf{A}]\|\le \delta
> \end{align*}
> with high probability for a small constant $\delta$ as long as $m\ge c(\delta)n$.
> Here, $\|\cdot\|$ denotes the spectral norm.
> Note that I am interested in establishing the result for $m\ge c(\delta)n$.

`main` states the proposed affirmative concentration claim.

Conventions:
* The source dimension is `n + 1`, so the statement covers every positive dimension. Coordinates
  start at zero and `a 0` is the source's first entry. The sample count `m` is positive.
* Each complex entry has independent real and imaginary parts with Mathlib law
  `gaussianReal 0 (1 / 2)`, where the second parameter is the variance.
  `vectorLaw` takes the product over all entries and `sampleLaw` takes the product over all
  samples. This gives the joint law of the question's i.i.d. sample matrices.
* `sampleMatrix a` is $|a_1|^2 aa^*$, with `star a` taking the conjugate of each entry.
  `meanMatrix` is its entrywise Bochner expectation, equivalent to matrix-valued expectation in
  this finite-dimensional space. The scoped L2 operator norm is the spectral norm.
* For each fixed positive tolerance, high probability means a lower bound tending to one as
  the dimension grows, uniformly over positive sample counts above the stated linear threshold.
  The source gives no rate. Requiring the claim for all positive tolerances expresses the
  small-tolerance regime, since larger tolerances follow by monotonicity.
* The final sentence reporting the asker's existing truncation bound is background. The
  separate multiplier in a comment is outside the posted question quoted above.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Matrix.Norms.L2Operator Topology

namespace OMA.S_mo_160593

noncomputable def realGaussian : Measure ℝ :=
  gaussianReal 0 (1 / 2 : ℝ≥0)

noncomputable def complexGaussian : Measure ℂ :=
  (realGaussian.prod realGaussian).map Complex.equivRealProdCLM.symm

noncomputable def vectorLaw (n : ℕ) : Measure (Fin (n + 1) → ℂ) :=
  Measure.pi fun _ ↦ complexGaussian

noncomputable def sampleLaw (n m : ℕ) : Measure (Fin m → Fin (n + 1) → ℂ) :=
  Measure.pi fun _ ↦ vectorLaw n

noncomputable def sampleMatrix {n : ℕ} (a : Fin (n + 1) → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (‖a 0‖ ^ 2 : ℝ) • Matrix.vecMulVec a (star a)

noncomputable def meanMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j ↦ ∫ a, sampleMatrix a i j ∂vectorLaw n

noncomputable def successProbability (n m : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  sampleLaw n m {a | ‖(m : ℝ)⁻¹ • (∑ r, sampleMatrix (a r)) - meanMatrix n‖ ≤ δ}

theorem main :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∃ p : ℕ → ℝ≥0∞, Tendsto p atTop (𝓝 1) ∧
        ∀ n m : ℕ, 0 < m → c * (n + 1 : ℝ) ≤ m →
          p n ≤ successProbability n m δ := by
  sorry

end OMA.S_mo_160593

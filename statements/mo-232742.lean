import Mathlib

/-!
Source: https://mathoverflow.net/questions/232742
Credit: @joaonevess

The question asks whether
> $\|\frac{1}{m}\sum_{k=1}^m b_k^2\mathbf{a}_k\mathbf{a}_k^*
> -\mathbf{I}\|\le \delta$
> holds with high probability as long as $m\ge c(\delta) n$ with $c(\delta)$
> a constant depending only on $\delta$.

It then specifies the remaining question:
> So really need only the upper tail. Any proof that getting rid of the extra
> log for the upper tail is not possible would also be welcome.

The upper spectral bound on the positive semidefinite sum is written as a
quadratic form inequality on all real vectors. Both dimensions are positive.
The vectors have independent standard Gaussian coordinates and are sampled
independently across rows. The weights have standard normal marginals and
are independent of the vector sample, expressed by a product measure.
High probability means probability tending to one as the dimension tends
to infinity, uniformly above the stated lower bound on sample size.

The posted answer identifies the obstruction from a large weighted
rank-one term. The disproof uses this obstruction at fixed positive aspect
ratio and with $\delta=1/2$. A vector has squared norm at least a fixed
positive fraction of the dimension with probability bounded below
uniformly in dimension. Its independent scalar weight can exceed any fixed
cutoff with positive probability. A single such term forces the upper
bound to fail with probability bounded away from zero.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set

namespace OMA.S_mo_232742

noncomputable def normal : Measure ℝ := gaussianReal 0 1

noncomputable def vectorNormal (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => normal)

abbrev Sample (n m : ℕ) := (Fin m → Fin n → ℝ) × (Fin m → ℝ)

noncomputable def samples (n m : ℕ) (weights : Measure (Fin m → ℝ)) : Measure (Sample n m) :=
  (Measure.pi (fun _ : Fin m => vectorNormal n)).prod weights

def upperEvent (n m : ℕ) (δ : ℝ) : Set (Sample n m) :=
  {s | ∀ v : Fin n → ℝ,
    (∑ k, s.2 k ^ 2 * (∑ i, s.1 k i * v i) ^ 2) ≤
      (m : ℝ) * (1 + δ) * ∑ i, v i ^ 2}

theorem main :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
        ∀ n m : ℕ, 0 < n → N ≤ n → 0 < m → C * (n : ℝ) ≤ (m : ℝ) →
          ∀ weights : Measure (Fin m → ℝ), IsProbabilityMeasure weights →
            (∀ k, weights.map (Function.eval k) = normal) →
              1 - ε ≤ (samples n m weights).real (upperEvent n m δ) := by
  sorry

end OMA.S_mo_232742

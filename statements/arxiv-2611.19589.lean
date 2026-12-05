import Mathlib

/-!
# On the false discovery rate of one-sided p-values under Gaussian dependence

Source: https://arxiv.org/abs/2611.19589
Credit: @CydeWeys

Asks whether the global null is least favorable for the Benjamini-Hochberg false discovery rate
(FDR) of one-sided p-values under Gaussian dependence after optimizing over correlation matrices:
for every K >= 1 and q in (0, 1), is f_K(q) <= s_K(q)?
(Equivalently, f_K(q) = s_K(q), since the global null is one admissible configuration.)

Conventions from Section 2.1 / Appendix B.1 of arXiv:2611.19589:
- Correlation matrices Sigma of size K x K are positive semidefinite real matrices (allowing
  singular matrices) with unit diagonal Sigma i i = 1.
- Latent vector X ~ N(0, Sigma) on EuclideanSpace R (Fin K), with true-null p-values
  P_i = Phi(X_i) for i in I_0 (m_0 = |I_0| >= 1) and alternative p-values P_i = a_i(X_i)
  for Borel measurable nondecreasing maps a_i : R -> [0, 1].
- BH rejection count R(p) = max { r in {1, ..., K} : p_{(r)} <= r * q / K } (0 if empty),
  equivalently max { r in {0, ..., K} : #{i : p_i <= r * q / K} >= r }. For q > 0 and
  p_i >= 0, when R(p) > 0 we have #{i : p_i <= R(p) * q / K} = R(p), so the rejected set
  is {i : p_i <= R(p) * q / K}.
-/

namespace OMA.S_arxiv_2611_19589

open MeasureTheory ProbabilityTheory Matrix

/-- Standard normal cumulative distribution function Phi(x) = P(Z <= x) for Z ~ N(0, 1). -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Iic x)

/-- A K x K real correlation matrix: positive semidefinite (hence symmetric) with unit diagonal. -/
def IsCorrMatrix {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) : Prop :=
  S.PosSemidef ∧ ∀ i : Fin K, S i i = 1

/-- Number of hypotheses rejected by the Benjamini-Hochberg procedure at nominal level q. -/
noncomputable def bhRejections (K : ℕ) (q : ℝ) (p : Fin K → ℝ) : ℕ :=
  ((Finset.range (K + 1)).filter
    (fun r : ℕ => r ≤ (Finset.univ.filter (fun i : Fin K => p i ≤ (r : ℝ) * q / K)).card)).sup id

/-- False discovery proportion FDP = F / (R v 1) for true-null index set I_0. -/
noncomputable def bhFDP (K : ℕ) (q : ℝ) (I₀ : Finset (Fin K)) (p : Fin K → ℝ) : ℝ :=
  let R := bhRejections K q p
  if R = 0 then 0 else ((I₀.filter (fun i : Fin K => p i ≤ (R : ℝ) * q / K)).card : ℝ) / R

/-- False discovery rate FDR = E[FDP] under centered Gaussian dependence N(0, Sigma). -/
noncomputable def bhFDR (K : ℕ) (q : ℝ) (S : Matrix (Fin K) (Fin K) ℝ)
    (I₀ : Finset (Fin K)) (a : Fin K → ℝ → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin K),
    bhFDP K q I₀ (fun i => if i ∈ I₀ then stdNormalCDF (x i) else a i (x i))
      ∂(multivariateGaussian 0 S)

/-- Global-null Simes rejection probability P_S(R(Phi(X)) > 0). -/
noncomputable def simesProb (K : ℕ) (q : ℝ) (S : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  (multivariateGaussian 0 S).real
    {x : EuclideanSpace ℝ (Fin K) | 0 < bhRejections K q (fun i => stdNormalCDF (x i))}

/-- Global-null least-favorability question: for every K >= 1 and q in (0, 1), does every
admissible mixed-null Gaussian configuration have FDR at most the global-null supremum s_K(q)? -/
theorem main : ∀ (K : ℕ) (q : ℝ), 1 ≤ K → 0 < q → q < 1 →
    ∀ (S : Matrix (Fin K) (Fin K) ℝ) (I₀ : Finset (Fin K)) (a : Fin K → ℝ → ℝ),
      IsCorrMatrix S → I₀.Nonempty →
      (∀ i, Measurable (a i) ∧ Monotone (a i) ∧ ∀ x, a i x ∈ Set.Icc (0 : ℝ) 1) →
      bhFDR K q S I₀ a ≤
        sSup {p : ℝ | ∃ S' : Matrix (Fin K) (Fin K) ℝ, IsCorrMatrix S' ∧ p = simesProb K q S'} := by
  sorry

end OMA.S_arxiv_2611_19589

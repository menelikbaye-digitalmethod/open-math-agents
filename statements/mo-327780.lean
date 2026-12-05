import Mathlib

/-!
# Optimisation under constraint of Wasserstein distance

Source: https://mathoverflow.net/questions/327780

Question (quoted): "Let $\mathcal P_n = \{P \in \mathbb R^n_{\geq 0}: P^T \mathbb I = 1 \}$, where
$\mathbb I = (1,...,1)^T \in \mathbb R^n$ and $f: \mathcal P_n \to \mathbb R$ a convex and
differentiable function (or it can be as smooth as you like). Given $Q \in \mathcal P_n$ and the
parameter $c > 0$, I'm interested in the following problem:
$\min_{P \in \mathcal P_n} f(P)$ s.t. $W_p(P,Q) \leq c$.
Here I consider the following discrete transport:
$W_p(P,Q) = \min_{\pi \in \Pi(P,Q)} \langle D,\pi \rangle$ where
$\Pi(P,Q) = \{ \pi \in \mathbb R^{n \times n}_{\geq 0}: \pi \mathbb I = P, \pi^T \mathbb I = Q \}$,
$D \in \mathbb R^{n \times n}_{\geq 0}$ with $D_{ij} = |i-j|^p$, for $p \in [1, \infty]$.
I have $3$ questions: [...] If, instead, we use the discrete regularised transport:
$W_p^{\epsilon}(P,Q) = \min_{\pi \in \Pi(P,Q)} \langle D,\pi \rangle - \epsilon H(\pi)$
where $H(\pi) = - \sum_{i,j} \pi_{ij} (\ln(\pi_{ij} - 1))$ and $\epsilon > 0$. Regarding this
regularised optimisation problem, [...] If $\epsilon \to 0$, does its optimal solution converge
to that of the original problem?"

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Model and reading choices:
* Only the third question's convergence part is a precise mathematical statement; the questions
  about efficient numerical methods and relative numerical difficulty are not formalized.
* Points of `ℝⁿ` are `Fin n → ℝ`, transport plans are `Fin n → Fin n → ℝ`; indices run over
  `0, …, n-1` (a shift, which does not change `|i - j|`). We assume `n ≥ 1` and a real `p ≥ 1`;
  the case `p = ∞` of the asker's range `[1, ∞]` is not modelled.
* `W p P Q` is the asker's `W_p` exactly as written (the linear-programming value, with no
  `p`-th root), taken as an `sInf` over the coupling set `Π(P,Q)`; similarly `Wreg`.
* The asker's entropy `H(π) = -∑ π_ij (ln(π_ij - 1))` is read as the standard
  `H(π) = -∑ π_ij (ln π_ij - 1)` (the misplaced parenthesis is a typo: `ln(π_ij - 1)` is undefined
  for `π_ij < 1`), so `-εH(π) = ε ∑ π_ij (log π_ij - 1)`. With Mathlib's `Real.log 0 = 0` the term
  is `0` at `π_ij = 0`, matching the usual convention `0 log 0 = 0`.
* `f` is assumed convex and continuous on the simplex (continuity is weaker than the asker's
  differentiability, so the claim stated is at least as strong as the asker's).
* "Its optimal solution converges to that of the original problem" is stated as: (a) for every
  `ε > 0` the regularised problem has a minimiser; (b) the regularised optimal value tends to the
  original optimal value as `ε → 0⁺`; (c) for ANY choice of regularised minimisers `Pε ε`, the
  distance from `Pε ε` to the set of minimisers of the original problem tends to `0`, and when
  the original minimiser `P*` is unique, `Pε ε → P*`.
-/

open Filter Topology

namespace OMA.S_mo_327780

/-- The probability simplex `𝒫ₙ`. -/
def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {P | (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1}

/-- The coupling set `Π(P,Q)`: nonnegative matrices with row sums `P` and column sums `Q`. -/
def couplings {n : ℕ} (P Q : Fin n → ℝ) : Set (Fin n → Fin n → ℝ) :=
  {π | (∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j, π i j = P i) ∧ ∀ j, ∑ i, π i j = Q j}

/-- The cost matrix `D_ij = |i - j|^p`. -/
noncomputable def cost {n : ℕ} (p : ℝ) (i j : Fin n) : ℝ :=
  |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ^ p

/-- The discrete transport value `W_p(P,Q) = min_{π ∈ Π(P,Q)} ⟨D, π⟩`. -/
noncomputable def W {n : ℕ} (p : ℝ) (P Q : Fin n → ℝ) : ℝ :=
  sInf ((fun π => ∑ i, ∑ j, cost p i j * π i j) '' couplings P Q)

/-- The entropically regularised value `W_p^ε(P,Q) = min_{π ∈ Π(P,Q)} ⟨D, π⟩ - ε H(π)` with
`H(π) = -∑ π_ij (log π_ij - 1)`. -/
noncomputable def Wreg {n : ℕ} (p ε : ℝ) (P Q : Fin n → ℝ) : ℝ :=
  sInf ((fun π => ∑ i, ∑ j, (cost p i j * π i j + ε * (π i j * (Real.log (π i j) - 1))))
    '' couplings P Q)

/-- The feasible set of the original problem: `P ∈ 𝒫ₙ` with `W_p(P,Q) ≤ c`. -/
noncomputable def feasible {n : ℕ} (p c : ℝ) (Q : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {P | P ∈ simplex n ∧ W p P Q ≤ c}

/-- The feasible set of the regularised problem: `P ∈ 𝒫ₙ` with `W_p^ε(P,Q) ≤ c`. -/
noncomputable def feasibleReg {n : ℕ} (p ε c : ℝ) (Q : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {P | P ∈ simplex n ∧ Wreg p ε P Q ≤ c}

/-- As `ε → 0⁺`, the entropically regularised problem `min f(P)` s.t. `W_p^ε(P,Q) ≤ c` converges
to the original problem `min f(P)` s.t. `W_p(P,Q) ≤ c`: regularised minimisers exist, the optimal
values converge, and every choice of regularised minimisers approaches the set of original
minimisers (hence converges to the original minimiser when it is unique). -/
theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (p : ℝ), 1 ≤ p → ∀ (c : ℝ), 0 < c →
    ∀ (Q : Fin n → ℝ), Q ∈ simplex n → ∀ (f : (Fin n → ℝ) → ℝ),
    ConvexOn ℝ (simplex n) f → ContinuousOn f (simplex n) →
    (∀ ε : ℝ, 0 < ε → ∃ P ∈ feasibleReg p ε c Q, IsMinOn f (feasibleReg p ε c Q) P) ∧
    Tendsto (fun ε => sInf (f '' feasibleReg p ε c Q)) (𝓝[>] 0)
      (𝓝 (sInf (f '' feasible p c Q))) ∧
    ∀ Pε : ℝ → (Fin n → ℝ),
      (∀ ε : ℝ, 0 < ε → Pε ε ∈ feasibleReg p ε c Q ∧ IsMinOn f (feasibleReg p ε c Q) (Pε ε)) →
      Tendsto (fun ε => Metric.infDist (Pε ε)
          {P | P ∈ feasible p c Q ∧ IsMinOn f (feasible p c Q) P}) (𝓝[>] 0) (𝓝 0) ∧
      ∀ Pstar : Fin n → ℝ, {P | P ∈ feasible p c Q ∧ IsMinOn f (feasible p c Q) P} = {Pstar} →
        Tendsto Pε (𝓝[>] 0) (𝓝 Pstar) := by
  sorry

end OMA.S_mo_327780

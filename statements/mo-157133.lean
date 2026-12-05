import Mathlib

/-!
# MathOverflow 157133: Skorohod theorem (weak convergence) on a discrete setting

Source: https://mathoverflow.net/questions/157133
Credit: @YevhenDiachenko0

Setting of the post: Ω = ℝ_+^N with coordinates S_1, ..., S_N (here `Fin N → ℝ≥0`, S_k is the
coordinate with index k-1, so S_N is index N-1); U_n = {k/n : k ∈ ℕ}, Ω_n = (U_n)^N; D_n is the set
of probability measures supported on Ω_n with E_Q[‖S‖^p] < ∞ (‖ω‖ = max_i ω_i); p > 2;
H = continuous g : ℝ_+ → ℝ with |g(x)| ≤ C(1 + x^p). Known facts: Q_n ∈ D_n (n ≥ 1) converge weakly
to Q̃ (convergence in the topology of `ProbabilityMeasure`, i.e. against bounded continuous
functions), lim_{A→∞} sup_n E_{Q_n}[S_k 1_{S_k > A}] = 0 for k = 1, ..., N-1 (stated with ε, A₀),
and sup_n E_{Q_n}[S_N^p] < ∞. The asker asks why these facts give
E_{Q̃}[g(S_N)] = lim_n E_{Q_n}[g(S_N)] for g ∈ H (no integrability is available after Skorohod).
The statement is that this conclusion follows from the stated facts.
-/

namespace OMA.S_mo_157133
open MeasureTheory Filter Topology NNReal

/-- The grid `U_n = {k/n : k = 0, 1, 2, ...}` inside `ℝ_+`. -/
def gridU (n : ℕ) : Set ℝ≥0 := {x | ∃ k : ℕ, x = (k : ℝ≥0) / n}

theorem main :
    ∀ (N : ℕ) (hN : 1 ≤ N) (p : ℝ), 2 < p →
    ∀ (Q : ℕ → ProbabilityMeasure (Fin N → ℝ≥0)) (Qt : ProbabilityMeasure (Fin N → ℝ≥0)),
      (∀ n, 1 ≤ n →
        (∀ᵐ ω ∂(Q n : Measure (Fin N → ℝ≥0)), ∀ i, ω i ∈ gridU n) ∧
        Integrable (fun ω : Fin N → ℝ≥0 => ((Finset.univ.sup ω : ℝ≥0) : ℝ) ^ p)
          (Q n : Measure (Fin N → ℝ≥0))) →
      Tendsto Q atTop (𝓝 Qt) →
      (∀ k : Fin N, k.val + 1 < N → ∀ ε > 0, ∃ A₀ : ℝ, ∀ A ≥ A₀, ∀ n, 1 ≤ n →
        ∫ ω, (if A < (ω k : ℝ) then (ω k : ℝ) else 0) ∂(Q n : Measure (Fin N → ℝ≥0)) ≤ ε) →
      (∃ M : ℝ, ∀ n, 1 ≤ n →
        ∫ ω, ((ω ⟨N - 1, by omega⟩ : ℝ≥0) : ℝ) ^ p ∂(Q n : Measure (Fin N → ℝ≥0)) ≤ M) →
      ∀ g : ℝ≥0 → ℝ, Continuous g → (∃ C : ℝ, ∀ x : ℝ≥0, |g x| ≤ C * (1 + (x : ℝ) ^ p)) →
        Tendsto (fun n => ∫ ω, g (ω ⟨N - 1, by omega⟩) ∂(Q n : Measure (Fin N → ℝ≥0))) atTop
          (𝓝 (∫ ω, g (ω ⟨N - 1, by omega⟩) ∂(Qt : Measure (Fin N → ℝ≥0)))) := by
  sorry

end OMA.S_mo_157133

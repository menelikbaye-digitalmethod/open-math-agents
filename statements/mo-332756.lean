import Mathlib

/-!
# Infinite-horizon concentration bound for Hilbert-space martingales

Let $(f_n)_{n \in \mathbb{N}}$ be a martingale taking values in a real Hilbert space $H$
(in particular $\mathbb{R}^d$) with $f_0 = 0$ a.s. and bounded increments
$\|f_{n+1} - f_n\| \le L$ a.s. ($L > 0$).

A union bound over Pinelis's Azuma–Hoeffding inequality for $n \ge N$ introduces a divergent
$O(L^2)$ prefactor $\sum_{n=N}^\infty e^{-n/(2L^2)}$. Using Pinelis's $\cosh$ supermartingale
$M_n = \cosh(\lambda \|f_n\|) e^{-\lambda^2 L^2 n / 2}$ together with Ville's maximal
inequality eliminates the union-bound prefactor completely with no loss in the exponent.

Formalized here (for every $N \ge 1$ and $\varepsilon > 0$):
1. Sharp infinite-horizon tail bound:
   $$\mathbb{P}\!\left(\exists n \ge N,\; \frac{\|f_n\|}{n} \ge \varepsilon\right)
     \le 2 \exp\!\left(-\frac{N \varepsilon^2}{2 L^2}\right).$$
2. Infinite-horizon survival bound:
   $$\mathbb{P}\!\left(\forall n \ge N,\; \frac{\|f_n\|}{n} < \varepsilon\right)
     \ge 1 - 2 \exp\!\left(-\frac{N \varepsilon^2}{2 L^2}\right).$$
3. The normalized $\varepsilon = 1$ case from the question:
   $$\mathbb{P}\!\left(\forall n \ge N,\; \frac{\|f_n\|}{n} \le 1\right)
     \ge 1 - 2 \exp\!\left(-\frac{N}{2 L^2}\right).$$
4. Finite-horizon Pinelis maximal bound:
   $$\mathbb{P}\!\left(\exists n \le N,\; \|f_n\| \ge \varepsilon\right)
     \le 2 \exp\!\left(-\frac{\varepsilon^2}{2 N L^2}\right).$$

Source: https://mathoverflow.net/questions/332756
-/

open MeasureTheory

namespace OMA.S_mo_332756

theorem main :
    ∀ (Ω H : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (ℱ : Filtration ℕ mΩ) (f : ℕ → Ω → H) (L : ℝ),
      0 < L →
      Martingale f ℱ μ →
      (∀ᵐ ω ∂μ, f 0 ω = 0) →
      (∀ n : ℕ, ∀ᵐ ω ∂μ, ‖f (n + 1) ω - f n ω‖ ≤ L) →
      ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε →
        (μ {ω | ∃ n ≥ N, ε ≤ ‖f n ω‖ / (n : ℝ)} ≤
          ENNReal.ofReal (2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * L ^ 2)))) ∧
        (ENNReal.ofReal (1 - 2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * L ^ 2))) ≤
          μ {ω | ∀ n ≥ N, ‖f n ω‖ / (n : ℝ) < ε}) ∧
        (ENNReal.ofReal (1 - 2 * Real.exp (-(N : ℝ) / (2 * L ^ 2))) ≤
          μ {ω | ∀ n ≥ N, ‖f n ω‖ / (n : ℝ) ≤ 1}) ∧
        (μ {ω | ∃ n ≤ N, ε ≤ ‖f n ω‖} ≤
          ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * (N : ℝ) * L ^ 2)))) := by
  sorry

end OMA.S_mo_332756

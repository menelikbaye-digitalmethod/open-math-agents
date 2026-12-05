import Mathlib

/-!
# Zeros of polynomials in derivatives of Selberg-class functions

Source: https://mathoverflow.net/questions/506508
Credit: @romechenko

This proposes a Selberg-class extension of the zero-counting and
zero-density results of Dong–Wattanawanichkul–Zaharescu
(https://arxiv.org/abs/2512.22451). A unique monomial of largest
gamma-weighted degree is a sufficient condition to consider for
avoiding cancellation at the left boundary. The density conclusion
retains the critical-line second-moment hypothesis.
-/

open MeasureTheory

namespace OMA.S_mo_506508

structure SelbergData where
  L : ℂ → ℂ
  a : ℕ → ℂ
  Q : ℝ
  gammaCount : ℕ
  lambda : Fin gammaCount → ℝ
  shift : Fin gammaCount → ℂ
  rootNumber : ℂ

noncomputable def completed (D : SelbergData) (s : ℂ) : ℂ :=
  (D.Q : ℂ) ^ s * (∏ i, Complex.Gamma ((D.lambda i : ℂ) * s + D.shift i)) * D.L s

def IsSelberg (D : SelbergData) : Prop :=
  D.a 1 = 1 ∧ 0 < D.Q ∧ ‖D.rootNumber‖ = 1 ∧
    (∀ i, 0 < D.lambda i ∧ 0 ≤ (D.shift i).re) ∧
    (∀ s : ℂ, 1 < s.re → LSeriesSummable D.a s ∧ D.L s = LSeries D.a s) ∧
    (∃ (m : ℕ) (G : ℂ → ℂ), Differentiable ℂ G ∧
      (∀ s : ℂ, s ≠ 1 → G s = (s - 1) ^ m * D.L s) ∧
      ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ s : ℂ, ‖G s‖ ≤ C * Real.exp (‖s‖ ^ A)) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 →
      completed D s = D.rootNumber * starRingEnd ℂ (completed D (1 - starRingEnd ℂ s))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ‖D.a n‖ ≤ C * (n : ℝ) ^ ε) ∧
    (∃ (b : ℕ → ℂ) (θ C : ℝ), θ < 1 / 2 ∧ 0 < C ∧
      (∀ n : ℕ, ¬IsPrimePow n → b n = 0) ∧
      (∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ θ) ∧
      ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ D.L s = Complex.exp (LSeries b s))

noncomputable def degree (D : SelbergData) : ℝ :=
  2 * ∑ i, D.lambda i

noncomputable def logConductor (D : SelbergData) : ℝ :=
  degree D * Real.log (2 * Real.pi) + 2 * Real.log D.Q +
    2 * ∑ i, D.lambda i * Real.log (D.lambda i)

def SecondMoment (L : ℂ → ℂ) : Prop :=
  ∃ η C T₀ : ℝ, 0 < η ∧ 0 < C ∧ 2 ≤ T₀ ∧
    ∀ T : ℝ, T₀ ≤ T →
      (∫ t in T..(2 * T), ‖L ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        C * T * (Real.log T) ^ η

noncomputable def countZeros (F : ℂ → ℂ) (region : Set ℂ) : ℕ := by
  classical
  exact ∑ᶠ z : ℂ, if z ∈ region ∧ F z = 0 then analyticOrderNatAt F z else 0

theorem main :
    ∀ (u v k : ℕ) (D : Fin u → SelbergData) (c : Fin v → ℂ)
      (e : Fin v → Fin u → Fin (k + 1) → ℕ) (j₀ : Fin v),
      (∀ i, IsSelberg (D i)) → (∀ j, c j ≠ 0) →
      let rank : Fin v → ℝ := fun j => ∑ i, degree (D i) * (∑ l, (e j i l : ℝ))
      let F : ℂ → ℂ := fun s =>
        ∑ j, c j * ∏ i, ∏ l : Fin (k + 1), (iteratedDeriv l.val (D i).L s) ^ e j i l
      0 < rank j₀ → (∀ j, j ≠ j₀ → rank j < rank j₀) →
      ∀ (a : ℕ → ℂ) (n₀ : ℕ), 1 ≤ n₀ → a n₀ ≠ 0 →
        (∀ n : ℕ, 1 ≤ n → n < n₀ → a n = 0) →
        (∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ F s = LSeries a s) →
        let γ := ∑ i, logConductor (D i) * (∑ l, (e j₀ i l : ℝ))
        let α₁ := rank j₀ / (2 * Real.pi)
        let α₂ := (γ - rank j₀ * Real.log (2 * Real.pi * Real.exp 1) - Real.log n₀) /
          (2 * Real.pi)
        ∃ A B H C : ℝ, A < 0 ∧ 1 < B ∧ 2 ≤ H ∧ 0 < C ∧
          (∀ z : ℂ, H < z.im → F z = 0 → A < z.re ∧ z.re < B) ∧
          (∀ T : ℝ, H ≤ T →
            |(countZeros F {z | A < z.re ∧ z.re < B ∧ H < z.im ∧ z.im < T} : ℝ) -
              (α₁ * T * Real.log T + α₂ * T)| ≤ C * Real.log T) ∧
          ((∀ i, SecondMoment (D i).L) →
            ∃ C' T₀ : ℝ, 0 < C' ∧ H ≤ T₀ ∧
              ∀ T δ : ℝ, T₀ ≤ T → 0 < δ →
                (countZeros F {z | T < z.im ∧ z.im < 2 * T ∧
                  δ < |z.re - 1 / 2|} : ℝ) ≤ C' * T * Real.log (Real.log T) / δ) := by
  sorry

end OMA.S_mo_506508

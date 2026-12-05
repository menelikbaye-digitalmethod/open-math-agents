import Mathlib

/-!
# Control of the Laplacian

Source: https://mathoverflow.net/questions/132087

Given `W ∈ H¹(Ω)` and a sequence `W_n ∈ C_c^∞(Ω)` converging to `W` in `H¹(Ω)`
on a smooth bounded open domain `Ω`, can `‖Δ W_n‖_{L²(Ω)}` be bounded solely in
terms of the `H¹`-norm (or seminorm) of `W` and the `H¹` convergence rate
`‖W_n - W‖_{H¹(Ω)}`?

The answer is no, even on the smooth bounded open interval `Ω = (0, 1) ⊆ ℝ` and
for smooth compactly supported targets `W ∈ C_c^∞(0, 1)`. We formalize both:
1. For every `W ∈ C_c^∞(0, 1)`, every positive `H¹` error schedule `ε : ℕ → ℝ`,
   and every prescribed lower threshold `B : ℕ → ℝ`, there exists a sequence
   `W_n ∈ C_c^∞(0, 1)` with `‖W_n - W‖_{H¹(0,1)}² ≤ (ε n)²` and
   `B n < ‖W_n''‖_{L²(0,1)}²` for all `n`.
2. Consequently, no bound `Φ(‖W‖_{H¹}², ‖W'‖_{L²}², ε, n)` can uniformly control
   `‖Δ W_n‖_{L²(0,1)}²` even among sequences converging to `W` in `H¹(0, 1)`.
-/

namespace OMA.S_mo_132087

/-- Smooth functions with compact support contained in the open interval `(0, 1)`. -/
def IsSmoothCompactSupport (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ tsupport f ⊆ Set.Ioo (0 : ℝ) 1

/-- Squared `L²` norm on `(0, 1)` with respect to Lebesgue measure. -/
noncomputable def l2Sq (f : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, (f x) ^ 2

/-- Squared `H¹` norm on `(0, 1)`. -/
noncomputable def h1Sq (f : ℝ → ℝ) : ℝ :=
  l2Sq f + l2Sq (deriv f)

theorem main :
    (∀ (W : ℝ → ℝ), IsSmoothCompactSupport W →
      ∀ (ε : ℕ → ℝ), (∀ n : ℕ, 0 < ε n) →
      ∀ (B : ℕ → ℝ),
        ∃ (Wn : ℕ → ℝ → ℝ), ∀ n : ℕ,
          IsSmoothCompactSupport (Wn n) ∧
          h1Sq (fun x => Wn n x - W x) ≤ (ε n) ^ 2 ∧
          B n < l2Sq (iteratedDeriv 2 (Wn n))) ∧
    (¬ ∃ (Φ : ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ),
      ∀ (W : ℝ → ℝ), IsSmoothCompactSupport W →
        ∀ (ε : ℕ → ℝ), (∀ n : ℕ, 0 < ε n) →
          Filter.Tendsto ε Filter.atTop (nhds 0) →
        ∀ (Wn : ℕ → ℝ → ℝ),
          (∀ n : ℕ, IsSmoothCompactSupport (Wn n)) →
          (∀ n : ℕ, h1Sq (fun x => Wn n x - W x) ≤ (ε n) ^ 2) →
          ∀ n : ℕ, l2Sq (iteratedDeriv 2 (Wn n)) ≤ Φ (h1Sq W) (l2Sq (deriv W)) ε n) := by
  sorry

end OMA.S_mo_132087

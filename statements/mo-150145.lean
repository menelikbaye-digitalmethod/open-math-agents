import Mathlib
/-! # Non-linear state-space model system stability using Lyapunov?
https://mathoverflow.net/questions/150145

Local quadratic Lyapunov test. The second form is the quadratic form of
`A(y)ᵀ M + M A(y)`, written as two bilinear pairings.
-/
namespace OMA.S_mo_150145
abbrev State (n : ℕ) := Fin n → ℝ
def B {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y : State n) : ℝ := ∑ i, ∑ j, x i * M i j * y j

theorem main : ∀ (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ)
    (A : State n → Matrix (Fin n) (Fin n) ℝ) (R : ℝ), 0 < R → M.IsSymm →
    (∀ x ≠ 0, 0 < B M x x) →
    (∀ y : State n, ‖y‖ < R → ∀ x ≠ 0,
      B M ((A y).mulVec x) x + B M x ((A y).mulVec x) < 0) →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (T : ℝ) (x : ℝ → State n),
      0 ≤ T → ContinuousOn x (Set.Icc 0 T) →
      (∀ t ∈ Set.Ioo 0 T, ∀ i, HasDerivAt (fun s => x s i) ((A (x t)).mulVec (x t) i) t) →
      ‖x 0‖ < δ → ‖x T‖ < ε := by sorry
end OMA.S_mo_150145

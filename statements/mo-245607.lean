import Mathlib

/-! # The function space defined by deep neural nets
https://mathoverflow.net/questions/245607

A family of scalar-input square-activation feedforward architectures. At level zero
there is an affine readout of the input. At each further level three disjoint copies
feed a fully connected layer of four squaring units and an affine readout.
-/
namespace OMA.S_mo_245607

inductive Weights : ℕ → Type where
  | base (a b : ℝ) : Weights 0
  | layer {n : ℕ} (sub : Fin 3 → Weights n) (w : Fin 4 → Fin 3 → ℝ)
      (b c : Fin 4 → ℝ) (d : ℝ) : Weights (n+1)

noncomputable def output : {n : ℕ} → Weights n → ℝ → ℝ
  | _, .base a b, x => a*x+b
  | _, .layer sub w b c d, x => d + ∑ i, c i * (b i + ∑ j, w i j * output (sub j) x)^2

theorem main : ∀ (n : ℕ) (f : ℝ → ℝ),
    (∃ w : Weights n, output w = f) ↔
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2^n ∧ ∀ x, f x = p.eval x := by sorry

end OMA.S_mo_245607

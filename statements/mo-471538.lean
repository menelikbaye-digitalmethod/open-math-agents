import Mathlib

/-!
# One gradient descent step for a shallow two-input, two-output network

Source: https://mathoverflow.net/questions/471538
Credit: @harryxo

The question asks how one gradient descent step on the stated squared-error loss changes
the network. For each input and each output coordinate, `main` gives the output of the
network at the updated matrix in terms of the original weights and the training samples.
The activation is still applied componentwise to a two-by-two matrix times the input.

Formalization notes:
* The supervised data are finite indexed pairs of two-dimensional real vectors. The loss
  sums the squared coordinate residuals exactly as in the question.
* The coordinate at `(i, j)) of the gradient is the derivative obtained by varying just
  the corresponding entry of the weight matrix. This is the gradient in the usual
  Euclidean coordinates on the four weights.
* The use of the derivative of the activation in the question requires differentiability
  at the preactivations of the training samples. No regularity at new inputs is needed.
* The two signs in the question's partial derivative formula are combined by writing
  each residual as prediction minus target.
-/

open scoped BigOperators

namespace OMA.S_mo_471538

def network (σ : ℝ → ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  σ (∑ j, W i j * x j)

noncomputable def loss {n : ℕ} (σ : ℝ → ℝ) (x y : Fin n → Fin 2 → ℝ)
    (W : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ r, ∑ i, (network σ W (x r) i - y r i) ^ 2

noncomputable def lossGradient {n : ℕ} (σ : ℝ → ℝ) (x y : Fin n → Fin 2 → ℝ)
    (W : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => deriv (fun t : ℝ => loss σ x y (W + t • Matrix.single i j 1)) 0

theorem main : ∀ {n : ℕ} (σ : ℝ → ℝ) (x y : Fin n → Fin 2 → ℝ)
    (W : Matrix (Fin 2) (Fin 2) ℝ) (η : ℝ),
    (∀ r i, DifferentiableAt ℝ σ (∑ j, W i j * x r j)) →
    ∀ z i, network σ (W - η • lossGradient σ x y W) z i =
      σ (∑ j, (W i j - η * ∑ r, 2 * (network σ W (x r) i - y r i) *
        deriv σ (∑ k, W i k * x r k) * x r j) * z j) := by
  sorry

end OMA.S_mo_471538

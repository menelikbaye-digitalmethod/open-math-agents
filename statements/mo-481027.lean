import Mathlib

/-!
# Stability of a nonlinear discrete-time system involving the Lambert W function

Source: https://mathoverflow.net/questions/481027
Credit: @dzako

For a positive coordinate x = exp s, logIncrement η s equals log(ψ(η,x)).
Indeed, writing q = log(x W(exp(η + 1/x + log(1/x)))) in the defining
identity W(z) exp(W(z)) = z gives q + exp(-s)(exp q - 1) = η.
The left side is strictly increasing from -∞ to +∞, so its inverse specifies
the principal-branch value uniquely. This representation needs only real exp.

The source asks for a non-asymptotic upper bound without specifying a rate.
The bound below holds at every positive time. Its constant can depend on the
parameters M, c, g and the Gram matrix G.
-/

namespace OMA.S_mo_481027

open scoped BigOperators RealInnerProductSpace
open Filter Topology

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def logIncrement (η s : ℝ) : ℝ :=
  Function.invFun (fun q : ℝ => q + (Real.exp q - 1) * Real.exp (-s)) η

noncomputable def trajectory {M : ℕ} (c : ℝ) (g : Fin M → ℝ)
    (G : Fin M → Fin M → ℝ) : ℕ → Fin M → ℝ
  | 0 => fun _ => 1
  | t + 1 => fun i =>
    let b := trajectory c g G t
    b i * Real.exp (-(g i / M) *
      ∑ j, G i j * (logIncrement (c * (g j)^2) (Real.log (b j)) / g j))

/-- One plus the infimum cost of nonnegative separating weights. The constraints
are linear and involve only the coordinate scales and the Gram matrix. -/
noncomputable def separatorSize {M : ℕ} (g : Fin M → ℝ) (G : Fin M → Fin M → ℝ) : ℝ :=
  1 + sInf {s : ℝ | ∃ u : Fin M → ℝ, (∀ j, 0 ≤ u j) ∧
    (∀ i, 1 ≤ g i * ∑ j, u j * G i j) ∧ ∑ j, u j = s}

/-- A finite-time bound. Its prefactor is deliberately conservative. -/
noncomputable def prefactor {M : ℕ} (c : ℝ) (g : Fin M → ℝ) (G : Fin M → Fin M → ℝ) : ℝ :=
  let R := separatorSize g G
  let L := 2 * R + c
  let K := M * R^2 * L
  ∑ i, let η := c * (g i)^2
       let B := 2 * K / η
       2 * Real.exp η / η * K + B * Real.exp (L * B)

theorem main :
    ∀ (M d : ℕ), 0 < M → ∀ (c : ℝ), 0 < c →
      ∀ (g a : Fin M → ℝ) (w : Fin M → Space d),
      (∀ i, 0 < g i ∧ g i ≤ 1) → (∀ i, 0 ≤ a i) → (∀ i, ‖w i‖ = 1) →
      (∀ i, 0 < ⟪∑ j, a j • w j, w i⟫) →
      let b := trajectory c g (fun i j => ⟪w i, w j⟫)
      (∀ i, Tendsto (fun t => b t i) atTop (𝓝 0)) ∧
      ∀ t : ℕ, 0 < t → ∑ i, |b t i| ≤
        prefactor c g (fun i j => ⟪w i,w j⟫) / Real.sqrt t := by
  sorry

end OMA.S_mo_481027

import Mathlib
/-! # Link between Yamabe invariant and Yamabe equation
https://mathoverflow.net/questions/341863

Algebraic normalization of the Euler equation quoted in the question. `A` is the admissible class, `E` the energy, `N` the Lᵖ norm and `L` the conformal Laplacian. Only their positive-scaling laws are needed.
-/
namespace OMA.S_mo_341863
open Set
theorem main : ∀ {M : Type*} (A : Set (M → ℝ)) (E N : (M → ℝ) → ℝ)
    (L : (M → ℝ) → M → ℝ) (p : ℝ), 2 < p →
    (∀ f ∈ A, ∀ c : ℝ, 0 < c → c • f ∈ A) →
    (∀ f ∈ A, ∀ c : ℝ, 0 < c → E (c • f) = c^2 * E f) →
    (∀ f ∈ A, ∀ c : ℝ, 0 < c → N (c • f) = c * N f) →
    (∀ f ∈ A, ∀ c : ℝ, 0 < c → L (c • f) = c • L f) →
    ∀ (u : M → ℝ), u ∈ A → (∀ x, 0 < u x) → 0 < N u →
    (∀ f ∈ A, E u / (N u)^2 ≤ E f / (N f)^2) →
    (∀ x, L u x = (E u / (N u)^p) * (u x)^(p-1)) →
    let yam := sInf ((fun f => E f / (N f)^2) '' A)
    let v := (N u)⁻¹ • u
    yam = E u / (N u)^2 ∧ E u / (N u)^p = yam * (N u)^(2-p) ∧
      v ∈ A ∧ N v = 1 ∧ E v / (N v)^2 = yam ∧ ∀ x, L v x = yam * (v x)^(p-1) := by sorry
end OMA.S_mo_341863

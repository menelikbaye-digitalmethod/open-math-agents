import Mathlib

/-!
# Mixing on a path without holding

Source: https://mathoverflow.net/questions/481790

The transition matrix chooses uniformly among the one or two neighboring
vertices. The stationary distribution is proportional to vertex degree.
The total variation distance stays at least one half for a walk started
at an endpoint. At the fixed Euclidean tolerance 9/10, every starting
distribution meets the tolerance after two steps on sufficiently long paths.
These give negative answers to the two proposed asymptotic bounds.
-/

namespace OMA.S_mo_481790

open scoped BigOperators Matrix

def degree (n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 ∨ i.val + 1 = n then 1 else 2

noncomputable def transition (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then (degree n i)⁻¹ else 0

noncomputable def stationary (n : ℕ) (i : Fin n) : ℝ := degree n i / (2 * (n - 1 : ℕ))

def probVec {n : ℕ} (μ : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1

theorem main :
    (∀ (n : ℕ) (hn : 2 ≤ n) (t : ℕ),
      1 ≤ ∑ j, |((transition n)^t) ⟨0, by omega⟩ j - stationary n j|) ∧
    ∀ (n : ℕ), 21 ≤ n → ∀ μ : Fin n → ℝ, probVec μ →
      ∑ j, ((μ ᵥ* (transition n)^2) j - stationary n j)^2 < (9 / 10 : ℝ)^2 := by
  sorry

end OMA.S_mo_481790

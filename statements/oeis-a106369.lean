import Mathlib

/-!
Vaclav Kotesovec's asymptotic for circular Carlitz compositions up to cyclic
rotation. The constant is the reciprocal of the positive Carlitz root.
Source: https://oeis.org/A106369 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a106369

open Filter Topology

noncomputable def circularCarlitz (n : ℕ) : ℕ :=
  Set.ncard {w : List ℕ | w ≠ [] ∧ w.sum = n ∧ (∀ i ∈ w, 0 < i) ∧
    (w.length = 1 ∨ (w ++ w.take 1).IsChain (· ≠ ·)) ∧
    ∀ j : ℕ, w ≤ w.rotate j}

theorem main : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    (∑' j : ℕ, ρ^(j+1)/(1+ρ^(j+1))) = 1 ∧
    Tendsto (fun n : ℕ => (circularCarlitz n : ℝ) * n * ρ^n) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a106369

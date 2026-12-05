import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.OmegaLimit

/-!
# Finite forward ω-limits on the circle

MathOverflow 251196, fourth question.
https://mathoverflow.net/questions/251196

For a continuous circle map, a finite forward ω-limit is a single periodic
orbit. In particular it cannot be a finite union of distinct periodic orbits.
-/

open Filter Function Set

namespace OMA.S_mo_251196

def forwardLimit (f : Circle → Circle) (x : Circle) : Set Circle :=
  omegaLimit atTop (fun n : ℕ ↦ f^[n]) {x}

theorem main : ∀ (f : Circle → Circle), Continuous f → ∀ x : Circle,
    (forwardLimit f x).Finite →
    ∃ (a : Circle) (p : ℕ), 0 < p ∧ f^[p] a = a ∧
      forwardLimit f x = Set.range (fun n : ℕ ↦ f^[n] a) := by
  sorry

end OMA.S_mo_251196

import Mathlib

/-!
# Centralizer dimensions for the rank-two Jordan forms

Nero Budur, Leonardo A. Lerer and Haopeng Wang, *Absolute sets of rigid
local systems*, centralizer dimension calculation in the proof of
Proposition 6.5(1). https://arxiv.org/abs/2104.00168

The three invertible Jordan forms of the rank-two local monodromy have
centralizer dimensions two, four and two, respectively. The dimensions
are those of the full complex matrix centralizer spaces, or equivalently
of their open loci of invertible elements.
-/

namespace OMA.S_arxiv_2104_00168

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

def centralizer (A : Mat₂) : Submodule ℂ Mat₂ :=
  LinearMap.ker (LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A)

theorem main : ∀ (a b : ℂ), a ≠ 0 → b ≠ 0 → a ≠ b →
    Module.finrank ℂ (centralizer !![a, 0; 0, b]) = 2 ∧
    Module.finrank ℂ (centralizer (a • (1 : Mat₂))) = 4 ∧
    Module.finrank ℂ (centralizer !![a, 1; 0, a]) = 2 := by
  sorry

end OMA.S_arxiv_2104_00168

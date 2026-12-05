import Mathlib

/-!
# The standard sl₂ triple spans the traceless 2×2 matrices

The usual matrices E, F, H satisfy the displayed sl₂ commutation relations,
and every traceless 2×2 complex matrix is their linear combination. Thus in
the special case g=sl₂, its action is determined by the actions of E, F, H.
The higher-rank reconstruction problem is not addressed.

Source: https://mathoverflow.net/questions/401288
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_401288

open Matrix

def E : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]
def F : Matrix (Fin 2) (Fin 2) ℂ := !![0,0;1,0]
def H : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]

theorem main : E*F-F*E=H ∧ H*E-E*H=(2:ℂ) • E ∧ H*F-F*H=(-2:ℂ) • F ∧
  ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.trace = 0 →
    A = (A 0 1) • E + (A 1 0) • F + (A 0 0) • H := by sorry

end OMA.S_mo_401288
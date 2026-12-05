import Mathlib

/-! Sufficient conditions for unitarity of a representation of a Lie Superalgebra:
a purely even sl₂ counterexample to the proposed criterion.
Source: https://mathoverflow.net/questions/341720 -/
namespace OMA.S_mo_341720

open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev V := Fin 2 → ℂ

def E : M := !![0, 1; 0, 0]
def F : M := !![0, 0; 1, 0]
def H : M := !![1, 0; 0, -1]
def J : M := !![-1, 0; 0, 1]
def v : V := ![0, 1]
noncomputable def q (x : V) : ℝ := ‖x 1‖ ^ 2 - ‖x 0‖ ^ 2
def comm (A B : M) : M := A * B - B * A

theorem main :
    comm H E = 2 • E ∧
    comm H F = -2 • F ∧
    comm E F = H ∧
    F *ᵥ v = 0 ∧
    H *ᵥ v = -v ∧
    (E *ᵥ v) ≠ 0 ∧
    star E * J = -(J * F) ∧
    star H * J = J * H ∧
    (∀ z : ℂ, z ≠ 0 → 0 < q (z • v)) ∧
    q v = 1 ∧
    q (E *ᵥ v) = -1 ∧
    J.det ≠ 0 := by sorry
end OMA.S_mo_341720

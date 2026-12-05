import Mathlib

/-! Source: https://mathoverflow.net/questions/496887 (Question 1). -/

namespace OMA.S_mo_496887

open Matrix

abbrev Qubits (k : ℕ) := Fin (2 ^ k) × Fin 2

def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

def marginal {k : ℕ} (ρ : Matrix (Qubits k) (Qubits k) ℂ) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  fun a a' => ∑ b : Fin 2, ρ (a, b) (a', b)

def expectation {k : ℕ} (ρ : Matrix (Qubits k) (Qubits k) ℂ) (i : Fin 3) : ℂ :=
  (ρ * (of fun (a b : Qubits k) => if a.1 = b.1 then pauli i a.2 b.2 else 0)).trace

open scoped ComplexOrder Matrix.Norms.L2Operator

theorem main : ∀ (k : ℕ) (ρ : Matrix (Qubits k) (Qubits k) ℂ),
    ρ.PosSemidef → ρ.trace = 1 → (marginal ρ).PosDef →
    Real.sqrt (∑ i : Fin 3, ‖expectation ρ i‖ ^ 2) < ‖marginal ρ‖ →
    ρ.PosDef := by sorry

end OMA.S_mo_496887

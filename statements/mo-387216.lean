import Mathlib

/-!
# Multiplication of two Pauli strings

Source: https://mathoverflow.net/questions/387216
Credit: @zarnab222-dev

The question works out three products of 3-qubit Pauli strings and asserts their phases:
(YXZ) * (XZZ) = -ZYI, (XYZ) * (YZZ) = -ZXI and (XXY) * (YIY) = i ZXI.
Here a Pauli string is the Kronecker product of the 2 x 2 complex Pauli matrices
I, X, Y, Z (as defined in the question), associated as (A kron B) kron C, and the products are
ordinary matrix products of the resulting 8 x 8 complex matrices.
The theorem states all three asserted identities.
-/

namespace OMA.S_mo_387216

open scoped Kronecker

/-- The Pauli matrix X. -/
def PX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix Y. -/
def PY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli matrix Z. -/
def PZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The identity matrix I. -/
def PI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]

/-- The 3-qubit Pauli string A B C, that is, the Kronecker product (A kron B) kron C. -/
def str3 (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
  (A ⊗ₖ B) ⊗ₖ C

theorem main :
    str3 PY PX PZ * str3 PX PZ PZ = -str3 PZ PY PI ∧
    str3 PX PY PZ * str3 PY PZ PZ = -str3 PZ PX PI ∧
    str3 PX PX PY * str3 PY PI PY = Complex.I • str3 PZ PX PI := by
  sorry

end OMA.S_mo_387216

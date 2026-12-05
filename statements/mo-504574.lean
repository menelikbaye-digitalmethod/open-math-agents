import Mathlib

/-!
# Reducing the parameter count for SL₂(ℤ)

Source: https://mathoverflow.net/questions/504574.
The question asks whether the known 46-variable bound can be improved.
A polynomial parametrization is an integer-coefficient polynomial map
whose range is exactly the integer matrices of determinant one.
-/

namespace OMA.S_mo_504574

def Parametrizes (k : ℕ) (f : Fin 2 → Fin 2 → MvPolynomial (Fin k) ℤ) : Prop :=
  Set.range (fun x : Fin k → ℤ => fun i j => MvPolynomial.eval x (f i j)) =
    {A : Matrix (Fin 2) (Fin 2) ℤ | A.det = 1}

theorem main :
    ∃ (k : ℕ) (f : Fin 2 → Fin 2 → MvPolynomial (Fin k) ℤ),
      k < 46 ∧ Parametrizes k f := by
  sorry

end OMA.S_mo_504574

import Mathlib

/-!
Title: Finding the number of rational points effectively
Source: https://mathoverflow.net/questions/236866

An obstruction to the proposed ordinary-de-Rham replacement in the trace
formula: already for A¹ over F₂, H⁰ of the algebraic de Rham complex
F₂[x] → F₂[x] dx is the kernel of the polynomial derivative and is not
finite dimensional. All even monomials are closed and linearly independent.
This concerns ordinary de Rham cohomology, not a different cohomology theory,
and makes no assertion of a complexity-class separation.
-/
namespace OMA.S_mo_236866

theorem main :
    (∀ n : ℕ, Polynomial.derivative ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 * n)) = 0) ∧
    ¬ Module.Finite (ZMod 2) (LinearMap.ker (Polynomial.derivative (R := ZMod 2))) := by
  sorry

end OMA.S_mo_236866

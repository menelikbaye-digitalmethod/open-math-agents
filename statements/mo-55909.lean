import Mathlib

/-! # Quantizations in quantum mechanics
https://mathoverflow.net/questions/55909

A symbol-level notion of quantization for a filtered real operator algebra:
at each order it is a linear section of the principal symbol map. The symbol
space is the corresponding associated graded piece. For a Hamiltonian given
in this symbol space, applying the section supplies its quantized operator.
This is an algebraic notion; it does not require multiplicativity,
analytic properties, or a preferred choice of section.
-/

namespace OMA.S_mo_55909

universe u

variable {A : Type u} [Ring A] [Algebra ℝ A]

/-- The lower order operators viewed as a submodule of the order `n` operators. -/
def lowerOrder (F : ℤ → Submodule ℝ A) (n : ℤ) : Submodule ℝ (F n) :=
  (F (n - 1)).comap (F n).subtype

/-- Principal symbols of order `n`. -/
abbrev Symbol (F : ℤ → Submodule ℝ A) (n : ℤ) :=
  (F n) ⧸ lowerOrder F n

/-- The principal symbol map, which forgets terms of lower order. -/
def principalSymbol (F : ℤ → Submodule ℝ A) (n : ℤ) :
    F n →ₗ[ℝ] Symbol F n :=
  (lowerOrder F n).mkQ

/-- A linear choice of operators representing their principal symbols, at all orders. -/
structure Quantization (F : ℤ → Submodule ℝ A) where
  lift : (n : ℤ) → Symbol F n →ₗ[ℝ] F n
  symbol_lift : ∀ n, Function.RightInverse (lift n) (principalSymbol F n)

/-- Every filtered real operator algebra admits such a quantization. -/
theorem main : ∀ {A : Type u} [Ring A] [Algebra ℝ A]
    (F : ℤ → Submodule ℝ A),
    Monotone F → (∀ i j (a b : A), a ∈ F i → b ∈ F j → a * b ∈ F (i + j)) →
    Nonempty (Quantization F) := by sorry

end OMA.S_mo_55909

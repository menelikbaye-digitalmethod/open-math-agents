import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Order.GroupWithZero.WithZero
import Mathlib.Data.Finsupp.Single
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Valuation.Basic

namespace OMA.S_arxiv_2609_06822

universe u v

abbrev ValueGroup := WithZero (Multiplicative ℤ)

/-- A place is represented by its normalized discrete valuation,
trivial on the nonzero elements of the constant field. -/
def Place (K : Type u) (F : Type v) [Field K] [Field F] [Algebra K F] :=
  {v : Valuation F ValueGroup // Function.Surjective v ∧
    ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1}

abbrev Divisor (K : Type u) (F : Type v) [Field K] [Field F] [Algebra K F] :=
  Place K F →₀ ℤ

/-- In multiplicative notation v takes a pole of order j to the value
represented by the exponent j. The divisor gives the bound at each place. -/
def riemannRoch (K : Type u) (F : Type v) [Field K] [Field F] [Algebra K F]
    (D : Divisor K F) : Submodule K F :=
  Submodule.span K {x : F | ∀ p : Place K F,
    p.val x ≤ ((Multiplicative.ofAdd (D p) : Multiplicative ℤ) : ValueGroup)}

open Classical in
/-- Over an algebraically closed constant field, the eventual dimension
of L(m P) is m+1-g, since each place has degree one. -/
def HasGenus (K : Type u) (F : Type v) [Field K] [Field F] [Algebra K F]
    (g : ℕ) : Prop :=
  Nonempty (Place K F) ∧
  ∀ p : Place K F, ∃ N : ℕ, ∀ m ≥ N,
    let R := riemannRoch K F (Finsupp.single p (m : ℤ))
    Module.Finite K R ∧ Module.finrank K R + g = m + 1

/-- Conjecture A on a large Riemann–Roch space inside the square of S. -/
theorem main :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (F : Type v) [Field F] [Algebra K F],
      (¬ Function.Surjective (algebraMap K F)) →
      ∀ (S : Submodule K F), Module.Finite K S →
      ∀ s : F, s ∈ S → s ≠ 0 →
        IntermediateField.adjoin K ((fun z : F => s⁻¹ * z) '' (S : Set F)) = ⊤ →
        Module.finrank K (S * S : Submodule K F) + 4 ≤ 3 * Module.finrank K S →
        ∃ g : ℕ, HasGenus K F g ∧
          ∃ D : Divisor K F,
            riemannRoch K F D ≤ S * S ∧
              2 * Module.finrank K S + g ≤ Module.finrank K (riemannRoch K F D) + 1 := by
  sorry

end OMA.S_arxiv_2609_06822

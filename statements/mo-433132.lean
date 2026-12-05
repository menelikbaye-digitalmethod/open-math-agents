import Mathlib

/-!
# Real forms of complex Lie algebras with specified semisimple part

Source: https://mathoverflow.net/questions/433132

Let `g` be a finite-dimensional non-semisimple complex Lie algebra with Levi decomposition
`g = r ⋊ s`, where `r = radical ℂ g` is the solvable radical of `g` and `s` is a maximal
semisimple subalgebra (a Levi subalgebra complementary to `r`). Assuming `g` admits a real form,
the question asks whether `g` admits a real form `g₀` with Levi decomposition `g₀ = r₀ ⋊ s₀`
such that `s₀` is a compact real form of `s` (characterized algebraically by negative
definiteness of the Killing form of `s₀`).
-/

namespace OMA.S_mo_433132

open scoped TensorProduct

/-- A real Lie algebra `g₀` is a real form of a complex Lie algebra `g` if its complexification
`ℂ ⊗[ℝ] g₀` is isomorphic to `g` as a complex Lie algebra. -/
def IsRealForm (g₀ : Type) [LieRing g₀] [LieAlgebra ℝ g₀]
    (g : Type) [LieRing g] [LieAlgebra ℂ g] : Prop :=
  Nonempty ((ℂ ⊗[ℝ] g₀) ≃ₗ⁅ℂ⁆ g)

/-- A Lie subalgebra `s` of `g` is a Levi subalgebra (giving an internal semidirect sum
`g = radical k g ⋊ s`) if `s` is semisimple and complementary to the solvable radical of `g` as a
`k`-submodule. Over a field of characteristic zero, Levi subalgebras of a finite-dimensional Lie
algebra are precisely its maximal semisimple subalgebras. -/
def IsLeviSubalgebra (k : Type) [Field k] (g : Type) [LieRing g] [LieAlgebra k g]
    (s : LieSubalgebra k g) : Prop :=
  LieAlgebra.IsSemisimple k s ∧ IsCompl (LieAlgebra.radical k g).toSubmodule s.toSubmodule

/-- A real Lie algebra `s₀` is a compact real form of a complex Lie algebra `s` if it is a real
form of `s` whose Killing form is negative definite. -/
def IsCompactRealForm (s₀ : Type) [LieRing s₀] [LieAlgebra ℝ s₀]
    (s : Type) [LieRing s] [LieAlgebra ℂ s] : Prop :=
  IsRealForm s₀ s ∧ ∀ x : s₀, x ≠ 0 → killingForm ℝ s₀ x x < 0

theorem main :
    ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
      (s : LieSubalgebra ℂ g),
      ¬ LieAlgebra.IsSemisimple ℂ g →
      IsLeviSubalgebra ℂ g s →
      (∃ (g₀ : Type) (_ : LieRing g₀) (_ : LieAlgebra ℝ g₀), IsRealForm g₀ g) →
      ∃ (g₀ : Type) (_ : LieRing g₀) (_ : LieAlgebra ℝ g₀) (s₀ : LieSubalgebra ℝ g₀),
        IsRealForm g₀ g ∧ IsLeviSubalgebra ℝ g₀ s₀ ∧ IsCompactRealForm s₀ s := by
  sorry

end OMA.S_mo_433132

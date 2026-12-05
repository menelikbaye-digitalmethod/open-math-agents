import Mathlib

/-! # Shimura curves and quaternion orders without elements of norm -1
https://mathoverflow.net/questions/392135

In the real matrix representation of an indefinite rational quaternion algebra,
reduced norm is determinant. The image of an order spans the real matrix algebra
and has integral determinants. `QMIsomorphic` describes isomorphisms of the
period tori with their specified action of the order: on the universal covers
these are complex-linear isomorphisms preserving the lattices and the action.
-/
namespace OMA.S_mo_392135

abbrev RMat := Matrix (Fin 2) (Fin 2) ℝ
abbrev CVec := Fin 2 → ℂ

def period (z : ℂ) (a : RMat) : CVec :=
  fun i => (a i 0 : ℂ) * z + (a i 1 : ℂ)

def act (a : RMat) (v : CVec) : CVec :=
  fun i => (a i 0 : ℂ) * v 0 + (a i 1 : ℂ) * v 1

def QMIsomorphic (O : Subring RMat) (z w : ℂ) : Prop :=
  ∃ F : CVec ≃ₗ[ℂ] CVec,
    Set.MapsTo F (period z '' (O : Set RMat)) (period w '' (O : Set RMat)) ∧
    Set.MapsTo F.symm (period w '' (O : Set RMat)) (period z '' (O : Set RMat)) ∧
    ∀ a ∈ O, ∀ v, F (act a v) = act a (F v)

/-- For orders without norm -1, the marked QM equivalence relation is the
norm-one Möbius orbit relation on the two half-planes separately. In particular
no point of the lower half-plane has a representative in the upper quotient. -/
theorem main : ∀ (O : Subring RMat),
    Submodule.span ℝ (O : Set RMat) = ⊤ →
    (∀ a ∈ O, ∃ n : ℤ, a.det = (n : ℝ)) →
    (∀ a ∈ O, a.det ≠ -1) →
    (∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 →
      (QMIsomorphic O z w ↔
        ∃ b ∈ O, b.det = 1 ∧ z = period w b 0 / period w b 1)) ∧
    (∀ z w : ℂ, z.im < 0 → 0 < w.im → ¬ QMIsomorphic O z w) := by sorry

end OMA.S_mo_392135

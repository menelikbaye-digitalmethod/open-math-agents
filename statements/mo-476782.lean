import Mathlib

/-! # Root systems of maximally noncompact Cartan subalgebras
Source: https://mathoverflow.net/questions/476782

The counterexample is `SL₂(ℂ)` viewed as a real reductive group, with `K = SU(2)`
and Cartan involution on its Lie algebra given by negative conjugate transpose.
Its diagonal Cartan consists of `diag(z,-z)` with `z : ℂ`. It is stable under
this involution, and its intersection with the Hermitian part is maximal split:
a nonzero traceless Hermitian matrix has two distinct eigenvalues, so the
traceless Hermitian matrices commuting with it form a real line.
The complexified Lie algebra has two `sl₂(ℂ)` factors (the second from the
conjugate representation), so its roots, restricted to the real Cartan, are
`±2z` and `±2 conj(z)`. We represent a positive system by a regular real
linear functional on the real span of these roots, equivalently a functional
extended to the ambient space of real-linear maps. Precomposition by the
Cartan automorphism instead of its inverse amounts to choosing the inverse
normalizing element and does not affect the conjugacy question.
-/
namespace OMA.S_mo_476782

open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def H (z : ℂ) : M := !![z, 0; 0, -z]
noncomputable def root (second : Bool) (s : ℤ) : ℂ →ₗ[ℝ] ℂ :=
  (s : ℝ) • (2 : ℝ) • (if second then Complex.conjCLE.toLinearEquiv.toLinearMap else LinearMap.id)

def Positive (P : Set (ℂ →ₗ[ℝ] ℂ)) : Prop :=
  ∃ f : (ℂ →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ,
    (∀ b : Bool, ∀ s ∈ ({-1, 1} : Set ℤ), f (root b s) ≠ 0) ∧
    P = {r | ∃ b : Bool, ∃ s ∈ ({-1, 1} : Set ℤ), r = root b s ∧ 0 < f r}

theorem main : ∀ P Q, Positive P → Positive Q →
    ∃ (u : M) (a : ℂ ≃ₗ[ℝ] ℂ), u.det = 1 ∧ uᴴ * u = 1 ∧
      (∀ z, u * H z = H (a z) * u) ∧ Q = {r | ∃ q ∈ P, r = q.comp a.toLinearMap} := by sorry

end OMA.S_mo_476782

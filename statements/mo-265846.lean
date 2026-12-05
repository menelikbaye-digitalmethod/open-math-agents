import Mathlib

/-!
# Configurations of minimal vectors for a four-dimensional symplectic lattice

Source: https://mathoverflow.net/questions/265846

Can three non-coplanar shortest nonzero vectors of a symplectic lattice in ℝ⁴
have pairings 1, 1, 0, or can all three pairings equal 1?

Formalization notes:
* The standard symplectic form pairs coordinates 0 and 2, and 1 and 3.
* A full symplectic lattice is the image of the integer coordinate lattice
  under a real linear equivalence preserving the standard symplectic form.
* Minimal vectors are shortest nonzero vectors, compared by squared
  Euclidean length. Non-coplanarity means linear independence over ℝ.
* The theorem answers both requested existence questions. Its two
  conjuncts allow the lattices witnessing the configurations to coincide.
-/

namespace OMA.S_mo_265846

abbrev Vector4 := Fin 4 → ℝ

def pairing (x y : Vector4) : ℝ :=
  x 0 * y 2 + x 1 * y 3 - x 2 * y 0 - x 3 * y 1

def IsSymplectic (A : Vector4 ≃ₗ[ℝ] Vector4) : Prop :=
  ∀ x y, pairing (A x) (A y) = pairing x y

def lattice (A : Vector4 ≃ₗ[ℝ] Vector4) : Set Vector4 :=
  Set.range (fun z : Fin 4 → ℤ => A (fun i => (z i : ℝ)))

def squaredLength (v : Vector4) : ℝ := ∑ i, (v i) ^ 2

def IsMinimal (A : Vector4 ≃ₗ[ℝ] Vector4) (v : Vector4) : Prop :=
  v ∈ lattice A ∧ v ≠ 0 ∧
    ∀ z ∈ lattice A, z ≠ 0 → squaredLength v ≤ squaredLength z

def HasPairingPattern (b : ℝ) : Prop :=
  ∃ A : Vector4 ≃ₗ[ℝ] Vector4, IsSymplectic A ∧
    ∃ v : Fin 3 → Vector4,
      LinearIndependent ℝ v ∧ (∀ i, IsMinimal A (v i)) ∧
      pairing (v 0) (v 1) = 1 ∧ pairing (v 0) (v 2) = 1 ∧ pairing (v 1) (v 2) = b

theorem main : HasPairingPattern 0 ∧ HasPairingPattern 1 := by
  sorry

end OMA.S_mo_265846

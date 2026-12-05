import Mathlib

/-!
# Galois theory of sextic Klein forms

Source: https://mathoverflow.net/questions/269299

Let `F(x, y) = a_6 x^6 + a_5 x^5 y + ... + a_0 y^6 ∈ ℤ[x, y]` be a binary sextic form
with non-zero discriminant and `a_0 ≠ 0`. It is a Klein form if its coefficients satisfy:
* `10 a_0 a_4 - 5 a_1 a_3 + 2 a_2^2 = 0`
* `25 a_0 a_5 - 5 a_1 a_4 + a_2 a_3 = 0`
* `50 a_0 a_6 - 2 a_2 a_4 + a_3^2 = 0`

The question asks: what is the Galois group of the splitting field of a generic binary
sextic Klein form, and expects it to be small and in particular solvable.

The answer is the octahedral wreath product `C_2 ≀ S_3 ≃* S_4 × C_2` of order 48:
1. For every integer binary sextic Klein form with `a_0 ≠ 0` and non-zero discriminant
   (i.e. `a_6 ≠ 0 ∨ a_5 ≠ 0` and `F(x, 1)` separable over `ℚ`), the Galois group `F(x, 1).Gal`
   is solvable and embeds into `OctahedralSubgroup` (`C_2 ≀ S_3`), the subgroup of `S_6`
   preserving a partition of 6 elements into 3 pairs.
2. For the generic binary sextic Klein form over `ℚ(a_0, a_1, a_2, a_3)` (with `a_4, a_5, a_6`
   determined by the three Klein equations), `F(x, 1)` is separable and its Galois group is
   isomorphic to `OctahedralSubgroup`, which in turn is isomorphic to `S_4 × C_2`.
-/

namespace OMA.S_mo_269299

open scoped Polynomial

/-- The three quadratic equations defining a binary sextic Klein form
`a_6 x^6 + a_5 x^5 y + ... + a_0 y^6`. -/
def IsKleinForm {F : Type*} [CommRing F] (a : Fin 7 → F) : Prop :=
  10 * a 0 * a 4 - 5 * a 1 * a 3 + 2 * a 2 ^ 2 = 0 ∧
  25 * a 0 * a 5 - 5 * a 1 * a 4 + a 2 * a 3 = 0 ∧
  50 * a 0 * a 6 - 2 * a 2 * a 4 + a 3 ^ 2 = 0

/-- The dehomogenization `F(x, 1)` of a binary sextic form `a`. -/
noncomputable def kleinPoly {F : Type*} [CommRing F] (a : Fin 7 → F) : F[X] :=
  ∑ i : Fin 7, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)

/-- Given `(a_0, a_1, a_2, a_3)` over a field (with `a_0 ≠ 0`), extend them to a 7-tuple
satisfying the three Klein equations. -/
noncomputable def kleinExtend {F : Type*} [Field F] (a0 a1 a2 a3 : F) : Fin 7 → F
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => (5 * a1 * a3 - 2 * a2 ^ 2) / (10 * a0)
  | 5 => (5 * a1 * ((5 * a1 * a3 - 2 * a2 ^ 2) / (10 * a0)) - a2 * a3) / (25 * a0)
  | 6 => (2 * a2 * ((5 * a1 * a3 - 2 * a2 ^ 2) / (10 * a0)) - a3 ^ 2) / (50 * a0)

/-- The octahedral wreath product `C_2 ≀ S_3`, realized as the subgroup of permutations of
`Fin 3 × Fin 2` preserving the fibers `Fin 3`. -/
def OctahedralSubgroup : Subgroup (Equiv.Perm (Fin 3 × Fin 2)) where
  carrier := {σ | ∀ i : Fin 3, ∀ b : Fin 2, (σ (i, b)).1 = (σ (i, 0)).1}
  one_mem' _ _ := rfl
  mul_mem' {σ τ} hσ hτ i b := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    have h1 : τ (i, b) = ((τ (i, 0)).1, (τ (i, b)).2) := Prod.ext (hτ i b) rfl
    have h2 : τ (i, 0) = ((τ (i, 0)).1, (τ (i, 0)).2) := rfl
    rw [h1, hσ (τ (i, 0)).1 (τ (i, b)).2, h2, hσ (τ (i, 0)).1 (τ (i, 0)).2]
  inv_mem' {σ} hσ i b := by
    have hinj : Function.Injective (fun k : Fin 3 => (σ (k, 0)).1) := by
      intro k₁ k₂ hk
      by_contra hne
      let s : Finset (Fin 3 × Fin 2) := {(k₁, 0), (k₁, 1), (k₂, 0), (k₂, 1)}
      have hs : s.card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_pair] <;> simp [hne]
      have himg : s.image σ ⊆ {(σ (k₁, 0)).1} ×ˢ Finset.univ := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rfl
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hσ k₁ 1
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hk.symm
        · rw [Finset.mem_singleton.mp hx]; exact (hσ k₂ 1).trans hk.symm
      have hcard := (Finset.card_image_of_injective s σ.injective).symm.trans_le
        (Finset.card_le_card himg)
      simp only [hs, Finset.card_product, Finset.card_singleton, Finset.card_univ,
        Fintype.card_fin, one_mul] at hcard
      omega
    apply hinj
    have hL : (σ ((σ⁻¹ (i, b)).1, 0)).1 = i := by
      rw [← hσ (σ⁻¹ (i, b)).1 (σ⁻¹ (i, b)).2]
      simp
    have hR : (σ ((σ⁻¹ (i, 0)).1, 0)).1 = i := by
      rw [← hσ (σ⁻¹ (i, 0)).1 (σ⁻¹ (i, 0)).2]
      simp
    exact hL.trans hR.symm

/-- Generic base field `ℚ(a_0, a_1, a_2, a_3)`. -/
abbrev GenericBase := FractionRing (MvPolynomial (Fin 4) ℚ)

/-- The generic binary sextic Klein form coefficients over `ℚ(a_0, a_1, a_2, a_3)`. -/
noncomputable def genericKleinCoeffs : Fin 7 → GenericBase :=
  kleinExtend
    (algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase (MvPolynomial.X 0))
    (algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase (MvPolynomial.X 1))
    (algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase (MvPolynomial.X 2))
    (algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase (MvPolynomial.X 3))

/-- Every integer binary sextic Klein form with `a_0 ≠ 0` and non-zero discriminant has
solvable Galois group embedding into `OctahedralSubgroup` (`C_2 ≀ S_3`), and the generic
binary sextic Klein form over `ℚ(a_0, a_1, a_2, a_3)` has Galois group isomorphic to
`OctahedralSubgroup ≃* S_4 × C_2` (order 48). -/
theorem main :
    (∀ a : Fin 7 → ℤ, a 0 ≠ 0 → (a 6 ≠ 0 ∨ a 5 ≠ 0) → IsKleinForm a →
      let f : ℚ[X] := kleinPoly (fun i => (a i : ℚ))
      f.Separable →
        Group.IsSolvable f.Gal ∧
        ∃ φ : f.Gal →* OctahedralSubgroup, Function.Injective φ) ∧
    ((kleinPoly genericKleinCoeffs).Separable ∧
      Nonempty ((kleinPoly genericKleinCoeffs).Gal ≃* OctahedralSubgroup) ∧
      Nonempty (OctahedralSubgroup ≃* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2))) := by
  sorry

end OMA.S_mo_269299

import Mathlib

/-!
# Invariants and stabilizers for the PGL(V) action on End(V ⊗ V)

Source: https://mathoverflow.net/questions/229946

Let `K` be a field of characteristic zero and `V` be a finite-dimensional `K`-vector space
with `dim V ≥ 2`. The group `PGL(V) = GL(V) / Kˣ` acts on `End_K(V ⊗ V)` and on `GL(V ⊗ V)`
by conjugation via the diagonal action `g ↦ g ⊗ g`.

This file formalizes two results answering the stabilizer questions:
1. There exists an explicit automorphism `T₀ ∈ GL(V ⊗ V)` whose `PGL(V)` group stabilizer is
   trivial (its stabilizer in `GL(V)` consists solely of scalar multiples of the identity) and
   whose Lie-algebra stabilizer in `End_K(V)` is the 1-dimensional space `K · id`.
2. There exists a nonzero multivariate polynomial `P` in the matrix coordinates of
   `End_K(V ⊗ V)` (defining a nonempty Zariski-open subset of `End_K(V ⊗ V)` that intersects
   `GL(V ⊗ V)` at `T₀`) such that every `T` in `{T | P(T) ≠ 0}` has Lie-algebra stabilizer
   `K · id` (so the generic stabilizer in `PGL(V)` has dimension `0`).
-/

namespace OMA.S_mo_229946

open scoped TensorProduct

/-- The diagonal conjugation action of `g ∈ GL(V)` on `T ∈ End_K(V ⊗ V)`, descending to
`PGL(V)` since scalars act trivially. -/
noncomputable def diagConj {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (g : (Module.End K V)ˣ) (T : Module.End K (V ⊗[K] V)) :
    Module.End K (V ⊗[K] V) :=
  TensorProduct.map (g : Module.End K V) (g : Module.End K V) ∘ₗ T ∘ₗ
    TensorProduct.map ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V)
      ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V)

/-- The infinitesimal (Lie algebra) diagonal action of `X ∈ End_K(V)` on `V ⊗ V`:
`X ⊗ id + id ⊗ X`. -/
noncomputable def diagAdjoint {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (X : Module.End K V) : Module.End K (V ⊗[K] V) :=
  TensorProduct.map X LinearMap.id + TensorProduct.map LinearMap.id X

/-- The Lie-algebra stabilizer of `T ∈ End_K(V ⊗ V)` in `End_K(V)`:
`{X ∈ End_K(V) | [X ⊗ id + id ⊗ X, T] = 0}`. -/
def infStab {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (T : Module.End K (V ⊗[K] V)) : Submodule K (Module.End K V) where
  carrier := {X : Module.End K V | diagAdjoint X ∘ₗ T = T ∘ₗ diagAdjoint X}
  zero_mem' := by
    change diagAdjoint (0 : Module.End K V) ∘ₗ T = T ∘ₗ diagAdjoint (0 : Module.End K V)
    simp [diagAdjoint]
  add_mem' {X Y} hX hY := by
    change diagAdjoint (X + Y) ∘ₗ T = T ∘ₗ diagAdjoint (X + Y)
    have hadd : diagAdjoint (X + Y) = diagAdjoint X + diagAdjoint Y := by
      simp [diagAdjoint, TensorProduct.map_add_left, TensorProduct.map_add_right]
      abel
    rw [hadd, LinearMap.add_comp, LinearMap.comp_add, hX, hY]
  smul_mem' c {X} hX := by
    change diagAdjoint (c • X) ∘ₗ T = T ∘ₗ diagAdjoint (c • X)
    have hsmul : diagAdjoint (c • X) = c • diagAdjoint X := by
      simp [diagAdjoint, TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_add]
    rw [hsmul, LinearMap.smul_comp, LinearMap.comp_smul, hX]

/-- Matrix coordinates of `T ∈ End_K(V ⊗ V)` with respect to `b ⊗ b`, where
`b = Module.finBasis K V`. -/
noncomputable def endTensorCoords {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K (V ⊗[K] V)) :
    ((Fin (Module.finrank K V) × Fin (Module.finrank K V)) ×
      (Fin (Module.finrank K V) × Fin (Module.finrank K V))) → K :=
  fun p =>
    let b := Module.finBasis K V
    LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) T p.1 p.2

/-- For every field `K` of characteristic zero and every finite-dimensional `K`-vector space `V`
with `dim V ≥ 2`:
1. There exists `T₀ ∈ GL(V ⊗ V)` whose `GL(V)` stabilizer consists solely of scalar multiples
   `c • id` (`c : Kˣ`, i.e., trivial `PGL(V)` group stabilizer) and whose Lie-algebra stabilizer
   in `End_K(V)` is the 1-dimensional space `K · id`.
2. There exists a nonzero polynomial `P` in the matrix coordinates of `End_K(V ⊗ V)` such that
   `P(T₀) ≠ 0` and every `T ∈ End_K(V ⊗ V)` with `P(T) ≠ 0` has Lie-algebra stabilizer `K · id`
   (dimension `1` in `End_K(V)`, hence dimension `0` in `pgl(V)`). -/
theorem main :
    ∀ (K : Type*) [Field K] [CharZero K] (V : Type*) [AddCommGroup V] [Module K V]
      [FiniteDimensional K V], 2 ≤ Module.finrank K V →
      ∃ (T₀ : (Module.End K (V ⊗[K] V))ˣ)
        (P : MvPolynomial ((Fin (Module.finrank K V) × Fin (Module.finrank K V)) ×
          (Fin (Module.finrank K V) × Fin (Module.finrank K V))) K),
        (∀ g : (Module.End K V)ˣ,
          diagConj g (T₀ : Module.End K (V ⊗[K] V)) = (T₀ : Module.End K (V ⊗[K] V)) ↔
            ∃ c : Kˣ, (g : Module.End K V) = c • LinearMap.id) ∧
        P ≠ 0 ∧
        MvPolynomial.eval (endTensorCoords (T₀ : Module.End K (V ⊗[K] V))) P ≠ 0 ∧
        ∀ T : Module.End K (V ⊗[K] V),
          MvPolynomial.eval (endTensorCoords T) P ≠ 0 →
            infStab T = Submodule.span K {LinearMap.id} ∧
              Module.finrank K (infStab T) = 1 := by
  sorry

end OMA.S_mo_229946

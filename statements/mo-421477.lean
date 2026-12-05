import Mathlib

/-! # Conjugates of relative root groups by an element of the Weyl group
https://mathoverflow.net/questions/421477

Abstract geometric-points formulation. `G` and `S` model geometric points,
`i` the torus inclusion, `ρ` the adjoint representation. `C` is the class
of connected unipotent k-subgroups, invariant under rational inner conjugacy;
`L` is the Lie space, functorial under inner conjugacy. `R` indexes the
nondivisible relative roots by their characters. A missing double root has
zero weight space. The theorem works representative by representative.
-/
namespace OMA.S_mo_421477

def conjH {G : Type*} [Group G] (n : G) (H : Subgroup G) := H.map (MulAut.conj n).toMonoidHom

def weight {K S V : Type*} [Field K] [Group S] [AddCommGroup V] [Module K V]
    (r : S →* V ≃ₗ[K] V) (a : S →* Kˣ) : Submodule K V where
  carrier := {v | ∀ s, r s v = (a s : K) • v}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy s; simp [map_add, hx s, hy s, smul_add]
  smul_mem' := by intro c x hx s; simp [hx s, smul_comm c]

def centralNorm {S G : Type*} [Group S] [Group G] (i : S →* G) (H : Subgroup G) : Prop :=
  ∀ z, (∀ s, Commute z (i s)) → ∀ x ∈ H, z * x * z⁻¹ ∈ H

theorem main : ∀ (K G S V : Type*) [Field K] [Group G] [CommGroup S]
    [AddCommGroup V] [Module K V] (i : S →* G) (ρ : G →* V ≃ₗ[K] V)
    (R : Set (S →* Kˣ)) (U : (S →* Kˣ) → Subgroup G)
    (C : Subgroup G → Prop) (L : Subgroup G → Submodule K V)
    (n : G) (e : S ≃* S),
    (∀ s, (MulAut.conj n) (i s) = i (e s)) →
    (∀ H, C H → C (conjH n H)) →
    (∀ H, C H → L (conjH n H) = (L H).map (ρ n).toLinearMap) →
    (∀ a ∈ R, ∀ H, H = U a ↔ C H ∧ centralNorm i H ∧
       L H = weight (ρ.comp i) a ⊔ weight (ρ.comp i) (a * a)) →
    ∀ a ∈ R, ∀ b ∈ R, (∀ s, b (e s) = a s) → conjH n (U a) = U b := by sorry

end OMA.S_mo_421477

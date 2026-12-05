import OMAStatements.S_mo_146766
import Mathlib

open TensorProduct

universe u₁ v₁

namespace OMA.P_mo_146766

open OMA.S_mo_146766

/-- With a slice, `r * s ^ m` lies in the range of `D` whenever `D ^ n` kills `r`. -/
private lemma mul_pow_mem_range {k : Type} [Field k] [CharZero k] {R : Type u₁} [CommRing R]
    [Algebra k R] (D : Derivation k R R) (s : R) (hs : D s = 1) :
    ∀ n : ℕ, ∀ r : R, (D.toLinearMap ^ n) r = 0 →
      ∀ m : ℕ, r * s ^ m ∈ LinearMap.range D.toLinearMap := by
  intro n
  induction n with
  | zero =>
    intro r hr m
    simp only [pow_zero, Module.End.one_apply] at hr
    rw [hr, zero_mul]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro r hr m
    have hDr : (D.toLinearMap ^ n) (D r) = 0 := by
      rw [pow_succ, Module.End.mul_apply] at hr
      exact hr
    have h1 : D r * s ^ (m + 1) ∈ LinearMap.range D.toLinearMap := ih (D r) hDr (m + 1)
    have h2 : D (r * s ^ (m + 1)) ∈ LinearMap.range D.toLinearMap := ⟨r * s ^ (m + 1), rfl⟩
    have key : ((m + 1 : ℕ) : k) • (r * s ^ m) = D (r * s ^ (m + 1)) - D r * s ^ (m + 1) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, hs]
      simp only [smul_eq_mul, Nat.add_sub_cancel, mul_one]
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, nsmul_eq_mul]
      ring
    have h3 : ((m + 1 : ℕ) : k) • (r * s ^ m) ∈ LinearMap.range D.toLinearMap := by
      rw [key]
      exact Submodule.sub_mem _ h2 h1
    have hne : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have h4 := Submodule.smul_mem _ (((m + 1 : ℕ) : k)⁻¹) h3
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h4

/-- A locally nilpotent derivation with a slice is surjective. -/
private lemma surj {k : Type} [Field k] [CharZero k] {R : Type u₁} [CommRing R]
    [Algebra k R] (D : Derivation k R R) (hD : LocNilp D.toLinearMap) (s : R) (hs : D s = 1)
    (r : R) : ∃ w : R, D w = r := by
  obtain ⟨n, hn⟩ := hD r
  have := mul_pow_mem_range D s hs n r hn 0
  rw [pow_zero, mul_one] at this
  obtain ⟨w, hw⟩ := this
  exact ⟨w, hw⟩

/-- The tensor product operator is surjective on pure tensors. -/
private lemma tmul_mem {k : Type} [Field k] {R : Type u₁} [CommRing R] [Algebra k R]
    (D : Derivation k R R) (hsurj : ∀ r : R, ∃ w : R, D w = r)
    {N : Type v₁} [AddCommGroup N] [Module k N] (DN : N →ₗ[k] N) :
    ∀ n : ℕ, ∀ x : N, (DN ^ n) x = 0 → ∀ r : R,
      x ⊗ₜ[k] r ∈ LinearMap.range (tensorOp DN D.toLinearMap) := by
  intro n
  induction n with
  | zero =>
    intro x hx r
    simp only [pow_zero, Module.End.one_apply] at hx
    rw [hx, zero_tmul]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro x hx r
    have hDx : (DN ^ n) (DN x) = 0 := by
      rw [pow_succ, Module.End.mul_apply] at hx
      exact hx
    obtain ⟨w, hw⟩ := hsurj r
    have h1 : DN x ⊗ₜ[k] w ∈ LinearMap.range (tensorOp DN D.toLinearMap) := ih (DN x) hDx w
    have h2 : tensorOp DN D.toLinearMap (x ⊗ₜ[k] w) ∈
        LinearMap.range (tensorOp DN D.toLinearMap) := ⟨x ⊗ₜ[k] w, rfl⟩
    have key : x ⊗ₜ[k] r = tensorOp DN D.toLinearMap (x ⊗ₜ[k] w) - DN x ⊗ₜ[k] w := by
      simp only [tensorOp, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe,
        id_eq, Derivation.coeFn_coe, hw]
      abel
    rw [key]
    exact Submodule.sub_mem _ h2 h1

private lemma tensorOp_surj {k : Type} [Field k] {R : Type u₁} [CommRing R] [Algebra k R]
    (D : Derivation k R R) (hsurj : ∀ r : R, ∃ w : R, D w = r)
    {N : Type v₁} [AddCommGroup N] [Module k N] (DN : N →ₗ[k] N) (hN : LocNilp DN)
    (z : N ⊗[k] R) : z ∈ LinearMap.range (tensorOp DN D.toLinearMap) := by
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul x r =>
    obtain ⟨n, hn⟩ := hN x
    exact tmul_mem D hsurj DN n x hn r
  | add a b ha hb => exact Submodule.add_mem _ ha hb

theorem solve (k : Type) [Field k] [CharZero k] :
    ∀ (R : Type u₁) [CommRing R] [Algebra k R] (D : Derivation k R R),
      LocNilp D.toLinearMap → (∃ s : R, D s = 1) →
      ∃ (M : Type) (_ : AddCommGroup M) (_ : Module k M) (DM : M →ₗ[k] M),
        LocNilp DM ∧ Nontrivial M ∧
        ∀ (N : Type v₁) [AddCommGroup N] [Module k N] (DN : N →ₗ[k] N), LocNilp DN →
          ∀ f : N ⊗[k] R →ₗ[k] M, f ∘ₗ tensorOp DN D.toLinearMap = DM ∘ₗ f → f = 0 := by
  intro R _ _ D hD hslice
  obtain ⟨s, hs⟩ := hslice
  have hsurj := surj D hD s hs
  refine ⟨k, inferInstance, inferInstance, 0, ?_, inferInstance, ?_⟩
  · intro x
    exact ⟨1, by simp⟩
  · intro N _ _ DN hN f hf
    refine LinearMap.ext fun z => ?_
    obtain ⟨w, hw⟩ := tensorOp_surj D hsurj DN hN z
    rw [← hw]
    have := LinearMap.congr_fun hf w
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
    simpa using this

end OMA.P_mo_146766

theorem OMA.solution : type_of% @OMA.S_mo_146766.main :=
  OMA.P_mo_146766.solve

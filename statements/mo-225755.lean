import Mathlib

/-!
# Is the (super-)symmetric power of the exterior algebra free?
Source: https://mathoverflow.net/questions/225755
Credit: @pankajarm

What is stated:
Let V be a finite-dimensional vector space over ℚ, let R := ExteriorAlgebra ℚ V
be its exterior algebra, and let n ≥ 1. The n-fold graded (super) tensor product
R^{⊗̂ n} is canonically identified with ExteriorAlgebra ℚ (Fin n → V), on which
the symmetric group S_n acts by algebra automorphisms induced by permuting the
n coordinates of Fin n → V (which automatically incorporates the Koszul sign
on odd-degree factors). Over ℚ, the supersymmetric power S^n R is the subalgebra
of S_n-invariants in ExteriorAlgebra ℚ (Fin n → V), made into a left R-module
via the diagonal embedding V → (Fin n → V). Then S^n R is a free R-module.

Reading choices:
We work over k = ℚ as explicitly specified by the OP (I am only interested in
the case k = ℚ). We identify the super-tensor-product R^{⊗̂ n} with
ExteriorAlgebra ℚ (Fin n → V), where the functorial S_n-action via
ExteriorAlgebra.map on coordinate permutations yields the exact graded Koszul
sign action, and we define S^n R as the subspace (subalgebra) of S_n-invariants
as the OP notes is equivalent to coinvariants over ℚ. The canonical inclusion
of V into S^n R is the diagonal map v ↦ (v, ..., v), giving the R-algebra
(and hence left R-module) structure on S^n R. We fix V : Type (universe 0) so
the statement has a monomorphic type.

Asks left out:
Positive characteristic (explicitly outside the OP's interest) and literature
references.

How it is settled:
Proved affirmatively. Since n ≥ 1 is invertible in ℚ, the S_n-representation
Fin n → V decomposes S_n-equivariantly as V_diag ⊕ W, where V_diag ≅ V is the
diagonal subspace (trivial S_n-action) and W = {x | ∑ i, x i = 0}. Using the
exterior algebra basis of V_diag ⊕ W, the multiplication map
R ⊗_ℚ ExteriorAlgebra ℚ W → ExteriorAlgebra ℚ (Fin n → V) is a left R-linear,
S_n-equivariant isomorphism. Taking S_n-invariants commutes with R ⊗_ℚ -, so
S^n R ≅ R ⊗_ℚ (ExteriorAlgebra ℚ W)^{S_n}; any ℚ-basis of the invariants in
ExteriorAlgebra ℚ W therefore yields an R-basis of S^n R.
-/

namespace OMA.S_mo_225755

/-- Coordinate permutation on Fin n → V induced by σ ∈ S_n. -/
def permLinearMap (V : Type) [AddCommGroup V] [Module ℚ V] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : (Fin n → V) →ₗ[ℚ] (Fin n → V) where
  toFun x i := x (σ⁻¹ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Diagonal embedding V → (Fin n → V), v ↦ (v, ..., v). -/
def diagLinearMap (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ) :
    V →ₗ[ℚ] (Fin n → V) where
  toFun v _ := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The supersymmetric power S^n(Λ* V) over ℚ, defined as the S_n-invariants in Λ*(V^n). -/
noncomputable def supersymPower (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ) :
    Subalgebra ℚ (ExteriorAlgebra ℚ (Fin n → V)) where
  carrier := {x | ∀ σ : Equiv.Perm (Fin n),
    ExteriorAlgebra.map (permLinearMap V σ) x = x}
  mul_mem' {a b} ha hb σ := by rw [map_mul, ha σ, hb σ]
  one_mem' σ := map_one _
  add_mem' {a b} ha hb σ := by rw [map_add, ha σ, hb σ]
  zero_mem' σ := map_zero _
  algebraMap_mem' r σ := AlgHom.commutes _ r

/-- Canonical algebra homomorphism Λ* V → S^n(Λ* V) induced by the diagonal inclusion of V. -/
noncomputable def diagAlgHom (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ) :
    ExteriorAlgebra ℚ V →ₐ[ℚ] supersymPower V n :=
  AlgHom.codRestrict (ExteriorAlgebra.map (diagLinearMap V n)) (supersymPower V n) (fun x σ => by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    have hcomp : (permLinearMap V σ).comp (diagLinearMap V n) = diagLinearMap V n := by
      ext v i; rfl
    rw [hcomp])

/-- The left Λ* V-module structure on S^n(Λ* V) via the canonical diagonal homomorphism. -/
noncomputable abbrev supersymModule (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ) :
    Module (ExteriorAlgebra ℚ V) (supersymPower V n) :=
  Module.compHom (supersymPower V n) (diagAlgHom V n).toRingHom

theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] (n : ℕ),
      1 ≤ n →
      @Module.Free (ExteriorAlgebra ℚ V) (supersymPower V n) _ _ (supersymModule V n) := by
  sorry

end OMA.S_mo_225755

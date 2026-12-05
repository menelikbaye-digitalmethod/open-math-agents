import Mathlib

/-!
# Description of Shapiro lemma by cochain

Source: https://mathoverflow.net/questions/306063

Let `S ≤ G` be a subgroup of a group `G`, `k` a commutative ring, and `A : Rep k S` a `k`-linear
`S`-representation. By Shapiro's lemma, `H^i(G, Coind_S^G A) ≅ H^i(S, A)` for all `i : ℕ`, and
when `G` is finite `Ind_S^G A ≅ Coind_S^G A` so likewise `H^i(G, Ind_S^G A) ≅ H^i(S, A)`.

The question asks for the explicit map at the level of inhomogeneous cochains
`((Fin i → G) → N) → ((Fin i → S) → A)` inducing Shapiro's isomorphism, and specifically, when
restricting along the inclusion `S^i ↪ G^i`, what the coefficient map `N → A` is.

Here we define both `S`-equivariant coefficient maps explicitly:
- For `N = Rep.coind S.subtype A`, `evalOne S A : Rep.res S.subtype (Rep.coind S.subtype A) ⟶ A`
  is evaluation at `1 : G`, sending `f ↦ f.1 1`.
- For `N = Rep.ind S.subtype A`, `projSubgroup S A : Rep.res S.subtype (Rep.ind S.subtype A) ⟶ A`
  is projection onto the `S`-summand, sending `⟦g ⊗ₜ a⟧ ↦ if hg : g ∈ S then A.ρ ⟨g, hg⟩⁻¹ a else 0`.

Then `main` establishes that:
1. For any group `G` and any `A : Rep k S`, the explicit inhomogeneous cochain map
   `groupCohomology.cochainsMap S.subtype (evalOne S A)` sending `c : (Fin i → G) → Coind_S^G A`
   to `fun h : Fin i → S => (c (fun j => (h j : G))).1 1` is a chain homotopy equivalence whose
   induced map on `H^i` equals Mathlib's canonical Shapiro isomorphism
   `(groupCohomology.coindIso A i).hom` (and is therefore an isomorphism for every `i : ℕ`).
2. When `G` is finite, the explicit inhomogeneous cochain map
   `groupCohomology.cochainsMap S.subtype (projSubgroup S A)` sending `c : (Fin i → G) → Ind_S^G A`
   to `fun h : Fin i → S => (projSubgroup S A).hom (c (fun j => (h j : G)))` is likewise a chain
   homotopy equivalence inducing an isomorphism `H^i(G, Ind_S^G A) ≅ H^i(S, A)` for every `i : ℕ`.
-/

namespace OMA.S_mo_306063

open CategoryTheory Representation

/-- Evaluation at `1 : G`, giving the canonical `S`-equivariant map
`Res_S^G (Coind_S^G A) ⟶ A`. -/
noncomputable def evalOne {k G : Type} [CommRing k] [Group G]
    (S : Subgroup G) (A : Rep k S) :
    Rep.res S.subtype (Rep.coind S.subtype A) ⟶ A :=
  Rep.ofHom
    { toLinearMap := LinearMap.proj (1 : G) ∘ₗ (A.ρ.coindV S.subtype).subtype
      isIntertwining' := fun s => by
        ext f
        change f.1 (1 * (s : G)) = A.ρ s (f.1 1)
        rw [one_mul]
        simpa [mul_one] using f.2 s 1 }

/-- Projection onto the `S`-summand of `Ind_S^G A = (k[G] ⊗[k] A)_S`, sending
`⟦g ⊗ₜ a⟧` to `A.ρ ⟨g, hg⟩⁻¹ a` if `hg : g ∈ S` and `0` otherwise. -/
noncomputable def projSubgroup {k G : Type} [CommRing k] [Group G]
    (S : Subgroup G) (A : Rep k S) :
    Rep.res S.subtype (Rep.ind S.subtype A) ⟶ A := by
  classical
  let raw : TensorProduct k (MonoidAlgebra k G) A →ₗ[k] A :=
    TensorProduct.lift
      (Finsupp.linearCombination k (fun g : G =>
        if hg : g ∈ S then A.ρ ⟨g, hg⟩⁻¹ else 0) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
  have hraw : ∀ (s : S),
      raw ∘ₗ (Representation.tprod ((Representation.leftRegular k G).comp S.subtype) A.ρ) s =
        raw := by
    intro s
    apply TensorProduct.ext
    apply MonoidAlgebra.lhom_ext'
    intro g
    apply LinearMap.ext_ring
    ext a
    simp [raw]
    by_cases hg : g ∈ S
    · have hsg : (s : G) * g ∈ S := S.mul_mem s.2 hg
      rw [dif_pos hsg, dif_pos hg]
      have hmul : (⟨(s : G) * g, hsg⟩ : S)⁻¹ * s = ⟨g, hg⟩⁻¹ := by
        ext
        simp [mul_assoc]
      rw [← Module.End.mul_apply, ← map_mul, hmul]
    · have hsg : (s : G) * g ∉ S := fun h => hg (by
        have := S.mul_mem (S.inv_mem s.2) h
        simpa [mul_assoc] using this)
      rw [dif_neg hsg, dif_neg hg]
      simp
  refine Rep.ofHom
    { toLinearMap := Coinvariants.lift _ raw hraw
      isIntertwining' := fun s => by
        apply IndV.hom_ext
        intro g
        ext a
        simp [raw]
        by_cases hg : g ∈ S
        · have hgs : g * (s : G)⁻¹ ∈ S := S.mul_mem hg (S.inv_mem s.2)
          rw [dif_pos hgs, dif_pos hg]
          have hmul : (⟨g * (s : G)⁻¹, hgs⟩ : S)⁻¹ = s * ⟨g, hg⟩⁻¹ := by
            ext
            simp
          rw [hmul, map_mul, Module.End.mul_apply]
        · have hgs : g * (s : G)⁻¹ ∉ S := fun h => hg (by
            have := S.mul_mem h s.2
            simpa using this)
          rw [dif_neg hgs, dif_neg hg]
          simp }

/-- MathOverflow 306063: explicit inhomogeneous cochain description of Shapiro's lemma for both
coinduced representations (any group `G`) and induced representations (finite group `G`). -/
theorem main :
    ∀ (k G : Type) [CommRing k] [Group G] (S : Subgroup G) (A : Rep k S),
      (∀ (f : Rep.coind S.subtype A), (evalOne S A).hom f = f.1 1) ∧
      (∀ (i : ℕ) (c : (Fin i → G) → Rep.coind S.subtype A) (h : Fin i → S),
        ((groupCohomology.cochainsMap S.subtype (evalOne S A)).f i c) h =
          (c (fun j => (h j : G))).1 1) ∧
      Nonempty { e : HomotopyEquiv
          (groupCohomology.inhomogeneousCochains (Rep.coind S.subtype A))
          (groupCohomology.inhomogeneousCochains A) //
        e.hom = groupCohomology.cochainsMap S.subtype (evalOne S A) } ∧
      (∀ (i : ℕ),
        groupCohomology.map S.subtype (evalOne S A) i = (groupCohomology.coindIso A i).hom ∧
        IsIso (groupCohomology.map S.subtype (evalOne S A) i)) ∧
      (∀ [Finite G],
        (∀ (g : G) (a : A),
          (projSubgroup S A).hom (IndV.mk S.subtype A.ρ g a) =
            open scoped Classical in
            if hg : g ∈ S then A.ρ ⟨g, hg⟩⁻¹ a else 0) ∧
        (∀ (i : ℕ) (c : (Fin i → G) → Rep.ind S.subtype A) (h : Fin i → S),
          ((groupCohomology.cochainsMap S.subtype (projSubgroup S A)).f i c) h =
            (projSubgroup S A).hom (c (fun j => (h j : G)))) ∧
        Nonempty { e : HomotopyEquiv
            (groupCohomology.inhomogeneousCochains (Rep.ind S.subtype A))
            (groupCohomology.inhomogeneousCochains A) //
          e.hom = groupCohomology.cochainsMap S.subtype (projSubgroup S A) } ∧
        (∀ (i : ℕ), IsIso (groupCohomology.map S.subtype (projSubgroup S A) i))) := by
  sorry

end OMA.S_mo_306063

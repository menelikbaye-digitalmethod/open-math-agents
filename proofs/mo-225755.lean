import OMAStatements.S_mo_225755
import Mathlib

open OMA.S_mo_225755
open scoped TensorProduct

section Helpers

private lemma map_ιMulti {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (k : ℕ) (v : Fin k → M) :
    ExteriorAlgebra.map f (ExteriorAlgebra.ιMulti R k v) =
      ExteriorAlgebra.ιMulti R k (f ∘ v) := by
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 1
  ext i
  simp

private lemma map_basis_of_orderEmb {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℚ M₁]
    [AddCommGroup M₂] [Module ℚ M₂] {k l : ℕ}
    (b₁ : Module.Basis (Fin k) ℚ M₁) (b₂ : Module.Basis (Fin l) ℚ M₂)
    (e : Fin k ↪o Fin l) (f : M₁ →ₗ[ℚ] M₂) (hf : ∀ i, f (b₁ i) = b₂ (e i))
    (s : Finset (Fin k)) :
    ExteriorAlgebra.map f (b₁.ExteriorAlgebra s) =
      b₂.ExteriorAlgebra (s.map e.toEmbedding) := by
  rw [ExteriorAlgebra.basis_apply_ofCard b₁ (n := s.card) rfl,
    ExteriorAlgebra.basis_apply_ofCard b₂ (n := s.card) (Finset.card_map _)]
  simp only [ExteriorAlgebra.ιMulti_family]
  rw [map_ιMulti]
  congr 1
  ext j
  simp only [Function.comp_apply, hf]
  congr 1
  have hmem : ∀ i : Fin s.card,
      e (Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard (rfl : s.card = s.card)) i) ∈
        s.map e.toEmbedding := fun i => by
    rw [Finset.mem_map]
    refine ⟨_, ?_, rfl⟩
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact Finset.orderEmbOfFin_mem s rfl i
  have hmono : StrictMono (fun i : Fin s.card =>
      e (Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard (rfl : s.card = s.card)) i)) :=
    e.strictMono.comp (Set.powersetCard.ofFinEmbEquiv.symm _).strictMono
  have huniq := Finset.orderEmbOfFin_unique (s := s.map e.toEmbedding) (Finset.card_map _)
    hmem hmono
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact congrFun huniq j

private noncomputable def extMulLinearMap (V W : Type) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] :
    ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ W →ₗ[ℚ] ExteriorAlgebra ℚ (V × W) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b =>
            ExteriorAlgebra.map (LinearMap.inl ℚ V W) a *
              ExteriorAlgebra.map (LinearMap.inr ℚ V W) b
          map_add' := fun b₁ b₂ => by rw [map_add, mul_add]
          map_smul' := fun r b => by simp [Algebra.mul_smul_comm] }
      map_add' := fun a₁ a₂ => by ext b; simp [map_add, add_mul]
      map_smul' := fun r a => by ext b; simp [Algebra.smul_mul_assoc] }

@[simp]
private lemma extMulLinearMap_tmul {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (a : ExteriorAlgebra ℚ V) (b : ExteriorAlgebra ℚ W) :
    extMulLinearMap V W (a ⊗ₜ[ℚ] b) =
      ExteriorAlgebra.map (LinearMap.inl ℚ V W) a *
        ExteriorAlgebra.map (LinearMap.inr ℚ V W) b :=
  rfl

private def finsetProdEquiv (m d : ℕ) :
    Finset (Fin m) × Finset (Fin d) ≃ Finset (Fin (m + d)) where
  toFun p := p.1.map (Fin.castAddEmb d) ∪ p.2.map (Fin.natAddEmb m)
  invFun u :=
    (Finset.univ.filter fun i => Fin.castAdd d i ∈ u,
     Finset.univ.filter fun j => Fin.natAdd m j ∈ u)
  left_inv p := by
    apply Prod.ext
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      constructor
      · rintro (⟨i', hi', h⟩ | ⟨j, _, h⟩)
        · have : i' = i := Fin.ext (by simpa using congrArg Fin.val h)
          rwa [← this]
        · have h1 : (Fin.castAdd d i).val < m := i.isLt
          have h2 : m ≤ (Fin.natAdd m j).val := Nat.le_add_right m j.val
          omega
      · intro hi
        exact Or.inl ⟨i, hi, rfl⟩
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      constructor
      · rintro (⟨i, _, h⟩ | ⟨j', hj', h⟩)
        · have h1 : (Fin.castAdd d i).val < m := i.isLt
          have h2 : m ≤ (Fin.natAdd m j).val := Nat.le_add_right m j.val
          omega
        · have hv := congrArg Fin.val h
          simp only [Fin.val_natAdd] at hv
          have : j' = j := Fin.ext (by omega)
          rwa [← this]
      · intro hj
        exact Or.inr ⟨j, hj, rfl⟩
  right_inv u := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
    · intro hx
      by_cases hlt : x.val < m
      · left
        have heq : Fin.castAdd d ⟨x.val, hlt⟩ = x := Fin.ext rfl
        exact ⟨⟨x.val, hlt⟩, by rwa [heq], heq⟩
      · right
        have heq : Fin.natAdd m ⟨x.val - m, by omega⟩ = x := by
          ext; simp only [Fin.val_natAdd]; omega
        exact ⟨⟨x.val - m, by omega⟩, by rwa [heq], heq⟩

private noncomputable def mulLinearEquiv {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ V] [Module.Finite ℚ W] :
    ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ W ≃ₗ[ℚ] ExteriorAlgebra ℚ (V × W) := by
  let m := Module.finrank ℚ V
  let d := Module.finrank ℚ W
  let bV : Module.Basis (Fin m) ℚ V := Module.finBasis ℚ V
  let bW : Module.Basis (Fin d) ℚ W := Module.finBasis ℚ W
  let bVW : Module.Basis (Fin (m + d)) ℚ (V × W) := (bV.prod bW).reindex finSumFinEquiv
  have hcast : ∀ i : Fin m, LinearMap.inl ℚ V W (bV i) = bVW (Fin.castAddOrderEmb d i) := by
    intro i
    simp [bVW]
  have hnat : ∀ j : Fin d, LinearMap.inr ℚ V W (bW j) = bVW (Fin.natAddOrderEmb m j) := by
    intro j
    simp [bVW]
  have hdisj : ∀ p : Finset (Fin m) × Finset (Fin d),
      Disjoint (p.1.map (Fin.castAddEmb d)) (p.2.map (Fin.natAddEmb m)) := by
    intro p
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨j, _, h⟩
    have h1 : (Fin.castAdd d i).val < m := i.isLt
    have h2 : m ≤ (Fin.natAdd m j).val := Nat.le_add_right m j.val
    simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply] at h
    omega
  let sgn : Finset (Fin m) × Finset (Fin d) → ℚˣ := fun p =>
    Units.map (Int.castRingHom ℚ).toMonoidHom
      (Set.powersetCard.permOfDisjoint
        (s := Set.powersetCard.ofCard (rfl : (p.1.map (Fin.castAddEmb d)).card = _))
        (t := Set.powersetCard.ofCard (rfl : (p.2.map (Fin.natAddEmb m)).card = _))
        (hdisj p)).sign
  let bTarget : Module.Basis (Finset (Fin m) × Finset (Fin d)) ℚ (ExteriorAlgebra ℚ (V × W)) :=
    (bVW.ExteriorAlgebra.reindex (finsetProdEquiv m d).symm).unitsSMul sgn
  let bDom : Module.Basis (Finset (Fin m) × Finset (Fin d)) ℚ
      (ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ W) :=
    bV.ExteriorAlgebra.tensorProduct bW.ExteriorAlgebra
  have hagree : extMulLinearMap V W = (bDom.equiv bTarget (Equiv.refl _)).toLinearMap := by
    apply bDom.ext
    intro p
    rcases p with ⟨s, t⟩
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply]
    simp only [bDom, Module.Basis.tensorProduct_apply, extMulLinearMap_tmul]
    rw [map_basis_of_orderEmb bV bVW (Fin.castAddOrderEmb d) (LinearMap.inl ℚ V W) hcast s,
      map_basis_of_orderEmb bW bVW (Fin.natAddOrderEmb m) (LinearMap.inr ℚ V W) hnat t]
    let s' : Set.powersetCard (Fin (m + d)) (s.map (Fin.castAddEmb d)).card :=
      Set.powersetCard.ofCard rfl
    let t' : Set.powersetCard (Fin (m + d)) (t.map (Fin.natAddEmb m)).card :=
      Set.powersetCard.ofCard rfl
    have hdisj' : Disjoint s'.val t'.val := hdisj (s, t)
    have hmul := ExteriorAlgebra.basis_mul_of_disjoint bVW s' t' hdisj'
    have hdisjU : (Set.powersetCard.disjUnion hdisj').val = finsetProdEquiv m d (s, t) := by
      ext x
      simp [Set.powersetCard.disjUnion, finsetProdEquiv, s', t']
    have hs_eq : s.map (Fin.castAddOrderEmb d).toEmbedding = s'.val := rfl
    have ht_eq : t.map (Fin.natAddOrderEmb m).toEmbedding = t'.val := rfl
    rw [hs_eq, ht_eq, hmul, hdisjU]
    simp only [bTarget, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply,
      Equiv.symm_symm, sgn, Units.smul_def, Units.coe_map]
    exact (Int.cast_smul_eq_zsmul ℚ
      (Equiv.Perm.sign (Set.powersetCard.permOfDisjoint hdisj') : ℤ) _).symm
  exact LinearEquiv.ofBijective (extMulLinearMap V W) (by
    rw [hagree]
    exact (bDom.equiv bTarget (Equiv.refl _)).bijective)

private def zeroSumSubmodule (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ) :
    Submodule ℚ (Fin n → V) where
  carrier := {x | ∑ i : Fin n, x i = 0}
  add_mem' {a b} ha hb := by
    change ∑ i : Fin n, (a i + b i) = 0
    rw [Finset.sum_add_distrib]
    change ∑ i : Fin n, a i = 0 at ha
    change ∑ i : Fin n, b i = 0 at hb
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' r x hx := by
    change ∑ i : Fin n, r • x i = 0
    rw [← Finset.smul_sum]
    change ∑ i : Fin n, x i = 0 at hx
    rw [hx, smul_zero]

private def permZeroSum (V : Type) [AddCommGroup V] [Module ℚ V] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    zeroSumSubmodule V n →ₗ[ℚ] zeroSumSubmodule V n where
  toFun x := ⟨permLinearMap V σ x.1, by
    change ∑ i : Fin n, x.1 (σ⁻¹ i) = 0
    rw [Equiv.sum_comp σ⁻¹ x.1]
    exact x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def decompEquiv (V : Type) [AddCommGroup V] [Module ℚ V]
    {n : ℕ} (hn : 1 ≤ n) :
    (V × zeroSumSubmodule V n) ≃ₗ[ℚ] (Fin n → V) where
  toFun p := diagLinearMap V n p.1 + p.2.1
  map_add' p q := by ext i; simp [diagLinearMap]; abel
  map_smul' r p := by ext i; simp [diagLinearMap, smul_add]
  invFun x :=
    ((n : ℚ)⁻¹ • ∑ i : Fin n, x i,
     ⟨x - diagLinearMap V n ((n : ℚ)⁻¹ • ∑ i : Fin n, x i), by
       change ∑ j : Fin n, (x j - (n : ℚ)⁻¹ • ∑ i : Fin n, x i) = 0
       rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
         ← Nat.cast_smul_eq_nsmul ℚ n, smul_smul,
         mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul, sub_self]⟩)
  left_inv p := by
    rcases p with ⟨v, ⟨w, hw⟩⟩
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : ∑ i : Fin n, (diagLinearMap V n v + w) i = (n : ℚ) • v := by
      simp only [Pi.add_apply, diagLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℚ n]
      rw [show ∑ x : Fin n, w x = 0 from hw, add_zero]
    ext
    · simp only [hsum, smul_smul, inv_mul_cancel₀ hnQ, one_smul]
    · simp only [hsum, smul_smul, inv_mul_cancel₀ hnQ, one_smul, add_sub_cancel_left]
  right_inv x := by
    ext i
    simp [diagLinearMap]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_225755.main := by
  classical
  intro V _ _ _ n hn
  let _ : Module (ExteriorAlgebra ℚ V) (supersymPower V n) := supersymModule V n
  let W := zeroSumSubmodule V n
  have : Module.Finite ℚ W := inferInstance
  let e : (V × W) ≃ₗ[ℚ] (Fin n → V) := decompEquiv V hn
  let eAlg : ExteriorAlgebra ℚ (V × W) ≃ₐ[ℚ] ExteriorAlgebra ℚ (Fin n → V) :=
    AlgEquiv.ofAlgHom (ExteriorAlgebra.map e.toLinearMap)
      (ExteriorAlgebra.map e.symm.toLinearMap)
      (by
        rw [ExteriorAlgebra.map_comp_map]
        have : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x => e.apply_symm_apply x
        rw [this, ExteriorAlgebra.map_id])
      (by
        rw [ExteriorAlgebra.map_comp_map]
        have : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x => e.symm_apply_apply x
        rw [this, ExteriorAlgebra.map_id])
  let Φ : ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ W ≃ₗ[ℚ] ExteriorAlgebra ℚ (Fin n → V) :=
    mulLinearEquiv.trans eAlg.toLinearEquiv
  have hΦ_tmul : ∀ (a : ExteriorAlgebra ℚ V) (b : ExteriorAlgebra ℚ W),
      Φ (a ⊗ₜ[ℚ] b) =
        ExteriorAlgebra.map (diagLinearMap V n) a * ExteriorAlgebra.map W.subtype b := by
    intro a b
    have hmul : mulLinearEquiv (a ⊗ₜ[ℚ] b) =
        ExteriorAlgebra.map (LinearMap.inl ℚ V W) a *
          ExteriorAlgebra.map (LinearMap.inr ℚ V W) b := by
      simp [mulLinearEquiv]
    change ExteriorAlgebra.map e.toLinearMap (mulLinearEquiv (a ⊗ₜ[ℚ] b)) = _
    rw [hmul, map_mul]
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map]
    have hinl : e.toLinearMap.comp (LinearMap.inl ℚ V W) = diagLinearMap V n := by
      ext v i; simp [e, decompEquiv, diagLinearMap]
    have hinr : e.toLinearMap.comp (LinearMap.inr ℚ V W) = W.subtype := by
      ext w i; simp [e, decompEquiv, diagLinearMap]
    rw [hinl, hinr]
  have hΦ_perm : ∀ (σ : Equiv.Perm (Fin n)) (y : ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ W),
      ExteriorAlgebra.map (permLinearMap V σ) (Φ y) =
        Φ (TensorProduct.map LinearMap.id (ExteriorAlgebra.map (permZeroSum V σ)).toLinearMap y) := by
    intro σ y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, AlgHom.coe_toLinearMap,
        hΦ_tmul, map_mul]
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
        ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map,
        ExteriorAlgebra.map_comp_map]
      have h1 : (permLinearMap V σ).comp (diagLinearMap V n) = diagLinearMap V n := by
        ext v i; rfl
      have h2 : (permLinearMap V σ).comp W.subtype = W.subtype.comp (permZeroSum V σ) := by
        ext w i; rfl
      rw [h1, h2]
  let U : Submodule ℚ (ExteriorAlgebra ℚ W) :=
    { carrier := {w | ∀ σ : Equiv.Perm (Fin n), ExteriorAlgebra.map (permZeroSum V σ) w = w}
      add_mem' := fun {a b} ha hb σ => by simp [map_add, ha σ, hb σ]
      zero_mem' := fun σ => map_zero _
      smul_mem' := fun r a ha σ => by simp [map_smul, ha σ] }
  let bU := Module.Basis.ofVectorSpace ℚ U
  let K := Module.Basis.ofVectorSpaceIndex ℚ U
  let basisEl : K → supersymPower V n := fun k =>
    ⟨ExteriorAlgebra.map W.subtype (bU k).1, fun σ => by
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      have h2 : (permLinearMap V σ).comp W.subtype = W.subtype.comp (permZeroSum V σ) := by
        ext w i; rfl
      rw [h2, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, (bU k).2 σ]⟩
  let Ψ : (K →₀ ExteriorAlgebra ℚ V) →ₗ[ExteriorAlgebra ℚ V] supersymPower V n :=
    Finsupp.linearCombination (ExteriorAlgebra ℚ V) basisEl
  have hΨ_Φ : ∀ f : K →₀ ExteriorAlgebra ℚ V,
      Φ.symm (Ψ f).1 = ∑ k ∈ f.support, f k ⊗ₜ[ℚ] (bU k).1 := by
    intro f
    apply Φ.injective
    rw [LinearEquiv.apply_symm_apply, map_sum]
    simp only [Ψ, Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hΦ_tmul]
    rfl
  let m := Module.finrank ℚ V
  let bV : Module.Basis (Fin m) ℚ V := Module.finBasis ℚ V
  let bR : Module.Basis (Finset (Fin m)) ℚ (ExteriorAlgebra ℚ V) := bV.ExteriorAlgebra
  let proj : Finset (Fin m) → (ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ W) →ₗ[ℚ]
      ExteriorAlgebra ℚ W := fun s =>
    (TensorProduct.lid ℚ (ExteriorAlgebra ℚ W)).toLinearMap.comp
      (TensorProduct.map (bR.coord s) LinearMap.id)
  have hproj_tmul : ∀ s a b, proj s (a ⊗ₜ[ℚ] b) = (bR.repr a s) • b := fun s a b => by
    simp [proj]
  have hrecon : ∀ y : ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ W,
      y = ∑ s : Finset (Fin m), (bR s) ⊗ₜ[ℚ] (proj s y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      rw [← hy₁, ← hy₂]
    | tmul a b =>
      calc
        a ⊗ₜ[ℚ] b = (∑ s : Finset (Fin m), (bR.repr a s) • bR s) ⊗ₜ[ℚ] b := by
          rw [bR.sum_repr a]
        _ = ∑ s : Finset (Fin m), ((bR.repr a s) • bR s) ⊗ₜ[ℚ] b := by
          rw [TensorProduct.sum_tmul]
        _ = ∑ s : Finset (Fin m), (bR s) ⊗ₜ[ℚ] (proj s (a ⊗ₜ[ℚ] b)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hproj_tmul, TensorProduct.smul_tmul]
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h0 : ∑ k ∈ f.support, f k ⊗ₜ[ℚ] (bU k).1 = 0 := by
      rw [← hΨ_Φ f, hf]; simp
    ext k
    apply bR.repr.injective
    ext s
    simp only [Finsupp.zero_apply, map_zero]
    have hps := congrArg (proj s) h0
    rw [map_zero, map_sum] at hps
    simp only [hproj_tmul] at hps
    have hlin : LinearIndependent ℚ (fun k : K => (bU k).1) :=
      bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
    rw [linearIndependent_iff'] at hlin
    by_cases hk : k ∈ f.support
    · exact hlin f.support (fun j => bR.repr (f j) s) hps k hk
    · rw [Finsupp.notMem_support_iff.mp hk, map_zero, Finsupp.zero_apply]
  have hΨ_surj : Function.Surjective Ψ := by
    intro x
    let y : ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ W := Φ.symm x.1
    have hy_inv : ∀ σ : Equiv.Perm (Fin n),
        TensorProduct.map LinearMap.id (ExteriorAlgebra.map (permZeroSum V σ)).toLinearMap y = y := by
      intro σ
      apply Φ.injective
      rw [← hΦ_perm σ y, LinearEquiv.apply_symm_apply]
      exact x.2 σ
    have hw_mem : ∀ s : Finset (Fin m), proj s y ∈ U := by
      intro s σ
      have hcomm : ∀ z : ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ W,
          ExteriorAlgebra.map (permZeroSum V σ) (proj s z) =
            proj s (TensorProduct.map LinearMap.id
              (ExteriorAlgebra.map (permZeroSum V σ)).toLinearMap z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
        | tmul a b => simp [hproj_tmul, map_smul]
      rw [hcomm y, hy_inv σ]
    let f : K →₀ ExteriorAlgebra ℚ V :=
      ∑ s : Finset (Fin m),
        (bU.repr ⟨proj s y, hw_mem s⟩).mapRange (fun q : ℚ => q • bR s) (by simp)
    refine ⟨f, ?_⟩
    apply Subtype.ext
    apply Φ.symm.injective
    have hfx : Φ.symm (Ψ f).1 = ∑ s : Finset (Fin m), (bR s) ⊗ₜ[ℚ] (proj s y) := by
      rw [hΨ_Φ f]
      have hstep : ∀ (t : Finset (Finset (Fin m))) (g : Finset (Fin m) → (K →₀ ExteriorAlgebra ℚ V)),
          (∑ k ∈ (∑ s ∈ t, g s).support, (∑ s ∈ t, g s) k ⊗ₜ[ℚ] (bU k).1) =
            ∑ s ∈ t, ∑ k ∈ (g s).support, (g s) k ⊗ₜ[ℚ] (bU k).1 := by
        intro t g
        let L : (K →₀ ExteriorAlgebra ℚ V) →+
            ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ W :=
          { toFun := fun h => h.sum fun k r => r ⊗ₜ[ℚ] (bU k).1
            map_zero' := Finsupp.sum_zero_index
            map_add' := fun h₁ h₂ => Finsupp.sum_add_index' (fun _ => TensorProduct.zero_tmul _ _)
              (fun _ _ _ => TensorProduct.add_tmul _ _ _) }
        exact map_sum L g t
      rw [hstep]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hmap : ∀ c : K →₀ ℚ,
          (∑ k ∈ (c.mapRange (fun q : ℚ => q • bR s) (by simp)).support,
              (c.mapRange (fun q : ℚ => q • bR s) (by simp) k) ⊗ₜ[ℚ] (bU k).1) =
            (bR s) ⊗ₜ[ℚ] (∑ k ∈ c.support, c k • (bU k).1) := by
        intro c
        rw [TensorProduct.tmul_sum]
        have hsub : (c.mapRange (fun q : ℚ => q • bR s) (by simp)).support ⊆ c.support :=
          Finsupp.support_mapRange
        rw [Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Finsupp.mapRange_apply, TensorProduct.smul_tmul]
        · intro k _ hk
          rw [Finsupp.notMem_support_iff.mp hk, TensorProduct.zero_tmul]
      rw [hmap]
      congr 1
      have hrepr := bU.linearCombination_repr ⟨proj s y, hw_mem s⟩
      have hval := congrArg Subtype.val hrepr
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum,
        AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hval
    rw [hfx, ← hrecon y]
  exact Module.Free.of_equiv (LinearEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩)

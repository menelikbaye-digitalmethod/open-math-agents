import OMAStatements.S_mo_109672

/-!
# Proof of MathOverflow 109672: Question on bigraded modules

Proves both claims from MathOverflow 109672:
(1) The slice functor `M ↦ M^(n)` from bigraded `S`-modules to graded
    `R`-modules is additive and preserves exact sequences, injections, and
    surjections by projecting witness preimages onto their `n`-slice.
(2) The graded `R`-module isomorphisms
    `S(-a, -b)^(n) ≅ S^(n - b)(-a) ≅ ⨁_{∑ a_j = n - b} R(-∑ a_j p_j - a)`
    via degree reindexing and splitting `S = k[X_1..X_r, T_1..T_s] ≃ R[T_1..T_s]`.
-/

open CategoryTheory
open scoped DirectSum

namespace OMA.P_mo_109672

open OMA.S_mo_109672

noncomputable section

open Classical

private lemma gradedHom_eq_of_toLinearMap {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι]
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {G : ι → σ} {M N : GradedMod G}
    {f g : GradedHom M N} (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f; cases g; cases h; rfl

private lemma sliceFunctor_additive (k : Type) [Field k] (r : ℕ) {s : ℕ} (p : Fin s → ℕ)
    (n : ℤ) : (sliceFunctor k r p n).Additive where
  map_add := gradedHom_eq_of_toLinearMap (LinearMap.ext fun _ => rfl)

private lemma exists_slice_preimage {k : Type} [Field k] {r s : ℕ} {p : Fin s → ℕ} {n : ℤ}
    {M N : GradedMod (gradeSG k r p)} (φ : M ⟶ N)
    (x : SliceCarrier k r p N n) {y : M.Carrier} (hy : φ y = x.1) :
    ∃ y' : SliceCarrier k r p M n, (sliceFunctor k r p n).map φ y' = x := by
  let z := DirectSum.decompose M.grade y
  let S1 : Finset (ℤ × ℤ) := z.support.filter (fun uv : ℤ × ℤ => uv.2 = n)
  let S2 : Finset (ℤ × ℤ) := z.support.filter (fun uv : ℤ × ℤ => uv.2 ≠ n)
  let y1 : M.Carrier := ∑ uv ∈ S1, (z uv : M.Carrier)
  let y2 : M.Carrier := ∑ uv ∈ S2, (z uv : M.Carrier)
  have hy_decomp : y = y1 + y2 := by
    have hsum := (DirectSum.sum_support_decompose M.grade y).symm
    have hpart := (Finset.sum_filter_add_sum_filter_not z.support (fun uv : ℤ × ℤ => uv.2 = n)
      (fun uv => (z uv : M.Carrier))).symm
    exact hsum.trans hpart
  have hy1_mem : y1 ∈ sliceAddSubgroup M n := by
    intro u v hv
    let eval : (⨁ uv : ℤ × ℤ, ↥(M.grade uv)) →+ ↥(M.grade (u, v)) :=
      { toFun := fun w => w (u, v), map_zero' := rfl, map_add' := fun _ _ => rfl }
    change eval (DirectSum.decompose M.grade y1) = 0
    dsimp [y1]
    rw [DirectSum.decompose_sum, map_sum]
    apply Finset.sum_eq_zero
    intro uv huv
    have huvn : uv.2 = n := (Finset.mem_filter.mp huv).2
    rw [DirectSum.decompose_coe M.grade (z uv)]
    have hne : (u, v) ≠ uv := fun heq => hv ((congrArg Prod.snd heq).trans huvn)
    exact DirectSum.of_eq_of_ne _ _ _ hne
  have hφy1_mem : φ y1 ∈ sliceAddSubgroup N n :=
    ((sliceMap k r p n φ) ⟨y1, hy1_mem⟩).2
  have hφy2_eq : φ y2 = x.1 - φ y1 := by
    have h1 : φ.toLinearMap (y1 + y2) = x.1 := hy_decomp ▸ hy
    rw [map_add φ.toLinearMap] at h1
    exact eq_sub_of_add_eq' h1
  have hφy2_zero : φ y2 = 0 := by
    have hdec : DirectSum.decompose N.grade (φ y2) = 0 := by
      refine DFinsupp.ext fun ⟨u, v⟩ => ?_
      by_cases hvn : v = n
      · subst hvn
        let eval : (⨁ uv : ℤ × ℤ, ↥(N.grade uv)) →+ ↥(N.grade (u, v)) :=
          { toFun := fun w => w (u, v), map_zero' := rfl, map_add' := fun _ _ => rfl }
        change eval (DirectSum.decompose N.grade (φ.toLinearMap (∑ uv ∈ S2, (z uv : M.Carrier)))) = 0
        rw [map_sum, DirectSum.decompose_sum, map_sum]
        apply Finset.sum_eq_zero
        intro uv huv
        have huvne : uv.2 ≠ v := (Finset.mem_filter.mp huv).2
        have hmem : φ.toLinearMap (z uv : M.Carrier) ∈ N.grade uv := φ.map_grade uv _ (z uv).2
        rw [DirectSum.decompose_coe N.grade ⟨_, hmem⟩]
        have hne : (u, v) ≠ uv := fun heq => huvne (congrArg Prod.snd heq).symm
        exact DirectSum.of_eq_of_ne _ _ _ hne
      · rw [hφy2_eq]
        exact (sliceAddSubgroup N n).sub_mem x.2 hφy1_mem u v hvn
    calc φ y2 = DirectSum.coeAddMonoidHom N.grade (DirectSum.decompose N.grade (φ y2)) :=
          (DirectSum.Decomposition.left_inv (φ y2)).symm
      _ = DirectSum.coeAddMonoidHom N.grade 0 := by rw [hdec]
      _ = 0 := map_zero _
  refine ⟨⟨y1, hy1_mem⟩, Subtype.ext ?_⟩
  change φ y1 = x.1
  calc φ y1 = φ y1 + φ y2 := by rw [hφy2_zero, add_zero]
    _ = φ (y1 + y2) := (map_add φ.toLinearMap y1 y2).symm
    _ = x.1 := hy_decomp ▸ hy

private lemma sliceFunctor_preserves (k : Type) [Field k] (r : ℕ) {s : ℕ} (p : Fin s → ℕ)
    (n : ℤ) :
    (∀ {M₁ M₂ M₃ : GradedMod (gradeSG k r p)} (φ : M₁ ⟶ M₂) (ψ : M₂ ⟶ M₃),
      Function.Exact φ ψ →
        Function.Exact ((sliceFunctor k r p n).map φ) ((sliceFunctor k r p n).map ψ)) ∧
    (∀ {M₁ M₂ : GradedMod (gradeSG k r p)} (φ : M₁ ⟶ M₂),
      (Function.Injective φ → Function.Injective ((sliceFunctor k r p n).map φ)) ∧
      (Function.Surjective φ → Function.Surjective ((sliceFunctor k r p n).map φ))) := by
  refine ⟨?_, ?_⟩
  · intro M₁ M₂ M₃ φ ψ hex x
    constructor
    · intro hx
      have hψ : ψ x.1 = 0 := congrArg Subtype.val hx
      obtain ⟨y, hy⟩ := (hex x.1).mp hψ
      exact exists_slice_preimage φ x hy
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      exact (hex (φ y.1)).mpr ⟨y.1, rfl⟩
  · intro M₁ M₂ φ
    refine ⟨fun hφ x₁ x₂ hx => Subtype.ext (hφ (congrArg Subtype.val hx)), ?_⟩
    intro hφ x
    obtain ⟨y, hy⟩ := hφ x.1
    exact exists_slice_preimage φ x hy

private lemma slice_twist_iso (k : Type) [Field k] (r : ℕ) {s : ℕ} (p : Fin s → ℕ)
    (a b n : ℤ) :
    let SMod : GradedMod (gradeSG k r p) := GradedMod.self (gradeSG k r p)
    Nonempty
      ((sliceFunctor k r p n).obj (GradedMod.twist SMod (-a, -b)) ≅
        GradedMod.twist ((sliceFunctor k r p (n - b)).obj SMod) (-a)) := by
  intro SMod
  let M1 := GradedMod.twist SMod (-a, -b)
  have h12 : ∀ {m : PolyS k r s},
      m ∈ sliceAddSubgroup M1 n → m ∈ sliceAddSubgroup SMod (n - b) := by
    intro m hm u v hv
    let eval : (⨁ d : ℤ × ℤ, ↥(SMod.grade d)) →+ ↥(SMod.grade (u, v)) :=
      { toFun := fun w => w (u, v), map_zero' := rfl, map_add' := fun _ _ => rfl }
    let mS : SMod.Carrier := m
    let m1 : M1.Carrier := m
    change eval (DirectSum.decompose SMod.grade mS) = 0
    have hm_dec : mS =
        ∑ d ∈ (DirectSum.decompose M1.grade m1).support,
          (id ((DirectSum.decompose M1.grade m1 d).1) : SMod.Carrier) :=
      (DirectSum.sum_support_decompose M1.grade m1).symm
    conv_lhs => rw [hm_dec]
    rw [DirectSum.decompose_sum, map_sum]
    apply Finset.sum_eq_zero
    intro d hd
    have hdn : d.2 = n := by
      by_contra hne
      exact (DFinsupp.mem_support_iff.mp hd) (hm d.1 d.2 hne)
    have hmem : (id ((DirectSum.decompose M1.grade m1 d).1) : SMod.Carrier) ∈
        SMod.grade (d.1 - a, n - b) := by
      have h' := (DirectSum.decompose M1.grade m1 d).2
      change ((DirectSum.decompose M1.grade m1 d).1 : PolyS k r s) ∈
        SMod.grade (d + (-a, -b)) at h'
      have heq : d + (-a, -b) = (d.1 - a, n - b) := by
        ext <;> simp [sub_eq_add_neg, hdn]
      exact heq ▸ h'
    rw [DirectSum.decompose_coe SMod.grade ⟨_, hmem⟩]
    have hne : (u, v) ≠ (d.1 - a, n - b) := fun heq => hv (congrArg Prod.snd heq)
    exact DirectSum.of_eq_of_ne _ _ _ hne
  have h21 : ∀ {m : PolyS k r s},
      m ∈ sliceAddSubgroup SMod (n - b) → m ∈ sliceAddSubgroup M1 n := by
    intro m hm u v hv
    let eval : (⨁ d : ℤ × ℤ, ↥(M1.grade d)) →+ ↥(M1.grade (u, v)) :=
      { toFun := fun w => w (u, v), map_zero' := rfl, map_add' := fun _ _ => rfl }
    let mS : SMod.Carrier := m
    let m1 : M1.Carrier := m
    change eval (DirectSum.decompose M1.grade m1) = 0
    have hm_dec : m1 =
        ∑ d ∈ (DirectSum.decompose SMod.grade mS).support,
          (id ((DirectSum.decompose SMod.grade mS d).1) : M1.Carrier) :=
      (DirectSum.sum_support_decompose SMod.grade mS).symm
    conv_lhs => rw [hm_dec]
    rw [DirectSum.decompose_sum, map_sum]
    apply Finset.sum_eq_zero
    intro d hd
    have hdn : d.2 = n - b := by
      by_contra hne
      exact (DFinsupp.mem_support_iff.mp hd) (hm d.1 d.2 hne)
    have hmem : (id ((DirectSum.decompose SMod.grade mS d).1) : M1.Carrier) ∈
        M1.grade (d.1 + a, n) := by
      change ((DirectSum.decompose SMod.grade mS d).1 : PolyS k r s) ∈
        SMod.grade ((d.1 + a, n) + (-a, -b))
      have heq : d = (d.1 + a, n) + (-a, -b) := by
        ext <;> simp [hdn, sub_eq_add_neg]
      exact heq ▸ (DirectSum.decompose SMod.grade mS d).2
    rw [DirectSum.decompose_coe M1.grade ⟨_, hmem⟩]
    have hne : (u, v) ≠ (d.1 + a, n) := fun heq => hv (congrArg Prod.snd heq)
    exact DirectSum.of_eq_of_ne _ _ _ hne
  let fwd : (sliceFunctor k r p n).obj M1 ⟶
      GradedMod.twist ((sliceFunctor k r p (n - b)).obj SMod) (-a) :=
    { toLinearMap :=
        { toFun := fun x => ⟨x.1, h12 x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_grade := fun u x hx => by
        change x.1 ∈ SMod.grade (u + (-a), n - b)
        have heq : (u, n) + (-a, -b) = (u + (-a), n - b) := by
          ext <;> simp [sub_eq_add_neg]
        exact heq ▸ hx }
  let bwd : GradedMod.twist ((sliceFunctor k r p (n - b)).obj SMod) (-a) ⟶
      (sliceFunctor k r p n).obj M1 :=
    { toLinearMap :=
        { toFun := fun y => ⟨y.1, h21 y.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_grade := fun u y hy => by
        change y.1 ∈ SMod.grade ((u, n) + (-a, -b))
        have heq : (u + (-a), n - b) = (u, n) + (-a, -b) := by
          ext <;> simp [sub_eq_add_neg]
        exact heq ▸ hy }
  exact ⟨⟨fwd, bwd,
    gradedHom_eq_of_toLinearMap (LinearMap.ext fun _ => Subtype.ext rfl),
    gradedHom_eq_of_toLinearMap (LinearMap.ext fun _ => Subtype.ext rfl)⟩⟩

private def splitRS (k : Type) [Field k] (r s : ℕ) :
    PolyS k r s ≃ₐ[k] MvPolynomial (Fin s) (PolyR k r) :=
  (MvPolynomial.renameEquiv k (Equiv.sumComm (Fin r) (Fin s))).trans
    (MvPolynomial.sumAlgEquiv k (Fin s) (Fin r))

private lemma splitRS_embedRS (k : Type) [Field k] (r s : ℕ) (q : PolyR k r) :
    splitRS k r s (embedRS k r s q) = MvPolynomial.C q := by
  have h1 : (MvPolynomial.renameEquiv k (Equiv.sumComm (Fin r) (Fin s))).toAlgHom.comp
      (MvPolynomial.rename Sum.inl) = MvPolynomial.rename Sum.inr := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have h2 : (splitRS k r s).toAlgHom.comp (MvPolynomial.rename Sum.inl) =
      IsScalarTower.toAlgHom k (PolyR k r) (MvPolynomial (Fin s) (PolyR k r)) := by
    calc (splitRS k r s).toAlgHom.comp (MvPolynomial.rename Sum.inl)
        = (MvPolynomial.sumAlgEquiv k (Fin s) (Fin r)).toAlgHom.comp
            ((MvPolynomial.renameEquiv k (Equiv.sumComm (Fin r) (Fin s))).toAlgHom.comp
              (MvPolynomial.rename Sum.inl)) := rfl
      _ = (MvPolynomial.sumAlgEquiv k (Fin s) (Fin r)).toAlgHom.comp
            (MvPolynomial.rename Sum.inr) := by rw [h1]
      _ = IsScalarTower.toAlgHom k (PolyR k r) (MvPolynomial (Fin s) (PolyR k r)) :=
            MvPolynomial.sumAlgEquiv_comp_rename_inr k (Fin s) (Fin r)
  have hq := congrArg (fun φ : PolyR k r →ₐ[k] MvPolynomial (Fin s) (PolyR k r) => φ q) h2
  simpa [embedRS, algebraMap_apply] using hq

private lemma splitRS_rename_inr (k : Type) [Field k] (r s : ℕ) (q : MvPolynomial (Fin s) k) :
    splitRS k r s (MvPolynomial.rename Sum.inr q) = MvPolynomial.map MvPolynomial.C q := by
  have h1 : (MvPolynomial.renameEquiv k (Equiv.sumComm (Fin r) (Fin s))).toAlgHom.comp
      (MvPolynomial.rename Sum.inr) = MvPolynomial.rename Sum.inl := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  have h2 : (splitRS k r s).toAlgHom.comp (MvPolynomial.rename Sum.inr) =
      MvPolynomial.mapAlgHom (Algebra.ofId k (PolyR k r)) := by
    calc (splitRS k r s).toAlgHom.comp (MvPolynomial.rename Sum.inr)
        = (MvPolynomial.sumAlgEquiv k (Fin s) (Fin r)).toAlgHom.comp
            ((MvPolynomial.renameEquiv k (Equiv.sumComm (Fin r) (Fin s))).toAlgHom.comp
              (MvPolynomial.rename Sum.inr)) := rfl
      _ = (MvPolynomial.sumAlgEquiv k (Fin s) (Fin r)).toAlgHom.comp
            (MvPolynomial.rename Sum.inl) := by rw [h1]
      _ = MvPolynomial.mapAlgHom (Algebra.ofId k (PolyR k r)) :=
            MvPolynomial.sumAlgEquiv_comp_rename_inl k (Fin s) (Fin r)
  exact congrArg (fun φ : MvPolynomial (Fin s) k →ₐ[k] MvPolynomial (Fin s) (PolyR k r) => φ q) h2

private lemma splitRS_monomial_join (k : Type) [Field k] (r s : ℕ)
    (e₁ : Fin r →₀ ℕ) (e₂ : Fin s →₀ ℕ) (c : k) :
    splitRS k r s (MvPolynomial.monomial (e₁.mapDomain Sum.inl + e₂.mapDomain Sum.inr) c) =
      MvPolynomial.monomial e₂ (MvPolynomial.monomial e₁ c) := by
  have hsplit : MvPolynomial.monomial (e₁.mapDomain Sum.inl + e₂.mapDomain Sum.inr) c =
      embedRS k r s (MvPolynomial.monomial e₁ c) *
        MvPolynomial.rename Sum.inr (MvPolynomial.monomial e₂ (1 : k)) := by
    change MvPolynomial.monomial (e₁.mapDomain Sum.inl + e₂.mapDomain Sum.inr) c =
      MvPolynomial.rename Sum.inl (MvPolynomial.monomial e₁ c) *
        MvPolynomial.rename Sum.inr (MvPolynomial.monomial e₂ (1 : k))
    rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul,
      mul_one]
  rw [hsplit, map_mul, splitRS_embedRS, splitRS_rename_inr,
    MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one]

private lemma join_inj {r s : ℕ} {a₁ a₁' : Fin r →₀ ℕ} {a₂ a₂' : Fin s →₀ ℕ}
    (h : a₁.mapDomain (Sum.inl : Fin r → Fin r ⊕ Fin s) + a₂.mapDomain Sum.inr =
      a₁'.mapDomain Sum.inl + a₂'.mapDomain Sum.inr) : a₁ = a₁' ∧ a₂ = a₂' := by
  constructor
  · ext i
    have hi := Finsupp.ext_iff.mp h (Sum.inl i)
    simpa [Finsupp.mapDomain_apply, Sum.inl_injective, Finsupp.mapDomain_of_notMem_range] using hi
  · ext j
    have hj := Finsupp.ext_iff.mp h (Sum.inr j)
    simpa [Finsupp.mapDomain_apply, Sum.inr_injective, Finsupp.mapDomain_of_notMem_range] using hj

private lemma d_split {r s : ℕ} (d : Fin r ⊕ Fin s →₀ ℕ) :
    d = (d.comapDomain Sum.inl Sum.inl_injective.injOn).mapDomain Sum.inl +
        (d.comapDomain Sum.inr Sum.inr_injective.injOn).mapDomain Sum.inr := by
  ext x
  cases x with
  | inl i => simp [Finsupp.mapDomain_apply, Sum.inl_injective, Finsupp.mapDomain_of_notMem_range]
  | inr j => simp [Finsupp.mapDomain_apply, Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]

private lemma splitRS_coeff_join (k : Type) [Field k] (r s : ℕ)
    (P : PolyS k r s) (e₁ : Fin r →₀ ℕ) (e₂ : Fin s →₀ ℕ) :
    ((splitRS k r s P).coeff e₂).coeff e₁ =
      P.coeff (e₁.mapDomain Sum.inl + e₂.mapDomain Sum.inr) := by
  have hP : P = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) := MvPolynomial.as_sum P
  conv_lhs => rw [hP]
  conv_rhs => rw [hP]
  simp only [map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro d _
  nth_rw 1 [d_split d]
  rw [splitRS_monomial_join, MvPolynomial.coeff_monomial]
  by_cases h2 : d.comapDomain Sum.inr Sum.inr_injective.injOn = e₂ <;>
    by_cases h1 : d.comapDomain Sum.inl Sum.inl_injective.injOn = e₁
  · have hd : e₁.mapDomain Sum.inl + e₂.mapDomain Sum.inr = d := by
      rw [← h1, ← h2, ← d_split d]
    simp [h1, h2, hd, MvPolynomial.coeff_monomial]
  · have hne : d ≠ e₁.mapDomain Sum.inl + e₂.mapDomain Sum.inr := fun heq =>
      h1 (join_inj (heq.symm.trans (d_split d))).1.symm
    simp [h1, h2, hne, MvPolynomial.coeff_monomial]
  · have hne : d ≠ e₁.mapDomain Sum.inl + e₂.mapDomain Sum.inr := fun heq =>
      h2 (join_inj (heq.symm.trans (d_split d))).2.symm
    simp [h2, hne, MvPolynomial.coeff_monomial]
  · have hne : d ≠ e₁.mapDomain Sum.inl + e₂.mapDomain Sum.inr := fun heq =>
      h2 (join_inj (heq.symm.trans (d_split d))).2.symm
    simp [h2, hne, MvPolynomial.coeff_monomial]

private lemma weight_join (r : ℕ) {s : ℕ} (p : Fin s → ℕ)
    (e₁ : Fin r →₀ ℕ) (e₂ : Fin s →₀ ℕ) :
    Finsupp.weight (weightS r p) (e₁.mapDomain Sum.inl + e₂.mapDomain Sum.inr) =
      (Finsupp.weight (weightR r) e₁ + ∑ j : Fin s, (e₂ j : ℤ) * (p j : ℤ),
        ∑ j : Fin s, (e₂ j : ℤ)) := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_smul]),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp),
    Finsupp.sum_fintype _ _ (fun _ => by simp),
    Finsupp.sum_fintype _ _ (fun _ => by simp)]
  ext
  · simp [Prod.fst_sum, weightS, weightR, mul_comm]
  · simp [Prod.snd_sum, weightS]

private lemma splitRS_mem_gradeSG (k : Type) [Field k] (r : ℕ) {s : ℕ} (p : Fin s → ℕ)
    (P : PolyS k r s) (u v : ℤ) :
    P ∈ gradeSG k r p (u, v) ↔
      ∀ e : Fin s →₀ ℕ,
        ((splitRS k r s P).coeff e ∈ gradeRG k r (u - ∑ j, (e j : ℤ) * (p j : ℤ))) ∧
        ((splitRS k r s P).coeff e ≠ 0 → ∑ j, (e j : ℤ) = v) := by
  unfold gradeSG gradeRG
  simp only [MvPolynomial.mem_weightedHomogeneousSubmodule]
  constructor
  · intro hP e₂
    refine ⟨?_, ?_⟩
    · intro e₁ hne
      have hPne : P.coeff (e₁.mapDomain Sum.inl + e₂.mapDomain Sum.inr) ≠ 0 := by
        rw [← splitRS_coeff_join]; exact hne
      have hw := hP hPne
      rw [weight_join] at hw
      exact eq_sub_of_add_eq (congrArg Prod.fst hw)
    · intro hne
      obtain ⟨e₁, he₁⟩ := MvPolynomial.support_nonempty.mpr hne
      have hne' : ((splitRS k r s P).coeff e₂).coeff e₁ ≠ 0 :=
        MvPolynomial.mem_support_iff.mp he₁
      have hPne : P.coeff (e₁.mapDomain Sum.inl + e₂.mapDomain Sum.inr) ≠ 0 := by
        rw [← splitRS_coeff_join]; exact hne'
      have hw := hP hPne
      rw [weight_join] at hw
      exact congrArg Prod.snd hw
  · intro h d hd
    rw [d_split d] at hd ⊢
    have hcoeff : ((splitRS k r s P).coeff
        (d.comapDomain Sum.inr Sum.inr_injective.injOn)).coeff
        (d.comapDomain Sum.inl Sum.inl_injective.injOn) ≠ 0 := by
      rw [splitRS_coeff_join]; exact hd
    have hne₂ : (splitRS k r s P).coeff (d.comapDomain Sum.inr Sum.inr_injective.injOn) ≠ 0 := by
      intro h0
      rw [h0, MvPolynomial.coeff_zero] at hcoeff
      exact hcoeff rfl
    have hspec := h (d.comapDomain Sum.inr Sum.inr_injective.injOn)
    rw [weight_join]
    ext
    · exact add_eq_of_eq_sub (hspec.1 hcoeff)
    · exact hspec.2 hne₂

private lemma slice_directSum_iso (k : Type) [Field k] (r : ℕ) {s : ℕ} (p : Fin s → ℕ)
    (a b n : ℤ) :
    let SMod : GradedMod (gradeSG k r p) := GradedMod.self (gradeSG k r p)
    let RMod : GradedMod (gradeRG k r) := GradedMod.self (gradeRG k r)
    Nonempty
      (GradedMod.twist ((sliceFunctor k r p (n - b)).obj SMod) (-a) ≅
        GradedMod.directSum (fun c : {c : Fin s → ℕ // ∑ j, (c j : ℤ) = n - b} =>
          GradedMod.twist RMod (- ∑ j, (c.1 j : ℤ) * (p j : ℤ) - a))) := by
  intro SMod RMod
  let Idx := { c : Fin s → ℕ // ∑ j, (c j : ℤ) = n - b }
  have hIdxFin : Finite Idx := by
    by_cases hnb : 0 ≤ n - b
    · let N := (n - b).toNat
      have hinj : Function.Injective (fun c : Idx => fun j : Fin s =>
          (⟨c.1 j, by
            have hle : (c.1 j : ℤ) ≤ ∑ i, (c.1 i : ℤ) :=
              Finset.single_le_sum (fun i _ => Nat.cast_nonneg (c.1 i)) (Finset.mem_univ j)
            omega⟩ : Fin (N + 1))) := by
        intro c₁ c₂ h
        ext j
        exact congrArg Fin.val (congrFun h j)
      exact Finite.of_injective _ hinj
    · have : IsEmpty Idx :=
        ⟨fun c => hnb (c.2 ▸ Finset.sum_nonneg fun i _ => Nat.cast_nonneg _)⟩
      exact Finite.of_subsingleton
  let : Fintype Idx := Fintype.ofFinite Idx
  let e₀ (c : Idx) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm c.1
  let LHS := GradedMod.twist ((sliceFunctor k r p (n - b)).obj SMod) (-a)
  let RHS := GradedMod.directSum (fun c : Idx =>
    GradedMod.twist RMod (- ∑ j, (c.1 j : ℤ) * (p j : ℤ) - a))
  let valLHS (y : LHS.Carrier) : PolyS k r s := (y : SliceCarrier k r p SMod (n - b)).1
  have hm_slice_coeff : ∀ {m : PolyS k r s}, m ∈ sliceAddSubgroup SMod (n - b) →
      ∀ e : Fin s →₀ ℕ, (splitRS k r s m).coeff e ≠ 0 → ∑ j, (e j : ℤ) = n - b := by
    intro m hm e hne
    let mS : SMod.Carrier := m
    have hm_dec : m = ∑ uv ∈ (DirectSum.decompose SMod.grade mS).support,
        (id ((DirectSum.decompose SMod.grade mS uv).1) : PolyS k r s) :=
      (DirectSum.sum_support_decompose SMod.grade mS).symm
    have hex : ∃ uv ∈ (DirectSum.decompose SMod.grade mS).support,
        (splitRS k r s (id ((DirectSum.decompose SMod.grade mS uv).1) : PolyS k r s)).coeff e ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      rw [hm_dec, map_sum, MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero hall
    rcases hex with ⟨uv, huv, huvne⟩
    have huv_n : uv.2 = n - b := by
      by_contra hv
      exact (DFinsupp.mem_support_iff.mp huv) (hm uv.1 uv.2 hv)
    have hmem : (id ((DirectSum.decompose SMod.grade mS uv).1) : PolyS k r s) ∈
        gradeSG k r p uv :=
      (DirectSum.decompose SMod.grade mS uv).2
    have hspec := (splitRS_mem_gradeSG k r p _ uv.1 uv.2).mp hmem e
    exact (hspec.2 huvne).trans huv_n
  have hpiece_mem : ∀ (c : Idx) (q : PolyR k r),
      (splitRS k r s).symm (MvPolynomial.monomial (e₀ c) q) ∈ sliceAddSubgroup SMod (n - b) := by
    intro c q u v hv
    let eval : (⨁ d : ℤ × ℤ, ↥(SMod.grade d)) →+ ↥(SMod.grade (u, v)) :=
      { toFun := fun w => w (u, v), map_zero' := rfl, map_add' := fun _ _ => rfl }
    change eval (DirectSum.decompose SMod.grade
      (id ((splitRS k r s).symm (MvPolynomial.monomial (e₀ c) q)) : SMod.Carrier)) = 0
    have hq_dec : q = ∑ d ∈ (DirectSum.decompose (gradeRG k r) q).support,
        (DirectSum.decompose (gradeRG k r) q d : PolyR k r) :=
      (DirectSum.sum_support_decompose (gradeRG k r) q).symm
    have hlin : (id ((splitRS k r s).symm (MvPolynomial.monomial (e₀ c) q)) : SMod.Carrier) =
        ∑ d ∈ (DirectSum.decompose (gradeRG k r) q).support,
          (id ((splitRS k r s).symm
            (MvPolynomial.monomial (e₀ c) (DirectSum.decompose (gradeRG k r) q d : PolyR k r))) :
            SMod.Carrier) := by
      change (splitRS k r s).symm (MvPolynomial.monomial (e₀ c) q) = _
      have hm1 : MvPolynomial.monomial (e₀ c) q =
          ∑ d ∈ (DirectSum.decompose (gradeRG k r) q).support,
            MvPolynomial.monomial (e₀ c) (DirectSum.decompose (gradeRG k r) q d : PolyR k r) := by
        conv_lhs => rw [hq_dec]
        exact map_sum (MvPolynomial.monomial (e₀ c)) _ _
      rw [hm1, map_sum (splitRS k r s).symm]
      rfl
    rw [hlin, DirectSum.decompose_sum, map_sum]
    apply Finset.sum_eq_zero
    intro d _
    have hmd : (id ((splitRS k r s).symm
        (MvPolynomial.monomial (e₀ c) (DirectSum.decompose (gradeRG k r) q d : PolyR k r))) :
        SMod.Carrier) ∈
        SMod.grade (d + ∑ j, (c.1 j : ℤ) * (p j : ℤ), n - b) := by
      change (splitRS k r s).symm
        (MvPolynomial.monomial (e₀ c) (DirectSum.decompose (gradeRG k r) q d : PolyR k r)) ∈
        gradeSG k r p (d + ∑ j, (c.1 j : ℤ) * (p j : ℤ), n - b)
      rw [splitRS_mem_gradeSG, AlgEquiv.apply_symm_apply]
      intro e
      rw [MvPolynomial.coeff_monomial]
      split_ifs with he
      · subst he
        refine ⟨?_, fun _ => by simpa [e₀] using c.2⟩
        simp [e₀, add_sub_cancel_right]
      · exact ⟨(gradeRG k r _).zero_mem, fun h0 => absurd rfl h0⟩
    rw [DirectSum.decompose_coe SMod.grade ⟨_, hmd⟩]
    have hne : (u, v) ≠ (d + ∑ j, (c.1 j : ℤ) * (p j : ℤ), n - b) :=
      fun heq => hv (congrArg Prod.snd heq)
    exact DirectSum.of_eq_of_ne _ _ _ hne
  let dsOf (c : Idx) (q : PolyR k r) : ⨁ _ : Idx, PolyR k r :=
    DirectSum.lof (PolyR k r) Idx (fun _ : Idx => PolyR k r) c q
  let fwdToDS : LHS.Carrier → ⨁ _ : Idx, PolyR k r :=
    fun y => ∑ c : Idx, dsOf c ((splitRS k r s (valLHS y)).coeff (e₀ c))
  let fwdLM : LHS.Carrier →ₗ[PolyR k r] RHS.Carrier :=
    { toFun := fun y => (fwdToDS y : RHS.Carrier)
      map_add' := fun y₁ y₂ => by
        show (fwdToDS (y₁ + y₂) : ⨁ _ : Idx, PolyR k r) =
          (fwdToDS y₁ : ⨁ _ : Idx, PolyR k r) + (fwdToDS y₂ : ⨁ _ : Idx, PolyR k r)
        dsimp [fwdToDS, dsOf]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hy : valLHS (y₁ + y₂) = valLHS y₁ + valLHS y₂ := rfl
        rw [hy, map_add, MvPolynomial.coeff_add, map_add]
      map_smul' := fun q y => by
        show (fwdToDS (q • y) : ⨁ _ : Idx, PolyR k r) =
          q • (fwdToDS y : ⨁ _ : Idx, PolyR k r)
        dsimp [fwdToDS]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hy : valLHS (q • y) = embedRS k r s q * valLHS y := rfl
        rw [hy, map_mul, splitRS_embedRS, MvPolynomial.coeff_C_mul]
        exact map_smul (DirectSum.lof (PolyR k r) Idx (fun _ : Idx => PolyR k r) c)
          q ((splitRS k r s (valLHS y)).coeff (e₀ c)) }
  let fwd : LHS ⟶ RHS :=
    { toLinearMap := fwdLM
      map_grade := fun u y hy c => by
        change valLHS y ∈ SMod.grade (u + (-a), n - b) at hy
        change valLHS y ∈ gradeSG k r p (u + (-a), n - b) at hy
        have hspec := (splitRS_mem_gradeSG k r p (valLHS y) (u + (-a)) (n - b)).mp hy (e₀ c)
        have hval : (fwdToDS y) c = (splitRS k r s (valLHS y)).coeff (e₀ c) := by
          dsimp [fwdToDS, dsOf]
          rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single c]
          · simp [DirectSum.lof_eq_of]
          · intro c' _ hc'
            rw [DirectSum.lof_eq_of]
            exact DirectSum.of_eq_of_ne _ _ _ hc'.symm
          · intro hc; exact absurd (Finset.mem_univ c) hc
        change ((fwdToDS y) c) ∈
          gradeRG k r (u + (- ∑ j, (c.1 j : ℤ) * (p j : ℤ) - a))
        rw [hval]
        have heq : u + (-a) - ∑ j, (e₀ c j : ℤ) * (p j : ℤ) =
            u + (- ∑ j, (c.1 j : ℤ) * (p j : ℤ) - a) := by
          have he₀ : ∀ j, e₀ c j = c.1 j := fun j =>
            congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply c.1) j
          simp only [he₀]
          ring
        exact heq ▸ hspec.1 }
  let bwdPiece (c : Idx) : PolyR k r →ₗ[PolyR k r] LHS.Carrier :=
    { toFun := fun q =>
        (⟨(splitRS k r s).symm (MvPolynomial.monomial (e₀ c) q),
          hpiece_mem c q⟩ : SliceCarrier k r p SMod (n - b))
      map_add' := fun q₁ q₂ => Subtype.ext (by
        change (splitRS k r s).symm (MvPolynomial.monomial (e₀ c) (q₁ + q₂)) =
          (splitRS k r s).symm (MvPolynomial.monomial (e₀ c) q₁) +
          (splitRS k r s).symm (MvPolynomial.monomial (e₀ c) q₂)
        rw [map_add (MvPolynomial.monomial (e₀ c)) q₁ q₂, map_add])
      map_smul' := fun r' q => Subtype.ext (by
        change (splitRS k r s).symm (MvPolynomial.monomial (e₀ c) (r' * q)) =
          embedRS k r s r' * (splitRS k r s).symm (MvPolynomial.monomial (e₀ c) q)
        rw [← MvPolynomial.C_mul_monomial, map_mul]
        congr 1
        have hC := splitRS_embedRS k r s r'
        rw [← hC, AlgEquiv.symm_apply_apply]) }
  let bwdDS : (⨁ _ : Idx, PolyR k r) →ₗ[PolyR k r] LHS.Carrier :=
    DirectSum.toModule (PolyR k r) Idx LHS.Carrier bwdPiece
  let bwdLM : RHS.Carrier →ₗ[PolyR k r] LHS.Carrier :=
    { toFun := fun z => bwdDS z
      map_add' := fun z₁ z₂ => bwdDS.map_add z₁ z₂
      map_smul' := fun r' z => bwdDS.map_smul r' z }
  let toDS (z : RHS.Carrier) : ⨁ _ : Idx, PolyR k r := z
  have hbwd_sum : ∀ z : RHS.Carrier,
      valLHS (bwdDS (toDS z)) =
        ∑ c ∈ (toDS z).support, valLHS (bwdPiece c (toDS z c)) := by
    intro z
    have hz1 : bwdDS (toDS z) = ∑ c ∈ (toDS z).support, bwdDS (dsOf c (toDS z c)) := by
      have h := (DirectSum.sum_support_of (toDS z)).symm
      conv_lhs => rw [h, map_sum]
      rfl
    have hsum_val : ∀ (s' : Finset Idx) (g : Idx → LHS.Carrier),
        valLHS (∑ c ∈ s', g c) = ∑ c ∈ s', valLHS (g c) := fun s' g =>
      map_sum ({ toFun := valLHS, map_zero' := rfl, map_add' := fun _ _ => rfl } :
        LHS.Carrier →+ PolyS k r s) g s'
    rw [hz1, hsum_val]
    refine Finset.sum_congr rfl fun c _ => ?_
    change valLHS (bwdDS (DirectSum.lof (PolyR k r) Idx (fun _ : Idx => PolyR k r) c (toDS z c))) =
      valLHS (bwdPiece c (toDS z c))
    rw [DirectSum.toModule_lof]
  let bwd : RHS ⟶ LHS :=
    { toLinearMap := bwdLM
      map_grade := fun u z hz => by
        change valLHS (bwdDS (toDS z)) ∈ SMod.grade (u + (-a), n - b)
        change valLHS (bwdDS (toDS z)) ∈ gradeSG k r p (u + (-a), n - b)
        rw [hbwd_sum z]
        apply (gradeSG k r p (u + (-a), n - b)).sum_mem
        intro c _
        change (splitRS k r s).symm (MvPolynomial.monomial (e₀ c) (toDS z c)) ∈
          gradeSG k r p (u + (-a), n - b)
        rw [splitRS_mem_gradeSG, AlgEquiv.apply_symm_apply]
        intro e
        rw [MvPolynomial.coeff_monomial]
        split_ifs with he
        · subst he
          refine ⟨?_, fun _ => by simpa [e₀] using c.2⟩
          have hzc := hz c
          change toDS z c ∈ gradeRG k r (u + (- ∑ j, (c.1 j : ℤ) * (p j : ℤ) - a)) at hzc
          have heq : u + (-a) - ∑ j, (e₀ c j : ℤ) * (p j : ℤ) =
              u + (- ∑ j, (c.1 j : ℤ) * (p j : ℤ) - a) := by
            have he₀ : ∀ j, e₀ c j = c.1 j := fun j =>
              congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply c.1) j
            simp only [he₀]
            ring
          exact heq ▸ hzc
        · exact ⟨(gradeRG k r _).zero_mem, fun h0 => absurd rfl h0⟩ }
  refine ⟨⟨fwd, bwd, ?_, ?_⟩⟩
  · apply gradedHom_eq_of_toLinearMap
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    apply (splitRS k r s).injective
    have hval : valLHS (bwdDS (fwdToDS y)) = ∑ c : Idx,
        (splitRS k r s).symm
          (MvPolynomial.monomial (e₀ c) ((splitRS k r s (valLHS y)).coeff (e₀ c))) := by
      dsimp [fwdToDS]
      rw [map_sum]
      have hsum_val : ∀ (s' : Finset Idx) (g : Idx → LHS.Carrier),
          valLHS (∑ c ∈ s', g c) = ∑ c ∈ s', valLHS (g c) := fun s' g =>
        map_sum ({ toFun := valLHS, map_zero' := rfl, map_add' := fun _ _ => rfl } :
          LHS.Carrier →+ PolyS k r s) g s'
      rw [hsum_val]
      refine Finset.sum_congr rfl fun c _ => ?_
      change valLHS (bwdDS (DirectSum.lof (PolyR k r) Idx (fun _ : Idx => PolyR k r) c
        ((splitRS k r s (valLHS y)).coeff (e₀ c)))) = _
      rw [DirectSum.toModule_lof]
      rfl
    change splitRS k r s (valLHS (bwdDS (fwdToDS y))) = splitRS k r s (valLHS y)
    rw [hval, map_sum]
    simp_rw [AlgEquiv.apply_symm_apply]
    refine MvPolynomial.ext _ _ fun e => ?_
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases he : ∑ j, (e j : ℤ) = n - b
    · let c : Idx := ⟨e, he⟩
      rw [Finset.sum_eq_single c]
      · simp [e₀, c]
      · intro c' _ hc'
        rw [if_neg]
        intro hce
        apply hc'
        apply Subtype.ext
        ext j
        have := Finsupp.ext_iff.mp hce j
        simpa [e₀, c] using this
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · rw [Finset.sum_eq_zero]
      · symm
        by_contra hne
        exact he (hm_slice_coeff (y : SliceCarrier k r p SMod (n - b)).2 e hne)
      · intro c _
        rw [if_neg]
        intro hce
        apply he
        have hc2 := c.2
        rw [← hce]
        simpa [e₀] using hc2
  · apply gradedHom_eq_of_toLinearMap
    apply LinearMap.ext
    intro z
    show ((fwdToDS (bwdDS (toDS z)) : ⨁ _ : Idx, PolyR k r) : RHS.Carrier) = (toDS z : RHS.Carrier)
    refine DFinsupp.ext fun c => ?_
    have hval : (fwdToDS (bwdDS (toDS z))) c =
        (splitRS k r s (valLHS (bwdDS (toDS z)))).coeff (e₀ c) := by
      dsimp [fwdToDS, dsOf]
      rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single c]
      · simp [DirectSum.lof_eq_of]
      · intro c' _ hc'
        rw [DirectSum.lof_eq_of]
        exact DirectSum.of_eq_of_ne _ _ _ hc'.symm
      · intro hc; exact absurd (Finset.mem_univ c) hc
    rw [hval, hbwd_sum z, map_sum, MvPolynomial.coeff_sum]
    by_cases hcsupp : c ∈ (toDS z).support
    · rw [Finset.sum_eq_single c]
      · change (splitRS k r s ((splitRS k r s).symm
          (MvPolynomial.monomial (e₀ c) (toDS z c)))).coeff (e₀ c) = toDS z c
        rw [AlgEquiv.apply_symm_apply, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro c' _ hc'
        change (splitRS k r s ((splitRS k r s).symm
          (MvPolynomial.monomial (e₀ c') (toDS z c')))).coeff (e₀ c) = 0
        rw [AlgEquiv.apply_symm_apply, MvPolynomial.coeff_monomial, if_neg]
        intro hce
        apply hc'
        apply Subtype.ext
        ext j
        have := Finsupp.ext_iff.mp hce j
        simpa [e₀] using this
      · intro hc; exact absurd hcsupp hc
    · have hz0 : toDS z c = 0 := by
        by_contra hne
        exact hcsupp (DFinsupp.mem_support_iff.mpr hne)
      rw [hz0]
      apply Finset.sum_eq_zero
      intro c' hc'
      have hne : c' ≠ c := fun h => hcsupp (h ▸ hc')
      change (splitRS k r s ((splitRS k r s).symm
        (MvPolynomial.monomial (e₀ c') (toDS z c')))).coeff (e₀ c) = 0
      rw [AlgEquiv.apply_symm_apply, MvPolynomial.coeff_monomial, if_neg]
      intro hce
      apply hne
      apply Subtype.ext
      ext j
      have := Finsupp.ext_iff.mp hce j
      simpa [e₀] using this

theorem main_proved : type_of% @OMA.S_mo_109672.main := by
  intro k _ r s f hf
  let p : Fin s → ℕ := fun j => (f j).totalDegree
  refine ⟨fun n => ⟨sliceFunctor_additive k r p n, sliceFunctor_preserves k r p n⟩, ?_⟩
  intro a b n
  exact ⟨slice_twist_iso k r p a b n, slice_directSum_iso k r p a b n⟩

end

end OMA.P_mo_109672

theorem OMA.solution : type_of% @OMA.S_mo_109672.main :=
  OMA.P_mo_109672.main_proved

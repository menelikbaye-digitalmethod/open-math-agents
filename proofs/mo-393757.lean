import OMAStatements.S_mo_393757

open OMA.S_mo_393757

namespace OMA.P_mo_393757

private def repLinearEquiv {k G V : Type} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (g : G) : V ≃ₗ[k] V where
  toFun := ρ g
  invFun := ρ g⁻¹
  left_inv := ρ.inv_self_apply g
  right_inv := ρ.self_inv_apply g
  map_add' := (ρ g).map_add
  map_smul' := (ρ g).map_smul

private noncomputable def assocBaseTriv {k X G V : Type} [Field k] [Group G]
    [AddCommGroup V] [Module k V]
    (P : PrincipalBundle X G) (x : X) (ρ : Representation k G V) :
    AssocFiber P x ρ ≃ₗ[k] V where
  toFun := assocFiberEquivBase P x ρ
  invFun := (assocFiberEquivBase P x ρ).symm
  left_inv := (assocFiberEquivBase P x ρ).left_inv
  right_inv := (assocFiberEquivBase P x ρ).right_inv
  map_add' a b := by
    change (assocFiberEquivBase P x ρ)
      ((assocFiberEquivBase P x ρ).symm
        (assocFiberEquivBase P x ρ a + assocFiberEquivBase P x ρ b)) = _
    simp
  map_smul' c a := by
    change (assocFiberEquivBase P x ρ)
      ((assocFiberEquivBase P x ρ).symm (c • assocFiberEquivBase P x ρ a)) = _
    simp

private noncomputable def assocTriv {k X G V : Type} [Field k] [Group G]
    [AddCommGroup V] [Module k V]
    (P : PrincipalBundle X G) (x : X) (ρ : Representation k G V)
    (p : P.total) (hp : P.proj p = x) :
    AssocFiber P x ρ ≃ₗ[k] V :=
  (assocBaseTriv P x ρ).trans
    (repLinearEquiv ρ (Classical.choose (P.fiber_trans
      (Classical.choose (P.proj_surj x)) p
      ((Classical.choose_spec (P.proj_surj x)).trans hp.symm)))⁻¹)

private lemma assocTriv_mk {k X G V : Type} [Field k] [Group G]
    [AddCommGroup V] [Module k V]
    (P : PrincipalBundle X G) (x : X) (ρ : Representation k G V)
    (p : P.total) (hp : P.proj p = x) (v : V) :
    assocTriv P x ρ p hp (assocMk P x ρ p hp v) = v := by
  have h : assocFiberEquivBase P x ρ (assocMk P x ρ p hp v) =
      ρ (Classical.choose (P.fiber_trans (Classical.choose (P.proj_surj x)) p
        ((Classical.choose_spec (P.proj_surj x)).trans hp.symm))) v := rfl
  change (ρ _) (assocFiberEquivBase P x ρ (assocMk P x ρ p hp v)) = v
  rw [h]
  exact ρ.inv_self_apply _ v

private lemma assocTriv_symm_apply {k X G V : Type} [Field k] [Group G]
    [AddCommGroup V] [Module k V]
    (P : PrincipalBundle X G) (x : X) (ρ : Representation k G V)
    (p : P.total) (hp : P.proj p = x) (v : V) :
    (assocTriv P x ρ p hp).symm v = assocMk P x ρ p hp v := by
  apply (assocTriv P x ρ p hp).injective
  rw [LinearEquiv.apply_symm_apply, assocTriv_mk]

private lemma assocMk_act {k X G V : Type} [Field k] [Group G]
    [AddCommGroup V] [Module k V]
    (P : PrincipalBundle X G) (x : X) (ρ : Representation k G V)
    (p : P.total) (hp : P.proj p = x) (g : G) (v : V) :
    assocMk P x ρ (P.act p g) (by rw [P.proj_act, hp]) v = assocMk P x ρ p hp (ρ g v) := by
  apply Quotient.sound
  exact ⟨g⁻¹, by rw [P.act_mul, mul_inv_cancel, P.act_one], ρ.inv_self_apply g v⟩

private noncomputable def lineCoordEquiv {k V : Type} [Field k]
    [AddCommGroup V] [Module k V] (hdim : Module.finrank k V = 1)
    (e : V) (he : e ≠ 0) : k ≃ₗ[k] V :=
  letI : FiniteDimensional k V :=
    FiniteDimensional.of_finrank_pos (by rw [hdim]; exact Nat.one_pos)
  let f : k →ₗ[k] V := LinearMap.toSpanSingleton k V e
  have hinj : Function.Injective f := by
    intro a b hab
    have h0 : (a - b) • e = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hab
    rcases smul_eq_zero.mp h0 with hsub | he0
    · exact sub_eq_zero.mp hsub
    · exact absurd he0 he
  have hfin : Module.finrank k (LinearMap.range f) = Module.finrank k V := by
    rw [LinearMap.finrank_range_of_inj hinj, CommSemiring.finrank_self, hdim]
  have htop : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq hfin
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp htop
  LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

private lemma lineCoordEquiv_apply {k V : Type} [Field k]
    [AddCommGroup V] [Module k V] (hdim : Module.finrank k V = 1)
    (e : V) (he : e ≠ 0) (a : k) :
    lineCoordEquiv hdim e he a = a • e :=
  rfl

private noncomputable def mulEquiv1D {k V : Type} [Field k]
    [AddCommGroup V] [Module k V] (hdim : Module.finrank k V = 1)
    (e : V) (he : e ≠ 0) : TensorProduct k V V ≃ₗ[k] V :=
  let c := lineCoordEquiv hdim e he
  ((TensorProduct.congr c.symm c.symm).trans (TensorProduct.lid k k)).trans c

private lemma mulEquiv1D_tmul {k V : Type} [Field k]
    [AddCommGroup V] [Module k V] (hdim : Module.finrank k V = 1)
    (e : V) (he : e ≠ 0) (a b : k) :
    mulEquiv1D hdim e he (TensorProduct.tmul k (a • e) (b • e)) = (a * b) • e := by
  dsimp [mulEquiv1D]
  have ha : (lineCoordEquiv hdim e he).symm (a • e) = a := by
    apply (lineCoordEquiv hdim e he).injective
    rw [LinearEquiv.apply_symm_apply, lineCoordEquiv_apply]
  have hb : (lineCoordEquiv hdim e he).symm (b • e) = b := by
    apply (lineCoordEquiv hdim e he).injective
    rw [LinearEquiv.apply_symm_apply, lineCoordEquiv_apply]
  rw [ha, hb, lineCoordEquiv_apply]

private lemma mulEquiv1D_equivariant {k G G' V : Type} [Field k] [Group G] [Group G']
    [AddCommGroup V] [Module k V] (hdim : Module.finrank k V = 1)
    (e : V) (he : e ≠ 0)
    (ρ : Representation k G V) (ρ' : Representation k G' V)
    (hcomm : ∀ (g : G) (g' : G') (v : V), ρ g (ρ' g' v) = ρ' g' (ρ g v))
    (g : G) (g' : G') (t : TensorProduct k V V) :
    mulEquiv1D hdim e he (extTensorRep ρ ρ' (g, g') t) =
      commutingMulRep ρ ρ' hcomm (g, g') (mulEquiv1D hdim e he t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul u v =>
    let c := lineCoordEquiv hdim e he
    obtain ⟨a, rfl⟩ := c.surjective u
    obtain ⟨b, rfl⟩ := c.surjective v
    obtain ⟨c1, hc1⟩ := c.surjective (ρ g e)
    obtain ⟨c2, hc2⟩ := c.surjective (ρ' g' e)
    have hc1' : ρ g e = c1 • e := hc1.symm
    have hc2' : ρ' g' e = c2 • e := hc2.symm
    change mulEquiv1D hdim e he (TensorProduct.tmul k (ρ g (a • e)) (ρ' g' (b • e))) =
      ρ g (ρ' g' (mulEquiv1D hdim e he (TensorProduct.tmul k (a • e) (b • e))))
    rw [map_smul, map_smul, hc1', hc2', smul_smul, smul_smul, mulEquiv1D_tmul, mulEquiv1D_tmul,
      map_smul, map_smul, hc2', map_smul, hc1', smul_smul, smul_smul]
    congr 1
    ring

end OMA.P_mo_393757

theorem OMA.solution : type_of% @OMA.S_mo_393757.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k X G G' V W _ _ _ _ _ _ _ P P' ρ ρ'
    let p₀ : ∀ x : X, P.total := fun x => Classical.choose (P.proj_surj x)
    let hp₀ : ∀ x : X, P.proj (p₀ x) = x := fun x => Classical.choose_spec (P.proj_surj x)
    let p'₀ : ∀ x : X, P'.total := fun x => Classical.choose (P'.proj_surj x)
    let hp'₀ : ∀ x : X, P'.proj (p'₀ x) = x := fun x => Classical.choose_spec (P'.proj_surj x)
    let q₀ : ∀ x : X, (fiberProduct P P').total :=
      fun x => ⟨(p₀ x, p'₀ x), (hp₀ x).trans (hp'₀ x).symm⟩
    let hq₀ : ∀ x : X, (fiberProduct P P').proj (q₀ x) = x := hp₀
    let ψ : ∀ x : X,
        TensorProduct k (AssocFiber P x ρ) (AssocFiber P' x ρ') ≃ₗ[k]
          AssocFiber (fiberProduct P P') x (extTensorRep ρ ρ') :=
      fun x =>
        (TensorProduct.congr (OMA.P_mo_393757.assocTriv P x ρ (p₀ x) (hp₀ x))
          (OMA.P_mo_393757.assocTriv P' x ρ' (p'₀ x) (hp'₀ x))).trans
          (OMA.P_mo_393757.assocTriv (fiberProduct P P') x (extTensorRep ρ ρ')
            (q₀ x) (hq₀ x)).symm
    refine ⟨ψ, ?_⟩
    intro x p hp p' hp' v w
    obtain ⟨g, hg⟩ := P.fiber_trans (p₀ x) p ((hp₀ x).trans hp.symm)
    obtain ⟨g', hg'⟩ := P'.fiber_trans (p'₀ x) p' ((hp'₀ x).trans hp'.symm)
    have hq : (fiberProduct P P').act (q₀ x) (g, g') = ⟨(p, p'), hp.trans hp'.symm⟩ := by
      apply Subtype.ext
      ext <;> [exact hg; exact hg']
    have hp_eq : assocMk P x ρ p hp v = assocMk P x ρ (p₀ x) (hp₀ x) (ρ g v) := by
      have h := OMA.P_mo_393757.assocMk_act P x ρ (p₀ x) (hp₀ x) g v
      have hp'1 : P.act (p₀ x) g = p := hg
      subst hp'1
      exact h
    have hp'_eq : assocMk P' x ρ' p' hp' w = assocMk P' x ρ' (p'₀ x) (hp'₀ x) (ρ' g' w) := by
      have h := OMA.P_mo_393757.assocMk_act P' x ρ' (p'₀ x) (hp'₀ x) g' w
      have hp'2 : P'.act (p'₀ x) g' = p' := hg'
      subst hp'2
      exact h
    dsimp [ψ]
    rw [hp_eq, hp'_eq,
      OMA.P_mo_393757.assocTriv_mk, OMA.P_mo_393757.assocTriv_mk,
      OMA.P_mo_393757.assocTriv_symm_apply]
    have hact : assocMk (fiberProduct P P') x (extTensorRep ρ ρ')
        ((fiberProduct P P').act (q₀ x) (g, g')) (by rw [(fiberProduct P P').proj_act, hq₀ x])
        (TensorProduct.tmul k v w) =
        assocMk (fiberProduct P P') x (extTensorRep ρ ρ') (q₀ x) (hq₀ x)
          (TensorProduct.tmul k (ρ g v) (ρ' g' w)) :=
      OMA.P_mo_393757.assocMk_act (fiberProduct P P') x (extTensorRep ρ ρ')
        (q₀ x) (hq₀ x) (g, g') (TensorProduct.tmul k v w)
    have hact' : assocMk (fiberProduct P P') x (extTensorRep ρ ρ')
        ((fiberProduct P P').act (q₀ x) (g, g')) (by rw [(fiberProduct P P').proj_act, hq₀ x])
        (TensorProduct.tmul k v w) =
        assocMk (fiberProduct P P') x (extTensorRep ρ ρ')
          ⟨(p, p'), hp.trans hp'.symm⟩ hp (TensorProduct.tmul k v w) := by
      congr 1
    exact hact.symm.trans hact'
  · intro k X G G' V _ _ _ _ _ _ P P' ρ ρ' hcomm hdim x
    refine ⟨fun e => ?_⟩
    obtain ⟨p, hp⟩ := P.proj_surj x
    obtain ⟨p', hp'⟩ := P'.proj_surj x
    let q : (fiberProduct P P').total := ⟨(p, p'), hp.trans hp'.symm⟩
    have eL := OMA.P_mo_393757.assocTriv P x ρ p hp
    have eR := OMA.P_mo_393757.assocTriv P' x ρ' p' hp'
    have eC := OMA.P_mo_393757.assocTriv (fiberProduct P P') x (commutingMulRep ρ ρ' hcomm) q hp
    let b := Module.finBasis k V
    let b1 := b.map eL.symm
    let b2 := b.map eR.symm
    have hrank_prod : Module.finrank k (TensorProduct k (AssocFiber P x ρ) (AssocFiber P' x ρ')) =
        Module.finrank k V * Module.finrank k V := by
      rw [Module.finrank_eq_card_basis (b1.tensorProduct b2), Fintype.card_prod,
        Fintype.card_fin]
    have hrank_left : Module.finrank k (AssocFiber (fiberProduct P P') x
        (commutingMulRep ρ ρ' hcomm)) = Module.finrank k V := eC.finrank_eq
    have heq := e.finrank_eq
    rw [hrank_left, hrank_prod] at heq
    have hlt : Module.finrank k V < Module.finrank k V * Module.finrank k V := by
      nth_rw 1 [← mul_one (Module.finrank k V)]
      exact Nat.mul_lt_mul_of_pos_left hdim (Nat.lt_trans Nat.zero_lt_one hdim)
    omega
  · intro k X G G' V _ _ _ _ _ P P' ρ ρ' hcomm hdim e he
    let p₀ : ∀ x : X, P.total := fun x => Classical.choose (P.proj_surj x)
    let hp₀ : ∀ x : X, P.proj (p₀ x) = x := fun x => Classical.choose_spec (P.proj_surj x)
    let p'₀ : ∀ x : X, P'.total := fun x => Classical.choose (P'.proj_surj x)
    let hp'₀ : ∀ x : X, P'.proj (p'₀ x) = x := fun x => Classical.choose_spec (P'.proj_surj x)
    let q₀ : ∀ x : X, (fiberProduct P P').total :=
      fun x => ⟨(p₀ x, p'₀ x), (hp₀ x).trans (hp'₀ x).symm⟩
    let hq₀ : ∀ x : X, (fiberProduct P P').proj (q₀ x) = x := hp₀
    let φ : ∀ x : X,
        TensorProduct k (AssocFiber P x ρ) (AssocFiber P' x ρ') ≃ₗ[k]
          AssocFiber (fiberProduct P P') x (commutingMulRep ρ ρ' hcomm) :=
      fun x =>
        (TensorProduct.congr (OMA.P_mo_393757.assocTriv P x ρ (p₀ x) (hp₀ x))
          (OMA.P_mo_393757.assocTriv P' x ρ' (p'₀ x) (hp'₀ x))).trans
          ((OMA.P_mo_393757.mulEquiv1D hdim e he).trans
            (OMA.P_mo_393757.assocTriv (fiberProduct P P') x (commutingMulRep ρ ρ' hcomm)
              (q₀ x) (hq₀ x)).symm)
    refine ⟨φ, ?_⟩
    intro x p hp p' hp' a b
    obtain ⟨g, hg⟩ := P.fiber_trans (p₀ x) p ((hp₀ x).trans hp.symm)
    obtain ⟨g', hg'⟩ := P'.fiber_trans (p'₀ x) p' ((hp'₀ x).trans hp'.symm)
    have hq : (fiberProduct P P').act (q₀ x) (g, g') = ⟨(p, p'), hp.trans hp'.symm⟩ := by
      apply Subtype.ext
      ext <;> [exact hg; exact hg']
    have hp_eq : assocMk P x ρ p hp (a • e) = assocMk P x ρ (p₀ x) (hp₀ x) (ρ g (a • e)) := by
      have h := OMA.P_mo_393757.assocMk_act P x ρ (p₀ x) (hp₀ x) g (a • e)
      have hp'1 : P.act (p₀ x) g = p := hg
      subst hp'1
      exact h
    have hp'_eq : assocMk P' x ρ' p' hp' (b • e) =
        assocMk P' x ρ' (p'₀ x) (hp'₀ x) (ρ' g' (b • e)) := by
      have h := OMA.P_mo_393757.assocMk_act P' x ρ' (p'₀ x) (hp'₀ x) g' (b • e)
      have hp'2 : P'.act (p'₀ x) g' = p' := hg'
      subst hp'2
      exact h
    dsimp [φ]
    rw [hp_eq, hp'_eq,
      OMA.P_mo_393757.assocTriv_mk, OMA.P_mo_393757.assocTriv_mk,
      OMA.P_mo_393757.assocTriv_symm_apply]
    have heqv := OMA.P_mo_393757.mulEquiv1D_equivariant hdim e he ρ ρ' hcomm g g'
      (TensorProduct.tmul k (a • e) (b • e))
    dsimp [extTensorRep] at heqv
    rw [heqv, OMA.P_mo_393757.mulEquiv1D_tmul]
    have hact := OMA.P_mo_393757.assocMk_act (fiberProduct P P') x (commutingMulRep ρ ρ' hcomm)
      (q₀ x) (hq₀ x) (g, g') ((a * b) • e)
    rw [← hact]
    congr 1

import OMAStatements.S_mo_259123

open CategoryTheory

private lemma exists_normalized_coset_retraction {G : Type} [Group G] (S : Subgroup G) :
    ∃ ρ : G → S, ρ 1 = 1 ∧ ∀ (s : S) (g : G), ρ (s.1 * g) = s * ρ g := by
  classical
  let _ := QuotientGroup.rightRel S
  have hsurj : Function.Surjective (Quotient.mk' : G → Quotient (QuotientGroup.rightRel S)) :=
    Quotient.mk'_surjective
  let i0 := fun q => Classical.choose (hsurj q)
  have hi0 : ∀ q, Quotient.mk' (i0 q) = q := fun q => Classical.choose_spec (hsurj q)
  let i : Quotient (QuotientGroup.rightRel S) → G :=
    fun q => if q = Quotient.mk' 1 then 1 else i0 q
  have hi : ∀ q, Quotient.mk' (i q) = q := by
    intro q
    by_cases hq : q = Quotient.mk' 1
    · simp [i, hq]
    · simp [i, hq, hi0]
  have hi1 : i (Quotient.mk' 1) = 1 := by simp [i]
  have hmem : ∀ g : G, g * (i (Quotient.mk' g))⁻¹ ∈ S := fun g =>
    QuotientGroup.rightRel_apply.1 (Quotient.eq'.1 (hi (Quotient.mk' g)))
  refine ⟨fun g => ⟨g * (i (Quotient.mk' g))⁻¹, hmem g⟩, ?_, ?_⟩
  · ext
    simp [hi1]
  · intro s g
    have hmk : Quotient.mk' (s.1 * g) = Quotient.mk' g :=
      Quotient.eq'.2 (QuotientGroup.rightRel_apply.2 (by simp))
    ext
    simp [hmk, mul_assoc]

private lemma partialProd_subtype {G : Type} [Group G] (S : Subgroup G) {n : ℕ}
    (s : Fin n → S) (j : Fin (n + 1)) :
    Fin.partialProd (fun i => (s i : G)) j = ((Fin.partialProd s j : S) : G) := by
  induction j using Fin.inductionOn with
  | zero => simp
  | succ j ih =>
    simp [Fin.partialProd_succ, ih]

private lemma partialProd_inv_mul_succ {G : Type} [Group G] {n : ℕ}
    (s : Fin n → G) (i : Fin n) :
    (Fin.partialProd s i.castSucc)⁻¹ * Fin.partialProd s i.succ = s i := by
  rw [Fin.partialProd_succ, inv_mul_cancel_left]

private lemma resEval_shapiroLift {k G : Type} [CommRing k] [Group G] (S : Subgroup G)
    (A : Rep.{0} k S) (ρ : G → S) (hρ1 : ρ 1 = 1)
    (hρmul : ∀ (s : S) (g : G), ρ (s.1 * g) = s * ρ g) {n : ℕ} (φ : (Fin n → S) → A) :
    OMA.S_mo_259123.resEval S A n (OMA.S_mo_259123.shapiroLift S A ρ hρmul n φ) = φ := by
  ext s
  have hρ_coe : ∀ u : S, ρ (u : G) = u := by
    intro u
    simpa [hρ1] using hρmul u 1
  simp only [OMA.S_mo_259123.resEval, OMA.S_mo_259123.shapiroLift]
  rw [hρ1, map_one]
  change φ _ = φ s
  congr 1
  ext i
  rw [one_mul, one_mul, partialProd_subtype, partialProd_subtype, hρ_coe, hρ_coe,
    partialProd_inv_mul_succ]

private lemma resEval_d {k G : Type} [CommRing k] [Group G] (S : Subgroup G) (A : Rep.{0} k S)
    (n : ℕ) (f : (Fin n → G) → Rep.coind S.subtype A) :
    inhomogeneousCochains.d A n (OMA.S_mo_259123.resEval S A n f) =
      OMA.S_mo_259123.resEval S A (n + 1)
        (inhomogeneousCochains.d (Rep.coind S.subtype A) n f) := by
  ext s
  simp only [inhomogeneousCochains.d_hom_apply, OMA.S_mo_259123.resEval]
  have hfirst :
      A.ρ (s 0) ((f fun i => ((s i.succ : S) : G)).1 1) =
        (((Rep.coind S.subtype A).ρ ((s 0 : S) : G))
          (f fun i => ((s i.succ : S) : G))).1 1 := by
    have hcomm := (f fun i => ((s i.succ : S) : G)).2 (s 0) 1
    change A.ρ (s 0) ((f fun i => ((s i.succ : S) : G)).1 1) =
      (f fun i => ((s i.succ : S) : G)).1 (1 * (s 0 : G))
    rw [one_mul, ← mul_one (s 0 : G)]
    simpa [Subgroup.coe_subtype] using hcomm.symm
  have hcontract : ∀ j : Fin (n + 1),
      (fun i : Fin n => ((Fin.contractNth j (· * ·) s i : S) : G)) =
        Fin.contractNth j (· * ·) (fun i => ((s i : S) : G)) := fun j =>
    Fin.comp_contractNth (· * ·) (· * ·) (fun _ _ => rfl) j s
  change A.ρ (s 0) ((f fun i => ((s i.succ : S) : G)).1 1) +
      Finset.univ.sum (fun j : Fin (n + 1) =>
        (-1 : k) ^ ((j : ℕ) + 1) • (f (fun i => ((Fin.contractNth j (· * ·) s i : S) : G))).1 1) =
    (((Rep.coind S.subtype A).ρ ((s 0 : S) : G))
        (f fun i => ((s i.succ : S) : G)) +
      Finset.univ.sum (fun j : Fin (n + 1) =>
        (-1 : k) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) fun i => ((s i : S) : G)))).1 1
  simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
  rw [hfirst]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcontract j]

private noncomputable def resEvalCochainMap {k G : Type} [CommRing k] [Group G] (S : Subgroup G)
    (A : Rep.{0} k S) :
    groupCohomology.inhomogeneousCochains (Rep.coind S.subtype A) ⟶
      groupCohomology.inhomogeneousCochains A where
  f n := ModuleCat.ofHom
    { toFun := OMA.S_mo_259123.resEval S A n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    ext f s
    simp only [CochainComplex.of.d, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_ofHom]
    change inhomogeneousCochains.d A i (OMA.S_mo_259123.resEval S A i f) s =
      OMA.S_mo_259123.resEval S A (i + 1)
        (inhomogeneousCochains.d (Rep.coind S.subtype A) i f) s
    exact congr_fun (resEval_d S A i f) s

private lemma shapiroLift_d {k G : Type} [CommRing k] [Group G] (S : Subgroup G) (A : Rep.{0} k S)
    (ρ : G → S) (hρmul : ∀ (s : S) (g : G), ρ (s.1 * g) = s * ρ g) (n : ℕ)
    (φ : (Fin n → S) → A) :
    inhomogeneousCochains.d (Rep.coind S.subtype A) n
        (OMA.S_mo_259123.shapiroLift S A ρ hρmul n φ) =
      OMA.S_mo_259123.shapiroLift S A ρ hρmul (n + 1) (inhomogeneousCochains.d A n φ) := by
  ext γ x
  simp only [inhomogeneousCochains.d_hom_apply, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul]
  change (OMA.S_mo_259123.shapiroLift S A ρ hρmul n φ fun i => γ i.succ).1 (x * γ 0) +
      Finset.univ.sum (fun j : Fin (n + 1) =>
        (-1 : k) ^ ((j : ℕ) + 1) •
          (OMA.S_mo_259123.shapiroLift S A ρ hρmul n φ
            (Fin.contractNth j (· * ·) γ)).1 x) =
    (OMA.S_mo_259123.shapiroLift S A ρ hρmul (n + 1)
      (inhomogeneousCochains.d A n φ) γ).1 x
  dsimp [OMA.S_mo_259123.shapiroLift]
  let r : Fin (n + 2) → S := fun j => ρ (x * Fin.partialProd γ j)
  let s : Fin (n + 1) → S := fun i => (r i.castSucc)⁻¹ * r i.succ
  have hr0 : r 0 = ρ x := by simp [r]
  have hr1 : r 1 = r 0 * s 0 := by
    simp [s]
  have hfirst :
      (A.ρ (ρ (x * γ 0)))
          (φ fun i : Fin n =>
            (ρ (x * γ 0 * Fin.partialProd (fun k => γ k.succ) i.castSucc))⁻¹ *
              ρ (x * γ 0 * Fin.partialProd (fun k => γ k.succ) i.succ)) =
        (A.ρ (ρ x)) ((A.ρ (s 0)) (φ fun i : Fin n => s i.succ)) := by
    have hprod : ∀ j : Fin (n + 1),
        x * γ 0 * Fin.partialProd (fun k => γ k.succ) j = x * Fin.partialProd γ j.succ := by
      intro j
      rw [mul_assoc]
      erw [← Fin.partialProd_succ' γ j]
    have hfun :
        (fun i : Fin n =>
          (ρ (x * γ 0 * Fin.partialProd (fun k => γ k.succ) i.castSucc))⁻¹ *
            ρ (x * γ 0 * Fin.partialProd (fun k => γ k.succ) i.succ)) =
          (fun i : Fin n => s i.succ) := by
      ext i
      rw [hprod i.castSucc, hprod i.succ]
      rfl
    have hr01 : ρ (x * γ 0) = ρ x * s 0 := by
      have : r 1 = ρ (x * γ 0) := by
        change ρ (x * Fin.partialProd γ (0 : Fin (n + 1)).succ) = ρ (x * γ 0)
        rw [Fin.partialProd_succ, Fin.castSucc_zero, Fin.partialProd_zero, one_mul]
      rw [← this, hr1, hr0]
    rw [hfun, hr01, map_mul]
    rfl
  have hr_eq : ∀ j : Fin (n + 2), r j = r 0 * Fin.partialProd s j := by
    intro j
    induction j using Fin.inductionOn with
    | zero => simp
    | succ j ih =>
      rw [Fin.partialProd_succ, ← mul_assoc, ← ih]
      simp [s]
  have hsum : ∀ j : Fin (n + 1),
      (fun i : Fin n =>
        (ρ (x * Fin.partialProd (Fin.contractNth j (· * ·) γ) i.castSucc))⁻¹ *
          ρ (x * Fin.partialProd (Fin.contractNth j (· * ·) γ) i.succ)) =
        Fin.contractNth j (· * ·) s := by
    intro j
    ext1 i
    rw [Fin.partialProd_contractNth]
    dsimp only [Function.comp_apply]
    have h1 : ρ (x * Fin.partialProd γ (j.succ.succAbove i.castSucc)) =
        r 0 * Fin.partialProd (Fin.contractNth j (· * ·) s) i.castSucc := by
      change r (j.succ.succAbove i.castSucc) = _
      rw [hr_eq (j.succ.succAbove i.castSucc)]
      exact congrArg (r 0 * ·) (congr_fun (Fin.partialProd_contractNth s j) i.castSucc).symm
    have h2 : ρ (x * Fin.partialProd γ (j.succ.succAbove i.succ)) =
        r 0 * Fin.partialProd (Fin.contractNth j (· * ·) s) i.succ := by
      change r (j.succ.succAbove i.succ) = _
      rw [hr_eq (j.succ.succAbove i.succ)]
      exact congrArg (r 0 * ·) (congr_fun (Fin.partialProd_contractNth s j) i.succ).symm
    rw [h1, h2, mul_inv_rev, mul_assoc, ← mul_assoc (r 0)⁻¹ (r 0), inv_mul_cancel, one_mul,
      partialProd_inv_mul_succ]
  rw [hfirst]
  have hsum_rhs :
      (Finset.univ.sum fun j : Fin (n + 1) =>
        (-1 : k) ^ ((j : ℕ) + 1) •
          (A.ρ (ρ x)) (φ (Fin.contractNth j (· * ·) s))) =
      (A.ρ (ρ x)) (Finset.univ.sum fun j : Fin (n + 1) =>
        (-1 : k) ^ ((j : ℕ) + 1) • φ (Fin.contractNth j (· * ·) s)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
  have hsum_lhs :
      (Finset.univ.sum fun j : Fin (n + 1) =>
        (-1 : k) ^ ((j : ℕ) + 1) •
          (A.ρ (ρ x)) (φ fun i : Fin n =>
            (ρ (x * Fin.partialProd (Fin.contractNth j (· * ·) γ) i.castSucc))⁻¹ *
              ρ (x * Fin.partialProd (Fin.contractNth j (· * ·) γ) i.succ))) =
      (A.ρ (ρ x)) (Finset.univ.sum fun j : Fin (n + 1) =>
        (-1 : k) ^ ((j : ℕ) + 1) • φ (Fin.contractNth j (· * ·) s)) := by
    rw [← hsum_rhs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsum j]
  rw [hsum_lhs, ← map_add]
  congr 1

private noncomputable def resBarComplex {k G : Type} [CommRing k] [Group G] (S : Subgroup G) :
    Rep.barComplex k S ⟶
      ((Rep.resFunctor S.subtype).mapHomologicalComplex _).obj (Rep.barComplex k G) where
  f n := Rep.freeLift k S _ fun s => Finsupp.single (fun i => (s i : G)) (MonoidAlgebra.single 1 1)
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine Rep.free_ext k S _ _ _ fun s => ?_
    have hρ_one : ∀ (m : ℕ) (x : ((Rep.res S.subtype (Rep.free k G (Fin m → G))))),
        ((Rep.res S.subtype (Rep.free k G (Fin m → G))).ρ 1) x = x := fun m x =>
      LinearMap.congr_fun (MonoidHom.map_one _) x
    have hρ_s : ∀ (m : ℕ) (u : S) (a : Fin m → G),
        ((Rep.res S.subtype (Rep.free k G (Fin m → G))).ρ u)
          (Finsupp.single a (MonoidAlgebra.single (1 : G) (1 : k))) =
        Finsupp.single a (MonoidAlgebra.single (u : G) (1 : k)) := by
      intro m u a
      change Representation.free k G (Fin m → G) (u : G)
        (Finsupp.single a (MonoidAlgebra.single (1 : G) (1 : k))) = _
      rw [Representation.free_single_single, mul_one]
    have hL :
        ((Rep.freeLift k S (Rep.res S.subtype (Rep.free k G (Fin j → G)))
            fun s' => Finsupp.single (fun i => (s' i : G)) (MonoidAlgebra.single 1 1)).hom
          ((Rep.barComplex.d k S j).hom (Finsupp.single s (MonoidAlgebra.single 1 1)))) =
          Finsupp.single (fun i => (s i.succ : G)) (MonoidAlgebra.single (s 0 : G) 1) +
            ∑ p : Fin (j + 1),
              Finsupp.single (fun i => (↑(Fin.contractNth p (· * ·) s i) : G))
                (MonoidAlgebra.single (1 : G) ((-1 : k) ^ (p.val + 1))) := by
      rw [Rep.barComplex.d_single, map_add, map_sum]
      congr 1
      · change (Representation.freeLift
            (Rep.res S.subtype (Rep.free k G (Fin j → G))).ρ fun s' : Fin j → S =>
              Finsupp.single (fun i => (↑(s' i) : G)) (MonoidAlgebra.single (1 : G) (1 : k)))
            (Finsupp.single (fun i => s i.succ) (MonoidAlgebra.single (s 0) 1)) = _
        rw [Representation.freeLift_single_single, hρ_s, one_smul]
      · refine Finset.sum_congr rfl fun p _ => ?_
        change (Representation.freeLift
            (Rep.res S.subtype (Rep.free k G (Fin j → G))).ρ fun s' : Fin j → S =>
              Finsupp.single (fun i => (↑(s' i) : G)) (MonoidAlgebra.single (1 : G) (1 : k)))
            (Finsupp.single (Fin.contractNth p ((· * ·) : S → S → S) s)
              (MonoidAlgebra.single 1 ((-1 : k) ^ (p.val + 1)))) = _
        rw [Representation.freeLift_single_single, hρ_one]
        simp [Finsupp.smul_single, MonoidAlgebra.smul_single]
    have hR :
        ((Rep.barComplex.d k G j).hom
          ((Rep.freeLift k S (Rep.res S.subtype (Rep.free k G (Fin (j + 1) → G)))
            fun s' => Finsupp.single (fun i => (s' i : G)) (MonoidAlgebra.single 1 1)).hom
            (Finsupp.single s (MonoidAlgebra.single 1 1)))) =
          Finsupp.single (fun i => (s i.succ : G)) (MonoidAlgebra.single (s 0 : G) 1) +
            ∑ p : Fin (j + 1),
              Finsupp.single (Fin.contractNth p (· * ·) fun i => (s i : G))
                (MonoidAlgebra.single (1 : G) ((-1 : k) ^ (p.val + 1))) := by
      have harg : (Rep.freeLift k S (Rep.res S.subtype (Rep.free k G (Fin (j + 1) → G)))
            fun s' => Finsupp.single (fun i => (s' i : G)) (MonoidAlgebra.single 1 1)).hom
            (Finsupp.single s (MonoidAlgebra.single 1 1)) =
          Finsupp.single (fun i => (s i : G)) (MonoidAlgebra.single 1 1) := by
        change (Representation.freeLift
            (Rep.res S.subtype (Rep.free k G (Fin (j + 1) → G))).ρ fun s' =>
              Finsupp.single (fun i => (s' i : G)) (MonoidAlgebra.single (1 : G) (1 : k)))
          (Finsupp.single s (MonoidAlgebra.single 1 1)) = _
        rw [Representation.freeLift_single_single, hρ_one, one_smul]
      rw [harg, Rep.barComplex.d_single]
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Functor.mapHomologicalComplex_obj_d, Rep.barComplex, ChainComplex.of_d]
    change ((Rep.barComplex.d k G j).hom
        ((Rep.freeLift k S (Rep.res S.subtype (Rep.free k G (Fin (j + 1) → G)))
          fun s' => Finsupp.single (fun i => (s' i : G)) (MonoidAlgebra.single 1 1)).hom
          (Finsupp.single s (MonoidAlgebra.single 1 1)))) =
      ((Rep.freeLift k S (Rep.res S.subtype (Rep.free k G (Fin j → G)))
          fun s' => Finsupp.single (fun i => (s' i : G)) (MonoidAlgebra.single 1 1)).hom
        ((Rep.barComplex.d k S j).hom (Finsupp.single s (MonoidAlgebra.single 1 1))))
    refine (hR.trans ?_).trans hL.symm
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcon : Fin.contractNth p (· * ·) (fun i => (s i : G)) =
        fun i => (↑(Fin.contractNth p (· * ·) s i) : G) :=
      (Fin.comp_contractNth (· * ·) (· * ·) (fun _ _ => rfl) p s).symm
    rw [hcon]

private lemma resBarComplex_comm_zero {k G : Type} [CommRing k] [Group G] (S : Subgroup G) :
    (resBarComplex (k := k) S).f 0 ≫
      ((Rep.resFunctor S.subtype).mapProjectiveResolution (Rep.barResolution k G)).π.f 0 =
      (Rep.barResolution k S).π.f 0 ≫ 𝟙 (Rep.trivial k S k) := by
  refine Rep.free_ext k S _ _ _ fun s => ?_
  have h1 : ((resBarComplex (k := k) S).f 0).hom (Finsupp.single s (MonoidAlgebra.single 1 1)) =
      Finsupp.single (fun i => (s i : G)) (MonoidAlgebra.single 1 1) := by
    change (Representation.freeLift
        (Rep.res S.subtype (Rep.free k G (Fin 0 → G))).ρ fun s' =>
          Finsupp.single (fun i => (s' i : G)) (MonoidAlgebra.single (1 : G) (1 : k)))
      (Finsupp.single s (MonoidAlgebra.single 1 1)) = _
    have hρ1 : ∀ y, ((Rep.res S.subtype (Rep.free k G (Fin 0 → G))).ρ 1) y = y := fun y =>
      LinearMap.congr_fun (MonoidHom.map_one _) y
    rw [Representation.freeLift_single_single, hρ1, one_smul]
  have h2 : ∀ (H : Type) [Group H] (x : Fin 0 → H),
      (((Rep.diagonalSuccIsoFree k H 0).inv ≫
          ((Rep.standardComplex.εToSingle₀ k H).f 0 :
            (Rep.standardComplex k H).X 0 ⟶ Rep.trivial k H k)).hom)
        (Finsupp.single x (MonoidAlgebra.single 1 1)) = (1 : k) := by
    intro H _ x
    have hinv : (Rep.diagonalSuccIsoFree k H 0).inv.hom
        (Finsupp.single x (MonoidAlgebra.single 1 1)) =
        MonoidAlgebra.single (Fin.partialProd x) (1 : k) := by
      have step1 : (Rep.Hom.hom (Rep.leftRegularTensorTrivialIsoFree k H (Fin 0 → H)).inv)
          (Finsupp.single x (MonoidAlgebra.single (1 : H) (1 : k))) =
          (MonoidAlgebra.single (1 : H) (1 : k)) ⊗ₜ[k]
            (MonoidAlgebra.single x (1 : k) : MonoidAlgebra k (Fin 0 → H)) :=
        Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single x 1 1
      have step2 := Representation.LinearizeMonoidal.μ_apply_single_single (k := k)
        (X := Action.leftRegular H) (Y := Action.trivial H (Fin 0 → H)) (1 : H) x (1 : k) (1 : k)
      have step3 := Representation.linearizeMap_single (k := k)
        (Action.diagonalSuccIsoTensorTrivial H 0).inv ((1 : H), x) ((1 : k) * (1 : k))
      have h_mid : (Rep.diagonalSuccIsoTensorTrivial k H 0).inv.hom
          ((MonoidAlgebra.single (1 : H) (1 : k)) ⊗ₜ[k]
            (MonoidAlgebra.single x (1 : k) : MonoidAlgebra k (Fin 0 → H))) =
          MonoidAlgebra.single (Fin.partialProd x) (1 : k) := by
        change (Representation.linearizeMap (Action.diagonalSuccIsoTensorTrivial H 0).inv)
          (Representation.LinearizeMonoidal.μ (Action.leftRegular H) (Action.trivial H (Fin 0 → H))
            ((MonoidAlgebra.single (1 : H) (1 : k)) ⊗ₜ[k]
              (MonoidAlgebra.single x (1 : k) : MonoidAlgebra k (Fin 0 → H)))) = _
        refine (congrArg _ step2 |>.trans step3).trans ?_
        have hact : (ConcreteCategory.hom (Action.diagonalSuccIsoTensorTrivial H 0).inv.hom)
            ((1 : H), x) = Fin.partialProd x := by
          funext i
          rw [Fin.eq_zero i, Fin.partialProd_zero]
          rfl
        rw [hact, one_mul]
      change (Rep.diagonalSuccIsoTensorTrivial k H 0).inv.hom
        ((Rep.Hom.hom (Rep.leftRegularTensorTrivialIsoFree k H (Fin 0 → H)).inv)
          (Finsupp.single x (MonoidAlgebra.single (1 : H) (1 : k)))) = _
      rw [step1, h_mid]
    change ((Rep.standardComplex.εToSingle₀ k H).f 0).hom
      ((Rep.diagonalSuccIsoFree k H 0).inv.hom (Finsupp.single x (MonoidAlgebra.single 1 1))) =
      (1 : k)
    rw [hinv]
    change (Rep.standardComplex.ε k H).hom (MonoidAlgebra.single (Fin.partialProd x) 1) = 1
    simp [Rep.standardComplex.ε]
  have hs0 : (fun i => (s i : G)) = ![] := Subsingleton.elim _ _
  have hs1 : s = ![] := Subsingleton.elim _ _
  have hG := h2 G ![]
  have hS := h2 S ![]
  change
    ((Rep.diagonalSuccIsoFree k G 0).inv ≫
      ((Rep.standardComplex.εToSingle₀ k G).f 0 :
        (Rep.standardComplex k G).X 0 ⟶ Rep.trivial k G k)).hom
      (((resBarComplex (k := k) S).f 0).hom (Finsupp.single s (MonoidAlgebra.single 1 1))) =
    ((Rep.diagonalSuccIsoFree k S 0).inv ≫
      ((Rep.standardComplex.εToSingle₀ k S).f 0 :
        (Rep.standardComplex k S).X 0 ⟶ Rep.trivial k S k)).hom
      (Finsupp.single s (MonoidAlgebra.single 1 1))
  rw [h1, hs0, hs1]
  exact hG.trans hS.symm

private noncomputable def linearYonedaObjPrecomp {k G : Type} [CommRing k] [Group G] (S : Subgroup G)
    (A : Rep.{0} k S) :
    ((Rep.resFunctor S.subtype).mapProjectiveResolution (Rep.barResolution k G)).complex.linearYonedaObj
        k A ⟶
      (Rep.barComplex k S).linearYonedaObj k A :=
  (HomologicalComplex.unopFunctor (ModuleCat.{0} k) (ComplexShape.down ℕ)).map
    (((((CategoryTheory.linearYoneda k (Rep.{0} k S)).obj A).rightOp.mapHomologicalComplex
      (ComplexShape.down ℕ)).map (resBarComplex S)).op)

private lemma resEvalCochainMap_eq_coindIso_hom {k G : Type} [CommRing k] [Group G]
    (S : Subgroup G) (A : Rep.{0} k S) (n : ℕ) :
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).map
        (resEvalCochainMap S A) =
      (groupCohomology.coindIso A n).hom := by
  let P := Rep.barResolution k S
  let Q := (Rep.resFunctor S.subtype).mapProjectiveResolution (Rep.barResolution k G)
  let F := ((linearYoneda k (Rep.{0} k S)).obj A).rightOp
  let ι : P.complex ⟶ Q.complex := resBarComplex S
  have hcomm : ι.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ 𝟙 (Rep.trivial k S k) := resBarComplex_comm_zero S
  have hnat := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (𝟙 (Rep.trivial k S k)) P Q ι hcomm F n
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  have hisoExt :
      (Q.isoExt n A).inv ≫ (P.isoExt n A).hom =
        HomologicalComplex.homologyMap (linearYonedaObjPrecomp S A) n := by
    have h1 : (Q.isoLeftDerivedObj F n).unop.symm.inv ≫
        (P.isoLeftDerivedObj F n).unop.symm.hom =
        (((P.isoLeftDerivedObj F n).inv ≫ (Q.isoLeftDerivedObj F n).hom)).unop := rfl
    have h2 : (P.isoLeftDerivedObj F n).inv ≫ (Q.isoLeftDerivedObj F n).hom =
        (F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
          HomologicalComplex.homologyFunctor _ _ n).map ι := by
      erw [hnat, Iso.inv_hom_id_assoc]
    have h3 : (Q.isoExt n A).inv ≫ (P.isoExt n A).hom =
        (HomologicalComplex.homologyUnop _ n).hom ≫
          ((Q.isoLeftDerivedObj F n).unop.symm.inv ≫
            (P.isoLeftDerivedObj F n).unop.symm.hom) ≫
          (HomologicalComplex.homologyUnop _ n).inv := rfl
    erw [h3, h1, h2]
    have hnat_op := HomologicalComplex.homologyOp_hom_naturality
      (linearYonedaObjPrecomp S A) n
    have hnat_unop :
        ((Q.complex.linearYonedaObj k A).homologyOp n).unop.hom ≫
          (HomologicalComplex.homologyMap
            ((HomologicalComplex.opFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ)).map
              (linearYonedaObjPrecomp S A).op) n).unop =
          HomologicalComplex.homologyMap (linearYonedaObjPrecomp S A) n ≫
            ((P.complex.linearYonedaObj k A).homologyOp n).unop.hom :=
      congrArg Quiver.Hom.unop hnat_op
    have h_eq :
        ((HomologicalComplex.opFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ)).map
            (linearYonedaObjPrecomp S A).op) =
          (F.mapHomologicalComplex (ComplexShape.down ℕ)).map ι := by
      ext1 i
      rfl
    change ((Q.complex.linearYonedaObj k A).homologyOp n).unop.hom ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k)ᵒᵖ (ComplexShape.down ℕ) n).map
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map ι)).unop ≫
        ((P.complex.linearYonedaObj k A).homologyOp n).unop.inv =
      HomologicalComplex.homologyMap (linearYonedaObjPrecomp S A) n
    erw [← h_eq, ← Category.assoc, hnat_unop, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hcomp_chain :
      (groupCohomology.inhomogeneousCochainsIso (Rep.coind S.subtype A)).hom ≫
        (groupCohomology.linearYonedaObjResProjectiveResolutionIso
          (Rep.barResolution k G) A).inv ≫
        linearYonedaObjPrecomp S A ≫
        (groupCohomology.inhomogeneousCochainsIso A).inv =
      resEvalCochainMap S A := by
    ext i f s
    let g1 := (resBarComplex (k := k) S).f i
    let g2 :=
      (Rep.resCoindHomEquiv.{0} S.subtype ((Rep.barResolution k G).complex.X i) A).symm
        ((Rep.freeLiftLEquiv k G (Fin i → G) (Rep.coind S.subtype A)).symm f)
    have hg1 : g1.hom (Finsupp.single s (MonoidAlgebra.single 1 1)) =
        Finsupp.single (fun j => (s j : G)) (MonoidAlgebra.single (1 : G) (1 : k)) := by
      change (Representation.freeLift _ fun s' =>
          Finsupp.single (fun j => (s' j : G)) (MonoidAlgebra.single (1 : G) (1 : k)))
        (Finsupp.single s (MonoidAlgebra.single 1 1)) = _
      erw [Representation.freeLift_single_single]
      have hρ1 : ∀ x, ((Rep.res S.subtype (Rep.free k G (Fin i → G))).ρ 1) x = x := fun x =>
        LinearMap.congr_fun (MonoidHom.map_one _) x
      erw [hρ1]
      exact one_smul k _
    change g2.hom (g1.hom (Finsupp.single s (MonoidAlgebra.single 1 1))) =
      (f fun j => (s j : G)).1 1
    rw [hg1]
    change (((Representation.freeLift _ f)
      (Finsupp.single (fun j => (s j : G)) (MonoidAlgebra.single (1 : G) (1 : k)))).1 1) =
      (f fun j => (s j : G)).1 1
    erw [Representation.freeLift_single_single]
    have hρG1 : ∀ x, ((Rep.coind S.subtype A).ρ 1) x = x := fun x =>
      LinearMap.congr_fun (MonoidHom.map_one _) x
    erw [hρG1]
    change (((1 : k) • f fun j => (s j : G)).1 1) = _
    rw [one_smul]
  have hq :
      (isoOfQuasiIsoAt (HomotopyEquiv.ofIso (groupCohomology.inhomogeneousCochainsIso A)).hom n).inv =
        HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A).inv n := by
    rw [← cancel_epi (HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A).hom n),
      ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id, HomologicalComplex.homologyMap_id]
    exact isoOfQuasiIsoAt_hom_inv_id
      (HomotopyEquiv.ofIso (groupCohomology.inhomogeneousCochainsIso A)).hom n
  have hiso_coind :
      (groupCohomology.coindIso A n).hom =
        HomologicalComplex.homologyMap
          ((groupCohomology.inhomogeneousCochainsIso (Rep.coind S.subtype A)).hom ≫
            (groupCohomology.linearYonedaObjResProjectiveResolutionIso
              (Rep.barResolution k G) A).inv) n ≫
        (Q.isoExt n A).inv ≫ (P.isoExt n A).hom ≫
        HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A).inv n := by
    have hL :
        (groupCohomology.coindIso A n).hom =
          HomologicalComplex.homologyMap
            ((groupCohomology.inhomogeneousCochainsIso (Rep.coind S.subtype A)).hom ≫
              (groupCohomology.linearYonedaObjResProjectiveResolutionIso
                (Rep.barResolution k G) A).inv) n ≫
          (Q.isoExt n A).inv ≫ (P.isoExt n A).hom ≫
          (isoOfQuasiIsoAt (HomotopyEquiv.ofIso (groupCohomology.inhomogeneousCochainsIso A)).hom n).inv := by
      dsimp [groupCohomology.coindIso, groupCohomologyIso, groupCohomologyIsoExt,
        Rep.barResolution.extIso]
      erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
        Iso.symm_hom, Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom,
        HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyMap_comp]
      simp only [Category.assoc]
      rfl
    rw [hL, hq]
  rw [hiso_coind]
  have hisoExt' :
      (Q.isoExt n A).inv ≫ (P.isoExt n A).hom ≫
          HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A).inv n =
        HomologicalComplex.homologyMap (linearYonedaObjPrecomp S A) n ≫
          HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A).inv n := by
    erw [← Category.assoc, hisoExt]
    rfl
  rw [hisoExt']
  erw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hcomp_chain]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_259123.main := by
  intro k G _ _ S A n
  refine ⟨exists_normalized_coset_retraction S, ?_, ?_⟩
  · intro ψ
    let C1 := groupCohomology.inhomogeneousCochains (Rep.coind S.subtype A)
    let C2 := groupCohomology.inhomogeneousCochains A
    let f := groupCohomology.iCocycles (Rep.coind S.subtype A) n ψ
    have hf : inhomogeneousCochains.d A n (OMA.S_mo_259123.resEval S A n f) = 0 := by
      rw [resEval_d]
      have hψ_d : (C1.iCycles n ≫ C1.d n (n + 1)) ψ = 0 := by
        rw [C1.iCycles_d]
        rfl
      have hψ : inhomogeneousCochains.d (Rep.coind S.subtype A) n f = 0 := by
        simpa [C1, f, groupCohomology.iCocycles, groupCohomology.inhomogeneousCochains.d_def]
          using hψ_d
      rw [hψ]
      rfl
    refine ⟨hf, ?_⟩
    have hnat := HomologicalComplex.homologyπ_naturality (resEvalCochainMap S A) n
    have hnat_ψ := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hnat) ψ
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat_ψ
    have hcyc :
        C1.cyclesMap (resEvalCochainMap S A) n ψ =
          groupCohomology.cocyclesMk (OMA.S_mo_259123.resEval S A n f) hf := by
      apply (ModuleCat.mono_iff_injective (C2.iCycles n)).1 inferInstance
      have hi := LinearMap.congr_fun
        (ModuleCat.hom_ext_iff.mp (HomologicalComplex.cyclesMap_i (resEvalCochainMap S A) n)) ψ
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi
      change C2.iCycles n (C1.cyclesMap (resEvalCochainMap S A) n ψ) =
        C2.iCycles n (groupCohomology.cocyclesMk (OMA.S_mo_259123.resEval S A n f) hf)
      rw [hi]
      have hmk := groupCohomology.iCocycles_mk (A := A) (OMA.S_mo_259123.resEval S A n f) hf
      change (resEvalCochainMap S A).f n (C1.iCycles n ψ) = groupCohomology.iCocycles A n
        (groupCohomology.cocyclesMk (OMA.S_mo_259123.resEval S A n f) hf)
      rw [hmk]
      rfl
    rw [← resEvalCochainMap_eq_coindIso_hom S A n]
    change C2.homologyπ n (groupCohomology.cocyclesMk _ hf) =
      (HomologicalComplex.homologyMap (resEvalCochainMap S A) n) (C1.homologyπ n ψ)
    rw [← hcyc]
    exact hnat_ψ.symm
  · intro ρ hρ1 hρmul φ
    let C1 := groupCohomology.inhomogeneousCochains (Rep.coind S.subtype A)
    let C2 := groupCohomology.inhomogeneousCochains A
    let g := groupCohomology.iCocycles A n φ
    refine ⟨resEval_shapiroLift S A ρ hρ1 hρmul g, ?_⟩
    have hg : inhomogeneousCochains.d (Rep.coind S.subtype A) n
        (OMA.S_mo_259123.shapiroLift S A ρ hρmul n g) = 0 := by
      rw [shapiroLift_d]
      have hφ_d : (C2.iCycles n ≫ C2.d n (n + 1)) φ = 0 := by
        rw [C2.iCycles_d]
        rfl
      have hφ : inhomogeneousCochains.d A n g = 0 := by
        simpa [C2, g, groupCohomology.iCocycles, groupCohomology.inhomogeneousCochains.d_def]
          using hφ_d
      rw [hφ]
      ext γ x
      change (A.ρ (ρ x)) ((0 : (Fin (n + 1) → S) → A) _) = (0 : Rep.coind S.subtype A).1 x
      simp
    refine ⟨hg, ?_⟩
    let ψ := groupCohomology.cocyclesMk (OMA.S_mo_259123.shapiroLift S A ρ hρmul n g) hg
    have hnat := HomologicalComplex.homologyπ_naturality (resEvalCochainMap S A) n
    have hnat_ψ := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hnat) ψ
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat_ψ
    have hcyc : C1.cyclesMap (resEvalCochainMap S A) n ψ = φ := by
      apply (ModuleCat.mono_iff_injective (C2.iCycles n)).1 inferInstance
      have hi := LinearMap.congr_fun
        (ModuleCat.hom_ext_iff.mp (HomologicalComplex.cyclesMap_i (resEvalCochainMap S A) n)) ψ
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi
      change C2.iCycles n (C1.cyclesMap (resEvalCochainMap S A) n ψ) = C2.iCycles n φ
      rw [hi]
      have hmk : groupCohomology.iCocycles (Rep.coind S.subtype A) n ψ =
          OMA.S_mo_259123.shapiroLift S A ρ hρmul n g :=
        groupCohomology.iCocycles_mk (A := Rep.coind S.subtype A) _ hg
      have heval := resEval_shapiroLift S A ρ hρ1 hρmul g
      change OMA.S_mo_259123.resEval S A n
        (groupCohomology.iCocycles (Rep.coind S.subtype A) n ψ) = g
      rw [hmk]
      exact heval
    have hhom :
        (groupCohomology.coindIso A n).hom
            (groupCohomology.π (Rep.coind S.subtype A) n ψ) =
          groupCohomology.π A n φ := by
      rw [← resEvalCochainMap_eq_coindIso_hom S A n]
      change (HomologicalComplex.homologyMap (resEvalCochainMap S A) n) (C1.homologyπ n ψ) =
        C2.homologyπ n φ
      rw [hnat_ψ, hcyc]
    have hinv := congrArg (groupCohomology.coindIso A n).inv hhom
    have hcancel := LinearMap.congr_fun
      (ModuleCat.hom_ext_iff.mp (groupCohomology.coindIso A n).hom_inv_id)
      (groupCohomology.π (Rep.coind S.subtype A) n ψ)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] at hcancel
    exact hinv.symm.trans hcancel

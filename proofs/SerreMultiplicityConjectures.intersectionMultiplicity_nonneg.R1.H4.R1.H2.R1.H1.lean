import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1_H2_R1
import Mathlib

/-! Nonnegativity for a complete-intersection quotient in either tensor order.
Credit: @Stefan2git. The Tor long exact sequence, symmetry and tensor-support lemmas
are from the merged additivity proof by @ppleskov (PR #36118).
The other sections prove the Noetherian endomorphism inequality, the finite-Tor
index formula, filter-regular generator selection, and induction on the sequence. -/

section
/-! Tor exact sequence from the upstream merged additivity proof, SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H2.lean. -/
open IsLocalRing Module Ideal CategoryTheory Limits MonoidalCategory TensorProduct Function
namespace SerreTorSESAdditivity
section TorLES

/-- Abbreviation for `Tor_i^R(M, N)` in `ModuleCat.{0} R`. -/
noncomputable abbrev torMod (R : Type) [CommRing R]
    (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (i : ℕ) : ModuleCat.{0} R :=
  ((Tor (ModuleCat.{0} R) i).obj (ModuleCat.of R M)).obj (ModuleCat.of R N)

/-- Functorial map on `Tor_i^R(M, -)` induced by a linear map `f : A →ₗ[R] B`. -/
noncomputable def torMap {R : Type} [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (i : ℕ) :
    torMod R M A i →ₗ[R] torMod R M B i :=
  (((Tor (ModuleCat.{0} R) i).obj (ModuleCat.of R M)).map (ModuleCat.ofHom f)).hom

/-- `Tor_0^R(M, N) ≃ₗ[R] M ⊗[R] N`. -/
noncomputable def torZeroEquiv (R : Type) [CommRing R]
    (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    torMod R M N 0 ≃ₗ[R] (M ⊗[R] N) :=
  (((tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R M)).leftDerivedZeroIsoSelf.app
    (ModuleCat.of R N)).toLinearEquiv

lemma torZeroEquiv_naturality {R : Type} [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (x : torMod R M A 0) :
    torZeroEquiv R M B (torMap M f 0 x) = LinearMap.lTensor M f (torZeroEquiv R M A x) := by
  have hnat := (((tensoringLeft (ModuleCat.{0} R)).obj
    (ModuleCat.of R M)).leftDerivedZeroIsoSelf.hom.naturality (ModuleCat.ofHom f))
  exact congrArg (fun φ : torMod R M A 0 ⟶ ModuleCat.of R (M ⊗[R] B) => φ.hom x) hnat

lemma tor_succ_subsingleton_of_projective {R : Type} [CommRing R]
    (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Projective R N] (i : ℕ) :
    Subsingleton (torMod R M N (i + 1)) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (isZero_Tor_succ_of_projective (ModuleCat.{0} R) (ModuleCat.of R M) (ModuleCat.of R N) i)

/-- Build a `ProjectiveResolution` from a projective chain complex whose `H_0` is `B` via `ε`
and `H_{n+1} = 0`. -/
noncomputable def projectiveResolutionOfExact {R : Type} [CommRing R]
    (B : Type) [AddCommGroup B] [Module R B]
    (K : ChainComplex (ModuleCat.{0} R) ℕ)
    (hproj : ∀ n, Module.Projective R (K.X n))
    (ε : (K.X 0) →ₗ[R] B)
    (hε_surj : Function.Surjective ε)
    (hε_comp : ∀ x : K.X 1, ε ((K.d 1 0).hom x) = 0)
    (hε_exact : ∀ x : K.X 0, ε x = 0 → ∃ y : K.X 1, (K.d 1 0).hom y = x)
    (hexact : ∀ n : ℕ, ∀ x : K.X (n + 1), (K.d (n + 1) n).hom x = 0 →
      ∃ y : K.X (n + 2), (K.d (n + 2) (n + 1)).hom y = x) :
    ProjectiveResolution (ModuleCat.of R B) := by
  let π : K ⟶ (ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B) :=
    (ChainComplex.toSingle₀Equiv K (ModuleCat.of R B)).symm
      ⟨ModuleCat.ofHom ε, by ext x; exact hε_comp x⟩
  have hπ0 : (π.f 0).hom = ε := by
    change ((ChainComplex.toSingle₀Equiv K (ModuleCat.of R B)).symm
      ⟨ModuleCat.ofHom ε, _⟩ |>.f 0).hom = ε
    rw [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
    rfl
  have hq : QuasiIso π := by
    rw [quasiIso_iff]
    intro n
    cases n with
    | zero =>
      rw [quasiIsoAt_iff_isIso_homologyMap]
      -- In degree 0, both K.sc 0 and single₀.sc 0 have g = 0, so homologyι is an iso to opcycles!
      have hK_g0 : (K.sc 0).g = 0 := K.shape 0 _ (by simp)
      have hS_g0 : (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).sc 0).g = 0 :=
        ((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).shape 0 _ (by simp)
      have _ : IsIso (K.homologyι 0) := ShortComplex.isIso_homologyι (K.sc 0) hK_g0
      have _ : IsIso (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).homologyι 0) :=
        ShortComplex.isIso_homologyι _ hS_g0
      have hcomm : (HomologicalComplex.homologyMap π 0 ≫
          ((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).homologyι 0) =
          (K.homologyι 0 ≫ HomologicalComplex.opcyclesMap π 0) :=
        HomologicalComplex.homologyι_naturality π 0
      have hop_bij : Function.Bijective (HomologicalComplex.opcyclesMap π 0).hom := by
        constructor
        · intro u v huv
          have hp_surj : Function.Surjective (K.pOpcycles 0) :=
            (ModuleCat.epi_iff_surjective (K.pOpcycles 0)).mp inferInstance
          obtain ⟨x, rfl⟩ := hp_surj u
          obtain ⟨y, rfl⟩ := hp_surj v
          have hsub : HomologicalComplex.opcyclesMap π 0 (K.pOpcycles 0 (x - y)) = 0 := by
            change (HomologicalComplex.opcyclesMap π 0).hom ((K.pOpcycles 0).hom (x - y)) = 0
            rw [map_sub, map_sub, huv, sub_self]
          have hnat : (HomologicalComplex.opcyclesMap π 0).hom ((K.pOpcycles 0).hom (x - y)) =
              (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).pOpcycles 0).hom
                ((π.f 0).hom (x - y)) :=
            congrArg (fun φ : K.X 0 ⟶
              ((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).opcycles 0 =>
                φ.hom (x - y))
              (ShortComplex.p_opcyclesMap ((HomologicalComplex.shortComplexFunctor _ _ 0).map π))
          rw [hnat] at hsub
          have hmem := (ShortComplex.moduleCat_pOpcycles_eq_zero_iff _ _).mp hsub
          have hSf0 : (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).sc 0).f = 0 := by
            simp [HomologicalComplex.sc]; rfl
          obtain ⟨w, hw⟩ := hmem
          have hε0 : ε (x - y) = 0 := by
            rw [← hπ0]
            have hw0 : ((((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).sc 0).f).hom w = 0 := by
              rw [hSf0]; rfl
            exact hw.symm.trans hw0
          obtain ⟨z, hz⟩ := hε_exact (x - y) hε0
          have h0 : (K.pOpcycles 0).hom (x - y) = 0 := by
            rw [← hz]
            exact congrArg (fun φ : K.X 1 ⟶ K.opcycles 0 => φ.hom z) (K.d_pOpcycles 1 0)
          rw [map_sub] at h0
          exact sub_eq_zero.mp h0
        · intro w
          have hpS_surj : Function.Surjective
              (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).pOpcycles 0) :=
            (ModuleCat.epi_iff_surjective _).mp inferInstance
          obtain ⟨b, rfl⟩ := hpS_surj w
          obtain ⟨x, hx⟩ := hε_surj b
          refine ⟨K.pOpcycles 0 x, ?_⟩
          have hnat : (HomologicalComplex.opcyclesMap π 0).hom ((K.pOpcycles 0).hom x) =
              (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).pOpcycles 0).hom
                ((π.f 0).hom x) :=
            congrArg (fun φ : K.X 0 ⟶
              ((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).opcycles 0 =>
                φ.hom x)
              (ShortComplex.p_opcyclesMap ((HomologicalComplex.shortComplexFunctor _ _ 0).map π))
          change (HomologicalComplex.opcyclesMap π 0).hom ((K.pOpcycles 0).hom x) = _
          rw [hnat]
          have hxb : (π.f 0).hom x = b := by
            have h1 : (π.f 0).hom x = ε x := LinearMap.congr_fun hπ0 x
            exact h1.trans hx
          exact congrArg
            (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).pOpcycles 0).hom hxb
      have hop_iso : IsIso (HomologicalComplex.opcyclesMap π 0) :=
        ⟨ModuleCat.ofHom (LinearEquiv.ofBijective _ hop_bij).symm.toLinearMap,
          by ext u; exact (LinearEquiv.ofBijective _ hop_bij).left_inv u,
          by ext v; exact (LinearEquiv.ofBijective _ hop_bij).right_inv v⟩
      have hmul : HomologicalComplex.homologyMap π 0 =
          K.homologyι 0 ≫ HomologicalComplex.opcyclesMap π 0 ≫
            inv (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).homologyι 0) := by
        rw [← Category.assoc, ← hcomm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [hmul]
      infer_instance
    | succ m =>
      rw [quasiIsoAt_iff_exactAt' π (m + 1) (ChainComplex.exactAt_succ_single_obj _ _)]
      rw [HomologicalComplex.exactAt_iff' K (m + 2) (m + 1) m (by simp) (by simp)]
      rw [ShortComplex.moduleCat_exact_iff]
      exact hexact m
  exact
    { complex := K
      projective := fun n => by
        let _ := hproj n
        infer_instance
      π := π
      quasiIso := hq }

/-- Exactness of `torMap` and connecting homomorphism for a short exact sequence `0 → A → B → C → 0`. -/
lemma horseshoe_tor_les {R : Type} [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (i : A →ₗ[R] B) (p : B →ₗ[R] C)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hip : LinearMap.range i = LinearMap.ker p) :
    ∃ δ : ∀ n : ℕ, torMod R M C (n + 1) →ₗ[R] torMod R M A n,
      (∀ n, Function.Exact (δ n) (torMap M i n)) ∧
      (∀ n, Function.Exact (torMap M i n) (torMap M p n)) ∧
      (∀ n, Function.Exact (torMap M p (n + 1)) (δ n)) := by
  let PA : ProjectiveResolution (ModuleCat.of R A) := projectiveResolution (ModuleCat.of R A)
  let PC : ProjectiveResolution (ModuleCat.of R C) := projectiveResolution (ModuleCat.of R C)
  have hPA_proj (n : ℕ) : Module.Projective R (PA.complex.X n) :=
    ModuleCat.projective_of_module_projective (P := PA.complex.X n)
  have hPC_proj (n : ℕ) : Module.Projective R (PC.complex.X n) :=
    ModuleCat.projective_of_module_projective (P := PC.complex.X n)
  let εA : PA.complex.X 0 →ₗ[R] A := (PA.π.f 0).hom
  let εC : PC.complex.X 0 →ₗ[R] C := (PC.π.f 0).hom
  have hεA_surj : Function.Surjective εA :=
    (ModuleCat.epi_iff_surjective (PA.π.f 0)).mp inferInstance
  have hεC_surj : Function.Surjective εC :=
    (ModuleCat.epi_iff_surjective (PC.π.f 0)).mp inferInstance
  have hεA_comp (x : PA.complex.X 1) : εA ((PA.complex.d 1 0).hom x) = 0 :=
    congrArg (fun φ : PA.complex.X 1 ⟶ ModuleCat.of R A => φ.hom x) PA.complex_d_comp_π_f_zero
  have hεC_comp (x : PC.complex.X 1) : εC ((PC.complex.d 1 0).hom x) = 0 :=
    congrArg (fun φ : PC.complex.X 1 ⟶ ModuleCat.of R C => φ.hom x) PC.complex_d_comp_π_f_zero
  have hε_exact_of_res {X : Type} [AddCommGroup X] [Module R X]
      (PX : ProjectiveResolution (ModuleCat.of R X)) (x : PX.complex.X 0)
      (hx : (PX.π.f 0).hom x = 0) :
      ∃ y : PX.complex.X 1, (PX.complex.d 1 0).hom y = x := by
    -- Since PX.isColimitCokernelCofork is a colimit, the canonical quotient map factors through π.f 0!
    let Q := PX.complex.X 0 ⧸ LinearMap.range (PX.complex.d 1 0).hom
    let q : PX.complex.X 0 ⟶ ModuleCat.of R Q := ModuleCat.ofHom (LinearMap.range (PX.complex.d 1 0).hom).mkQ
    have hqw : (PX.complex.d 1 0 ≫ q) = 0 := by
      ext z; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩
    let desc : ModuleCat.of R X ⟶ ModuleCat.of R Q :=
      PX.isColimitCokernelCofork.desc (CokernelCofork.ofπ q hqw)
    have hfac : (PX.π.f 0 ≫ desc) = q :=
      PX.isColimitCokernelCofork.fac (CokernelCofork.ofπ q hqw) WalkingParallelPair.one
    have hqx : q.hom x = 0 := by
      have h1 : desc.hom ((PX.π.f 0).hom x) = q.hom x :=
        congrArg (fun φ : PX.complex.X 0 ⟶ ModuleCat.of R Q => φ.hom x) hfac
      have hx0 : (PX.π.f 0).hom x = (0 : X) := hx
      rw [← h1, hx0]
      exact map_zero desc.hom
    exact (Submodule.Quotient.mk_eq_zero _).mp hqx
  have hεA_exact := hε_exact_of_res PA
  have hεC_exact := hε_exact_of_res PC
  have hPA_exact (n : ℕ) (x : PA.complex.X (n + 1)) (hx : (PA.complex.d (n + 1) n).hom x = 0) :
      ∃ y : PA.complex.X (n + 2), (PA.complex.d (n + 2) (n + 1)).hom y = x :=
    (ShortComplex.moduleCat_exact_iff _).mp (PA.exact_succ n) x hx
  have hPC_exact (n : ℕ) (x : PC.complex.X (n + 1)) (hx : (PC.complex.d (n + 1) n).hom x = 0) :
      ∃ y : PC.complex.X (n + 2), (PC.complex.d (n + 2) (n + 1)).hom y = x :=
    (ShortComplex.moduleCat_exact_iff _).mp (PC.exact_succ n) x hx
  have hPA_dd (n : ℕ) (x : PA.complex.X (n + 2)) :
      (PA.complex.d (n + 1) n).hom ((PA.complex.d (n + 2) (n + 1)).hom x) = 0 :=
    congrArg (fun φ : PA.complex.X (n + 2) ⟶ PA.complex.X n => φ.hom x)
      (PA.complex.d_comp_d (n + 2) (n + 1) n)
  have hPC_dd (n : ℕ) (x : PC.complex.X (n + 2)) :
      (PC.complex.d (n + 1) n).hom ((PC.complex.d (n + 2) (n + 1)).hom x) = 0 :=
    congrArg (fun φ : PC.complex.X (n + 2) ⟶ PC.complex.X n => φ.hom x)
      (PC.complex.d_comp_d (n + 2) (n + 1) n)
  -- Lift εC to s0 : PC.X 0 → B with p ∘ s0 = εC
  let _ := hPC_proj 0
  obtain ⟨s0, hs0⟩ := Module.projective_lifting_property p εC hp
  let εB : (PA.complex.X 0 × PC.complex.X 0) →ₗ[R] B := (i.comp εA).coprod s0
  -- Base lift h0 : PC.X 1 → PA.X 0
  have h_step0 : ∃ h0 : PC.complex.X 1 →ₗ[R] PA.complex.X 0,
      ∀ c : PC.complex.X 1, i (εA (h0 c)) + s0 ((PC.complex.d 1 0).hom c) = 0 := by
    let _ := hPC_proj 1
    let neg_s0_dC : PC.complex.X 1 →ₗ[R] LinearMap.ker p :=
      LinearMap.codRestrict (LinearMap.ker p) (-(s0.comp (PC.complex.d 1 0).hom)) (fun c => by
        rw [LinearMap.mem_ker, LinearMap.neg_apply, map_neg, LinearMap.comp_apply]
        have h1 : p (s0 ((PC.complex.d 1 0).hom c)) = εC ((PC.complex.d 1 0).hom c) :=
          LinearMap.congr_fun hs0 _
        rw [h1, hεC_comp, neg_zero])
    let mapA : PA.complex.X 0 →ₗ[R] LinearMap.ker p :=
      LinearMap.codRestrict (LinearMap.ker p) (i.comp εA) (fun a => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, ← hip]
        exact ⟨εA a, rfl⟩)
    have hmapA_surj : Function.Surjective mapA := by
      rintro ⟨b, hb⟩
      rw [← hip] at hb
      obtain ⟨a, rfl⟩ := hb
      obtain ⟨x, rfl⟩ := hεA_surj a
      exact ⟨x, rfl⟩
    obtain ⟨h0, hh0⟩ := Module.projective_lifting_property mapA neg_s0_dC hmapA_surj
    refine ⟨h0, fun c => ?_⟩
    have hc := congrArg Subtype.val (LinearMap.congr_fun hh0 c)
    change i (εA (h0 c)) = -(s0 ((PC.complex.d 1 0).hom c)) at hc
    rw [hc, neg_add_cancel]
  -- Inductive lift step
  have h_next : ∀ (n : ℕ) (hcur : PC.complex.X (n + 1) →ₗ[R] PA.complex.X n),
      (∀ c : PC.complex.X (n + 2), ∃ a : PA.complex.X (n + 1),
        (PA.complex.d (n + 1) n).hom a = -(hcur ((PC.complex.d (n + 2) (n + 1)).hom c))) →
      ∃ hnxt : PC.complex.X (n + 2) →ₗ[R] PA.complex.X (n + 1),
        ∀ c : PC.complex.X (n + 2),
          (PA.complex.d (n + 1) n).hom (hnxt c) + hcur ((PC.complex.d (n + 2) (n + 1)).hom c) = 0 := by
    intro n hcur hpre
    let _ := hPC_proj (n + 2)
    let targ : PC.complex.X (n + 2) →ₗ[R] LinearMap.range (PA.complex.d (n + 1) n).hom :=
      LinearMap.codRestrict _ (-(hcur.comp (PC.complex.d (n + 2) (n + 1)).hom)) (fun c => hpre c)
    obtain ⟨hnxt, hhnxt⟩ := Module.projective_lifting_property
      (LinearMap.rangeRestrict (PA.complex.d (n + 1) n).hom) targ
      (LinearMap.surjective_rangeRestrict _)
    refine ⟨hnxt, fun c => ?_⟩
    have hc := congrArg Subtype.val (LinearMap.congr_fun hhnxt c)
    change (PA.complex.d (n + 1) n).hom (hnxt c) = -(hcur ((PC.complex.d (n + 2) (n + 1)).hom c)) at hc
    rw [hc, neg_add_cancel]
  -- Build h n : PC.X (n + 1) → PA.X n together with the preimage invariant
  let buildAux : ∀ n : ℕ,
      Σ' (h : PC.complex.X (n + 1) →ₗ[R] PA.complex.X n),
        ∀ c : PC.complex.X (n + 2), ∃ a : PA.complex.X (n + 1),
          (PA.complex.d (n + 1) n).hom a = -(h ((PC.complex.d (n + 2) (n + 1)).hom c)) :=
    Nat.rec
      ⟨Classical.choose h_step0, fun c => by
        have h0 := Classical.choose_spec h_step0 ((PC.complex.d 2 1).hom c)
        rw [hPC_dd 0 c, map_zero, add_zero] at h0
        have he : εA (-(Classical.choose h_step0 ((PC.complex.d 2 1).hom c))) = 0 := by
          rw [map_neg, hi (h0.trans (map_zero i).symm), neg_zero]
        exact hεA_exact _ he⟩
      (fun n prev =>
        let hex := h_next n prev.1 prev.2
        ⟨Classical.choose hex, fun c => by
          have h1 := Classical.choose_spec hex ((PC.complex.d (n + 3) (n + 2)).hom c)
          rw [hPC_dd (n + 1) c, map_zero, add_zero] at h1
          have hneg : (PA.complex.d (n + 1) n).hom
              (-(Classical.choose hex ((PC.complex.d (n + 3) (n + 2)).hom c))) = 0 := by
            rw [map_neg, h1, neg_zero]
          exact hPA_exact n _ hneg⟩)
  let h (n : ℕ) : PC.complex.X (n + 1) →ₗ[R] PA.complex.X n := (buildAux n).1
  have hh0 (c : PC.complex.X 1) :
      i (εA (h 0 c)) + s0 ((PC.complex.d 1 0).hom c) = 0 :=
    Classical.choose_spec h_step0 c
  have hh_succ (n : ℕ) (c : PC.complex.X (n + 2)) :
      (PA.complex.d (n + 1) n).hom (h (n + 1) c) +
        h n ((PC.complex.d (n + 2) (n + 1)).hom c) = 0 :=
    Classical.choose_spec (h_next n (buildAux n).1 (buildAux n).2) c
  -- Build the chain complex KB with KB.X n = PA.X n × PC.X n
  let dB (n : ℕ) : ModuleCat.of R (PA.complex.X (n + 1) × PC.complex.X (n + 1)) ⟶
      ModuleCat.of R (PA.complex.X n × PC.complex.X n) :=
    ModuleCat.ofHom
      { toFun := fun x => ((PA.complex.d (n + 1) n).hom x.1 + h n x.2, (PC.complex.d (n + 1) n).hom x.2)
        map_add' := fun x y => by
          ext
          · change (PA.complex.d (n + 1) n).hom (x.1 + y.1) + h n (x.2 + y.2) =
              ((PA.complex.d (n + 1) n).hom x.1 + h n x.2) + ((PA.complex.d (n + 1) n).hom y.1 + h n y.2)
            rw [map_add, map_add]; abel
          · exact map_add (PC.complex.d (n + 1) n).hom x.2 y.2
        map_smul' := fun r x => by
          ext
          · change (PA.complex.d (n + 1) n).hom (r • x.1) + h n (r • x.2) =
              r • ((PA.complex.d (n + 1) n).hom x.1 + h n x.2)
            rw [map_smul, map_smul, smul_add]
          · exact map_smul (PC.complex.d (n + 1) n).hom r x.2 }
  have hdB_sq (n : ℕ) : (dB (n + 1) ≫ dB n) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, c⟩
    ext
    · change (PA.complex.d (n + 1) n).hom ((PA.complex.d (n + 2) (n + 1)).hom a + h (n + 1) c) +
        h n ((PC.complex.d (n + 2) (n + 1)).hom c) = 0
      rw [map_add, hPA_dd n a, zero_add, hh_succ n c]
    · change (PC.complex.d (n + 1) n).hom ((PC.complex.d (n + 2) (n + 1)).hom c) = 0
      exact hPC_dd n c
  let KB : ChainComplex (ModuleCat.{0} R) ℕ :=
    ChainComplex.of (fun n => ModuleCat.of R (PA.complex.X n × PC.complex.X n)) dB hdB_sq
  -- Short exact sequence of chain complexes 0 → PA → KB → PC → 0
  let ιK : PA.complex ⟶ KB :=
    { f := fun n => ModuleCat.ofHom (LinearMap.inl R (PA.complex.X n) (PC.complex.X n))
      comm' := fun n m hnm => by
        cases hnm
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        ext
        · change ((KB.d (m + 1) m).hom (a, 0)).1 = (PA.complex.d (m + 1) m).hom a
          simp [KB, ChainComplex.of_d, dB]
        · change ((KB.d (m + 1) m).hom (a, 0)).2 = 0
          simp [KB, ChainComplex.of_d, dB] }
  let πK : KB ⟶ PC.complex :=
    { f := fun n => ModuleCat.ofHom (LinearMap.snd R (PA.complex.X n) (PC.complex.X n))
      comm' := fun n m hnm => by
        cases hnm
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        rintro ⟨a, c⟩
        change (PC.complex.d (m + 1) m).hom c = ((KB.d (m + 1) m).hom (a, c)).2
        simp [KB, ChainComplex.of_d, dB] }
  have hS_zero : (ιK ≫ πK) = 0 := by
    ext n a
    rfl
  let SK : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ) := ShortComplex.mk ιK πK hS_zero
  -- Check KB is a ProjectiveResolution of B via εB!
  have hKB_proj (n : ℕ) : Module.Projective R (KB.X n) := by
    let _ := hPA_proj n
    let _ := hPC_proj n
    change Module.Projective R (PA.complex.X n × PC.complex.X n)
    infer_instance
  have hps0 (c : PC.complex.X 0) : p (s0 c) = εC c := LinearMap.congr_fun hs0 c
  have hεB_surj : Function.Surjective εB := fun b => by
    obtain ⟨c, hc⟩ := hεC_surj (p b)
    have hker : b - s0 c ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, map_sub, hps0 c, hc, sub_self]
    rw [← hip] at hker
    obtain ⟨a0, ha0⟩ := hker
    obtain ⟨a, rfl⟩ := hεA_surj a0
    refine ⟨(a, c), ?_⟩
    change i (εA a) + s0 c = b
    rw [ha0, sub_add_cancel]
  have hεB_comp (x : KB.X 1) : εB ((KB.d 1 0).hom x) = 0 := by
    rcases x with ⟨a, c⟩
    change i (εA ((PA.complex.d 1 0).hom a + h 0 c)) + s0 ((PC.complex.d 1 0).hom c) = 0
    rw [map_add, map_add, hεA_comp a, map_zero, zero_add, hh0 c]
  have hεB_exact (x : KB.X 0) (hx : εB x = 0) : ∃ y : KB.X 1, (KB.d 1 0).hom y = x := by
    rcases x with ⟨a, c⟩
    change i (εA a) + s0 c = 0 at hx
    have hpc : εC c = 0 := by
      have hp0 := congrArg p hx
      rw [map_add, map_zero, hps0 c] at hp0
      have hi0 : p (i (εA a)) = 0 := by
        rw [← LinearMap.mem_ker, ← hip]; exact ⟨εA a, rfl⟩
      rw [hi0, zero_add] at hp0
      exact hp0
    obtain ⟨c1, hc1⟩ := hεC_exact c hpc
    have ha_ker : εA (a - h 0 c1) = 0 := by
      apply hi
      rw [map_zero, map_sub, map_sub]
      have h1 := hh0 c1
      rw [hc1] at h1
      have hia : i (εA a) = - s0 c := eq_neg_of_add_eq_zero_left hx
      have hih : i (εA (h 0 c1)) = - s0 c := eq_neg_of_add_eq_zero_left h1
      rw [hia, hih, sub_self]
    obtain ⟨a1, ha1⟩ := hεA_exact _ ha_ker
    refine ⟨(a1, c1), ?_⟩
    change ((PA.complex.d 1 0).hom a1 + h 0 c1, (PC.complex.d 1 0).hom c1) = (a, c)
    ext
    · rw [ha1, sub_add_cancel]
    · exact hc1
  have hKB_exact (n : ℕ) (x : KB.X (n + 1)) (hx : (KB.d (n + 1) n).hom x = 0) :
      ∃ y : KB.X (n + 2), (KB.d (n + 2) (n + 1)).hom y = x := by
    rcases x with ⟨a, c⟩
    have hx' : ((PA.complex.d (n + 1) n).hom a + h n c, (PC.complex.d (n + 1) n).hom c) = (0, 0) := by
      simpa [KB, ChainComplex.of_d, dB] using hx
    have hx1 : (PA.complex.d (n + 1) n).hom a + h n c = 0 := congrArg Prod.fst hx'
    have hx2 : (PC.complex.d (n + 1) n).hom c = 0 := congrArg Prod.snd hx'
    obtain ⟨c1, hc1⟩ := hPC_exact n c hx2
    have ha_ker : (PA.complex.d (n + 1) n).hom (a - h (n + 1) c1) = 0 := by
      rw [map_sub]
      have h1 := hh_succ n c1
      rw [hc1] at h1
      have h2 : (PA.complex.d (n + 1) n).hom a = - h n c := eq_neg_of_add_eq_zero_left hx1
      have h3 : (PA.complex.d (n + 1) n).hom (h (n + 1) c1) = - h n c := eq_neg_of_add_eq_zero_left h1
      rw [h2, h3, sub_self]
    obtain ⟨a1, ha1⟩ := hPA_exact n _ ha_ker
    refine ⟨(a1, c1), ?_⟩
    have hd_eq : (KB.d (n + 2) (n + 1)).hom (a1, c1) =
        ((PA.complex.d (n + 2) (n + 1)).hom a1 + h (n + 1) c1,
          (PC.complex.d (n + 2) (n + 1)).hom c1) :=
      congrArg (fun φ : KB.X (n + 2) ⟶ KB.X (n + 1) => φ.hom (a1, c1))
        (ChainComplex.of_d _ dB (n + 1))
    rw [hd_eq]
    ext
    · rw [ha1, sub_add_cancel]
    · exact hc1
  let PB : ProjectiveResolution (ModuleCat.of R B) :=
    projectiveResolutionOfExact B KB hKB_proj εB hεB_surj hεB_comp hεB_exact hKB_exact
  have hcomm_i : (ιK.f 0 ≫ PB.π.f 0) = (PA.π.f 0 ≫ ModuleCat.ofHom i) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change εB (a, 0) = i (εA a)
    simp [εB]
  have hcomm_p : (πK.f 0 ≫ PC.π.f 0) = (PB.π.f 0 ≫ ModuleCat.ofHom p) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, c⟩
    change εC c = p (εB (a, c))
    simp only [εB, LinearMap.coprod_apply, map_add, LinearMap.comp_apply]
    have hi0 : p (i (εA a)) = 0 := by
      rw [← LinearMap.mem_ker, ← hip]; exact ⟨εA a, rfl⟩
    rw [hi0, zero_add, hps0 c]
  let F := (tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R M)
  let SM : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ) :=
    SK.map (F.mapHomologicalComplex (ComplexShape.down ℕ))
  have hSM_exact : SM.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    let split_n : (SK.map (HomologicalComplex.eval _ _ n)).Splitting :=
      { r := ModuleCat.ofHom (LinearMap.fst R (PA.complex.X n) (PC.complex.X n))
        s := ModuleCat.ofHom (LinearMap.inr R (PA.complex.X n) (PC.complex.X n))
        f_r := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl
        s_g := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro c; rfl
        id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨a, c⟩
          change (a, 0) + (0, c) = (a, c)
          ext <;> simp }
    let split_Mn : (SM.map (HomologicalComplex.eval _ _ n)).Splitting :=
      split_n.map F
    exact split_Mn.shortExact
  let eA (n : ℕ) : torMod R M A n ≅ SM.X₁.homology n := PA.isoLeftDerivedObj F n
  let eB (n : ℕ) : torMod R M B n ≅ SM.X₂.homology n := PB.isoLeftDerivedObj F n
  let eC (n : ℕ) : torMod R M C n ≅ SM.X₃.homology n := PC.isoLeftDerivedObj F n
  let δ (n : ℕ) : torMod R M C (n + 1) →ₗ[R] torMod R M A n :=
    ((eC (n + 1)).hom ≫ hSM_exact.δ (n + 1) n rfl ≫ (eA n).inv).hom
  have htor_i_hom (n : ℕ) (x : torMod R M A n) :
      (eB n).hom.hom (torMap M i n x) = (HomologicalComplex.homologyMap SM.f n).hom ((eA n).hom.hom x) :=
    congrArg (fun φ : torMod R M A n ⟶ SM.X₂.homology n => φ.hom x)
      (ProjectiveResolution.isoLeftDerivedObj_hom_naturality (ModuleCat.ofHom i) PA PB ιK hcomm_i F n)
  have htor_p_hom (n : ℕ) (x : torMod R M B n) :
      (eC n).hom.hom (torMap M p n x) = (HomologicalComplex.homologyMap SM.g n).hom ((eB n).hom.hom x) :=
    congrArg (fun φ : torMod R M B n ⟶ SM.X₃.homology n => φ.hom x)
      (ProjectiveResolution.isoLeftDerivedObj_hom_naturality (ModuleCat.ofHom p) PB PC πK hcomm_p F n)
  have iso_hom_inv {X Y : ModuleCat.{0} R} (e : X ≅ Y) (y : Y) :
      e.hom.hom (e.inv.hom y) = y :=
    congrArg (fun φ : Y ⟶ Y => φ.hom y) e.inv_hom_id
  have iso_inv_hom {X Y : ModuleCat.{0} R} (e : X ≅ Y) (x : X) :
      e.inv.hom (e.hom.hom x) = x :=
    congrArg (fun φ : X ⟶ X => φ.hom x) e.hom_inv_id
  refine ⟨δ, ?_, ?_, ?_⟩
  · intro n x
    have hex := (ShortComplex.moduleCat_exact_iff _).mp (hSM_exact.homology_exact₁ (n + 1) n rfl)
    have h1 : torMap M i n x = 0 ↔
        (HomologicalComplex.homologyMap SM.f n).hom ((eA n).hom.hom x) = 0 := by
      rw [← htor_i_hom n x]
      exact (eB n).toLinearEquiv.map_eq_zero_iff.symm
    rw [h1]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hex ((eA n).hom.hom x) hx
      refine ⟨(eC (n + 1)).inv.hom y, ?_⟩
      change (eA n).inv.hom ((hSM_exact.δ (n + 1) n rfl).hom ((eC (n + 1)).hom.hom ((eC (n + 1)).inv.hom y))) = x
      rw [iso_hom_inv (eC (n + 1)) y, hy]
      exact iso_inv_hom (eA n) x
    · rintro ⟨z, rfl⟩
      have hcomp := congrArg (fun φ : SM.X₃.homology (n + 1) ⟶ SM.X₂.homology n =>
        φ.hom ((eC (n + 1)).hom.hom z)) (hSM_exact.δ_comp (n + 1) n rfl)
      change (HomologicalComplex.homologyMap SM.f n).hom
        ((eA n).hom.hom ((eA n).inv.hom ((hSM_exact.δ (n + 1) n rfl).hom ((eC (n + 1)).hom.hom z)))) = 0
      rw [iso_hom_inv (eA n)]
      exact hcomp
  · intro n x
    have hex := (ShortComplex.moduleCat_exact_iff _).mp (hSM_exact.homology_exact₂ n)
    have h1 : torMap M p n x = 0 ↔
        (HomologicalComplex.homologyMap SM.g n).hom ((eB n).hom.hom x) = 0 := by
      rw [← htor_p_hom n x]
      exact (eC n).toLinearEquiv.map_eq_zero_iff.symm
    rw [h1]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hex ((eB n).hom.hom x) hx
      refine ⟨(eA n).inv.hom y, ?_⟩
      apply (eB n).toLinearEquiv.injective
      change (eB n).hom.hom (torMap M i n ((eA n).inv.hom y)) = (eB n).hom.hom x
      rw [htor_i_hom n, iso_hom_inv (eA n) y, hy]
    · rintro ⟨z, rfl⟩
      rw [htor_i_hom n]
      have hzero : (HomologicalComplex.homologyMap SM.f n ≫ HomologicalComplex.homologyMap SM.g n) = 0 := by
        rw [← HomologicalComplex.homologyMap_comp, SM.zero, HomologicalComplex.homologyMap_zero]
      exact congrArg (fun φ : SM.X₁.homology n ⟶ SM.X₃.homology n => φ.hom ((eA n).hom.hom z)) hzero
  · intro n x
    have hex := (ShortComplex.moduleCat_exact_iff _).mp (hSM_exact.homology_exact₃ (n + 1) n rfl)
    have h1 : δ n x = 0 ↔
        (hSM_exact.δ (n + 1) n rfl).hom ((eC (n + 1)).hom.hom x) = 0 := by
      change (eA n).inv.hom ((hSM_exact.δ (n + 1) n rfl).hom ((eC (n + 1)).hom.hom x)) = 0 ↔ _
      exact (eA n).toLinearEquiv.symm.map_eq_zero_iff
    rw [h1]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hex ((eC (n + 1)).hom.hom x) hx
      refine ⟨(eB (n + 1)).inv.hom y, ?_⟩
      apply (eC (n + 1)).toLinearEquiv.injective
      change (eC (n + 1)).hom.hom (torMap M p (n + 1) ((eB (n + 1)).inv.hom y)) = (eC (n + 1)).hom.hom x
      rw [htor_p_hom (n + 1), iso_hom_inv (eB (n + 1)) y, hy]
    · rintro ⟨z, rfl⟩
      rw [htor_p_hom (n + 1)]
      exact congrArg (fun φ : SM.X₂.homology (n + 1) ⟶ SM.X₁.homology n =>
        φ.hom ((eB (n + 1)).hom.hom z)) (hSM_exact.comp_δ (n + 1) n rfl)


end TorLES
end SerreTorSESAdditivity
end

section
open IsLocalRing Module Ideal CategoryTheory Limits MonoidalCategory TensorProduct Function

namespace SerreTorSESAdditivity

lemma exists_finite_free_surj {R : Type} [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (r : ℕ) (f : (Fin r → R) →ₗ[R] M), Function.Surjective f := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let e := s.equivFin
  let g : (Fin s.card → R) →ₗ[R] M :=
    Fintype.linearCombination R (fun i : Fin s.card => (e.symm i : M))
  refine ⟨s.card, g, fun m => ?_⟩
  have hm : m ∈ Submodule.span R (Set.range fun i : Fin s.card => (e.symm i : M)) := by
    have hr : Set.range (fun i : Fin s.card => (e.symm i : M)) = (s : Set M) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).property
      · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
    rw [hr, hs]
    exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hm
  obtain ⟨c, hc⟩ := hm
  exact ⟨c, by simpa [g, Fintype.linearCombination_apply] using hc⟩

/-- If `(P ⊔ Q).radical = maximalIdeal S`, then any finitely generated `S`-module annihilated
by `P ⊔ Q` has finite length. -/
lemma length_ne_top_of_annihilated_radical_eq_maximalIdeal
    {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {I : Ideal S} (hI : I.radical = maximalIdeal S)
    {X : Type} [AddCommGroup X] [Module S X] [Module.Finite S X]
    (hann : ∀ a ∈ I, ∀ x : X, a • x = 0) :
    Module.length S X ≠ ⊤ := by
  have hI_le : I ≤ maximalIdeal S := hI ▸ Ideal.le_radical
  have hI_ne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal S).ne_top (top_unique (h ▸ hI_le))
  let _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  have hkd0 : Ring.KrullDimLE 0 (S ⧸ I) := by
    rw [Ring.krullDimLE_zero_iff]
    intro p hp
    let q := p.comap (Ideal.Quotient.mk I)
    have hq_prime : q.IsPrime := Ideal.IsPrime.comap (Ideal.Quotient.mk I)
    have hIq : I ≤ q := by
      intro a ha
      change Ideal.Quotient.mk I a ∈ p
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact zero_mem p
    have hm_le_q : maximalIdeal S ≤ q := by
      rw [← hI]
      exact hq_prime.radical_le_iff.mpr hIq
    have hq_eq : q = maximalIdeal S :=
      le_antisymm (IsLocalRing.le_maximalIdeal hq_prime.ne_top) hm_le_q
    have hq_max : q.IsMaximal := hq_eq ▸ maximalIdeal.isMaximal S
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => hp.ne_top (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one), fun J x hJp hxp hxJ => ?_⟩
    have hqJ : q ≤ J.comap (Ideal.Quotient.mk I) := fun a ha => hJp ha
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hyq : y ∉ q := hxp
    have hyJ : y ∈ J.comap (Ideal.Quotient.mk I) := hxJ
    have hJ_top : J.comap (Ideal.Quotient.mk I) = ⊤ := by
      by_contra hne
      exact hyq (hq_max.eq_of_le hne hqJ ▸ hyJ)
    have h1 : (1 : S) ∈ J.comap (Ideal.Quotient.mk I) := hJ_top ▸ Submodule.mem_top
    exact h1
  let _ : IsArtinianRing (S ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  let _ : Module (S ⧸ I) X :=
    Module.compHom X (Ideal.Quotient.lift I (Module.toAddMonoidEnd S X)
      (fun a ha => AddMonoidHom.ext fun x => hann a ha x))
  have hst : IsScalarTower S (S ⧸ I) X :=
    ⟨fun s c x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      change (s * a) • x = s • (a • x)
      exact mul_smul s a x⟩
  let _ : Module.Finite (S ⧸ I) X := Module.Finite.of_restrictScalars_finite S (S ⧸ I) X
  let _ : IsNoetherian (S ⧸ I) X := isNoetherian_of_isNoetherianRing_of_finite (S ⧸ I) X
  let _ : IsArtinian (S ⧸ I) X := by
    obtain ⟨r, g, hg⟩ := exists_finite_free_surj (R := S ⧸ I) X
    exact isArtinian_of_surjective (Fin r → S ⧸ I) g hg
  rw [Module.length_eq_of_surjective (S := S) (R := S ⧸ I) (M := X) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

noncomputable def z58 {R:Type} [CommRing R]
  {A B:Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (f:A →ₗ[R] B) (N:Type) [AddCommGroup N] [Module R N] (i : ℕ) :
  torMod R A N i →ₗ[R] torMod R B N i :=
 (((Tor (ModuleCat.{0} R) i).map (ModuleCat.ofHom f)).app (ModuleCat.of R N)).hom
lemma z65 {R:Type} [CommRing R]
  {A B C:Type} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (i:A →ₗ[R] B) (p:B →ₗ[R] C)
  (hi:Injective i) (hp:Surjective p)
  (hip:LinearMap.range i=LinearMap.ker p)
  (N:Type) [AddCommGroup N] [Module R N] :
  ∃ δ : ∀ n : ℕ,torMod R C N (n+1) →ₗ[R] torMod R A N n,(∀ n,Function.Exact (δ n) (z58 i N n))∧(∀ n,Function.Exact (z58 i N n) (z58 p N n))∧(∀ n,Function.Exact (z58 p N (n+1)) (δ n)):=by
 let PN:=projectiveResolution (ModuleCat.of R N);let FA:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R A);let FB:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R B);let FC:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R C);let KA:=(FA.mapHomologicalComplex (ComplexShape.down ℕ)).obj PN.complex;let KB:=(FB.mapHomologicalComplex (ComplexShape.down ℕ)).obj PN.complex
 let KC:=(FC.mapHomologicalComplex (ComplexShape.down ℕ)).obj PN.complex;let ηi:FA ⟶ FB:=(tensoringLeft (ModuleCat.{0} R)).map (ModuleCat.ofHom i);let ηp:FB ⟶ FC:=(tensoringLeft (ModuleCat.{0} R)).map (ModuleCat.ofHom p);let fi:KA ⟶ KB:=(NatTrans.mapHomologicalComplex ηi (ComplexShape.down ℕ)).app PN.complex
 let fp:KB ⟶ KC:=(NatTrans.mapHomologicalComplex ηp (ComplexShape.down ℕ)).app PN.complex
 have q5:(fi ≫ fp)=0:=by
  apply HomologicalComplex.hom_ext;intro n
  have hpi:p.comp i=0:=by
   ext a;rw [LinearMap.comp_apply,LinearMap.zero_apply,← LinearMap.mem_ker,← hip];exact ⟨a,rfl⟩
  apply ModuleCat.hom_ext;apply TensorProduct.ext';intro a y;change p (i a) ⊗ₜ[R] y=0;have : p (i a)=0:=LinearMap.congr_fun hpi a;rw [this,zero_tmul]
 let S:ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ):=ShortComplex.mk fi fp q5
 have q3:S.ShortExact:=by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact;intro n;have q1:Module.Projective R (PN.complex.X n):=ModuleCat.projective_of_module_projective (P:=PN.complex.X n);have q2:Module.Flat R (PN.complex.X n):=inferInstance
  have q4:Mono (S.map (HomologicalComplex.eval _ _ n)).f:=by
   rw [ModuleCat.mono_iff_injective];exact Module.Flat.rTensor_preserves_injective_linearMap i hi
  have q7:Epi (S.map (HomologicalComplex.eval _ _ n)).g:=by
   rw [ModuleCat.epi_iff_surjective];exact LinearMap.rTensor_surjective (PN.complex.X n) hp
  have hex:(S.map (HomologicalComplex.eval _ _ n)).Exact:=by
   rw [ShortComplex.moduleCat_exact_iff];intro x hx;exact (rTensor_exact (PN.complex.X n) (LinearMap.exact_iff.mpr hip.symm) hp x).mp hx
  exact { exact:=hex,mono_f:=q4,epi_g:=q7 }
 let eA (n : ℕ) : torMod R A N n ≅ KA.homology n:=PN.isoLeftDerivedObj FA n;let eB (n : ℕ) : torMod R B N n ≅ KB.homology n:=PN.isoLeftDerivedObj FB n;let eC (n : ℕ) : torMod R C N n ≅ KC.homology n:=PN.isoLeftDerivedObj FC n;let δ (n : ℕ) : torMod R C N (n+1) →ₗ[R] torMod R A N n:=((eC (n+1)).hom ≫ q3.δ (n+1) n rfl ≫ (eA n).inv).hom
 have q0:∀ {X Y:Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
   (f:X →ₗ[R] Y) (n : ℕ) (x:torMod R X N n),
   let FX:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R X);let FY:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R Y);let η : FX ⟶ FY:=(tensoringLeft (ModuleCat.{0} R)).map (ModuleCat.ofHom f);let φ := (NatTrans.mapHomologicalComplex η (ComplexShape.down ℕ)).app PN.complex
   (PN.isoLeftDerivedObj FY n).hom.hom (z58 f N n x)=(HomologicalComplex.homologyMap φ n).hom ((PN.isoLeftDerivedObj FX n).hom.hom x):=by
  intro X Y _ _ _ _ f n x FX FY η φ;have h0:=ProjectiveResolution.leftDerived_app_eq η PN n
  have h1:CategoryStruct.comp ((NatTrans.leftDerived η n).app (ModuleCat.of R N))
    (PN.isoLeftDerivedObj FY n).hom =
    CategoryStruct.comp (PN.isoLeftDerivedObj FX n).hom
     ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n).map φ):=by
   rw [h0,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact congrArg (fun ψ : torMod R X N n ⟶ ((FY.mapHomologicalComplex _).obj PN.complex).homology n =>
   ψ.hom x) h1
 have htor_i (n : ℕ) (x:torMod R A N n) :
   (eB n).hom.hom (z58 i N n x)=(HomologicalComplex.homologyMap S.f n).hom ((eA n).hom.hom x) :=
  q0 i n x
 have htor_p (n : ℕ) (x:torMod R B N n) :
   (eC n).hom.hom (z58 p N n x)=(HomologicalComplex.homologyMap S.g n).hom ((eB n).hom.hom x) :=
  q0 p n x
 have iso_hom_inv {X Y:ModuleCat.{0} R} (e:X ≅ Y) (y:Y) : e.hom.hom (e.inv.hom y)=y :=
  congrArg (fun φ : Y ⟶ Y => φ.hom y) e.inv_hom_id
 have iso_inv_hom {X Y:ModuleCat.{0} R} (e:X ≅ Y) (x:X) : e.inv.hom (e.hom.hom x)=x :=
  congrArg (fun φ : X ⟶ X => φ.hom x) e.hom_inv_id
 refine ⟨δ,?_,?_,?_⟩
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (q3.homology_exact₁ (n+1) n rfl)
  have h1:z58 i N n x=0↔(HomologicalComplex.homologyMap S.f n).hom ((eA n).hom.hom x)=0:=by
   rw [← htor_i n x];exact (eB n).toLinearEquiv.map_eq_zero_iff.symm
  rw [h1];constructor
  ·
   intro hx;obtain ⟨y,hy⟩:=hex ((eA n).hom.hom x) hx
   refine ⟨(eC (n+1)).inv.hom y,?_⟩
   change (eA n).inv.hom ((q3.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom ((eC (n+1)).inv.hom y)))=x;rw [iso_hom_inv (eC (n+1)) y,hy];exact iso_inv_hom (eA n) x
  ·
   rintro ⟨z,rfl⟩
   have q6:=congrArg (fun φ : S.X₃.homology (n+1) ⟶ S.X₂.homology n =>
    φ.hom ((eC (n+1)).hom.hom z)) (q3.δ_comp (n+1) n rfl)
   change (HomologicalComplex.homologyMap S.f n).hom
    ((eA n).hom.hom ((eA n).inv.hom ((q3.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom z))))=0
   rw [iso_hom_inv (eA n)];exact q6
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (q3.homology_exact₂ n)
  have h1:z58 p N n x=0↔(HomologicalComplex.homologyMap S.g n).hom ((eB n).hom.hom x)=0:=by
   rw [← htor_p n x];exact (eC n).toLinearEquiv.map_eq_zero_iff.symm
  rw [h1];constructor
  ·
   intro hx;obtain ⟨y,hy⟩:=hex ((eB n).hom.hom x) hx
   refine ⟨(eA n).inv.hom y,?_⟩
   apply (eB n).toLinearEquiv.injective;change (eB n).hom.hom (z58 i N n ((eA n).inv.hom y))=(eB n).hom.hom x;rw [htor_i n,iso_hom_inv (eA n) y,hy]
  ·
   rintro ⟨z,rfl⟩;rw [htor_i n]
   have hzero':(HomologicalComplex.homologyMap S.f n ≫ HomologicalComplex.homologyMap S.g n)=0:=by
    rw [← HomologicalComplex.homologyMap_comp,S.zero,HomologicalComplex.homologyMap_zero]
   exact congrArg (fun φ : S.X₁.homology n ⟶ S.X₃.homology n => φ.hom ((eA n).hom.hom z)) hzero'
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (q3.homology_exact₃ (n+1) n rfl)
  have h1 : δ n x=0↔(q3.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom x)=0:=by
   change (eA n).inv.hom ((q3.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom x))=0↔_;exact (eA n).toLinearEquiv.symm.map_eq_zero_iff
  rw [h1];constructor
  ·
   intro hx;obtain ⟨y,hy⟩:=hex ((eC (n+1)).hom.hom x) hx
   refine ⟨(eB (n+1)).inv.hom y,?_⟩
   apply (eC (n+1)).toLinearEquiv.injective;change (eC (n+1)).hom.hom (z58 p N (n+1) ((eB (n+1)).inv.hom y))=(eC (n+1)).hom.hom x;rw [htor_p (n+1),iso_hom_inv (eB (n+1)) y,hy]
  ·
   rintro ⟨z,rfl⟩;rw [htor_p (n+1)]
   exact congrArg (fun φ : S.X₂.homology (n+1) ⟶ S.X₁.homology n =>
    φ.hom ((eB (n+1)).hom.hom z)) (q3.comp_δ (n+1) n rfl)
lemma z66 {R:Type} [CommRing R]
  {A B:Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (f:A →ₗ[R] B) (N:Type) [AddCommGroup N] [Module R N] (x:torMod R A N 0) :
  torZeroEquiv R B N (z58 f N 0 x)=LinearMap.rTensor N f (torZeroEquiv R A N x):=by
 let PN:=projectiveResolution (ModuleCat.of R N);let FA:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R A);let FB:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R B);let η : FA ⟶ FB:=(tensoringLeft (ModuleCat.{0} R)).map (ModuleCat.ofHom f)
 have hop:CategoryStruct.comp
   (HomologicalComplex.opcyclesMap ((NatTrans.mapHomologicalComplex η _).app PN.complex) 0)
   (PN.fromLeftDerivedZero' FB) =
   CategoryStruct.comp (PN.fromLeftDerivedZero' FA) (η.app (ModuleCat.of R N)):=by
  simp only [← cancel_epi (HomologicalComplex.pOpcycles _ _),HomologicalComplex.p_opcyclesMap_assoc,ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc];exact (η.naturality (PN.π.f 0)).symm
 have h1:CategoryStruct.comp ((NatTrans.leftDerived η 0).app (ModuleCat.of R N))
   (FB.fromLeftDerivedZero.app (ModuleCat.of R N)) =
   CategoryStruct.comp (FA.fromLeftDerivedZero.app (ModuleCat.of R N))
    (η.app (ModuleCat.of R N)):=by
  rw [ProjectiveResolution.fromLeftDerivedZero_eq PN FA,ProjectiveResolution.fromLeftDerivedZero_eq PN FB,ProjectiveResolution.leftDerived_app_eq η PN 0];simp only [Category.assoc,Iso.inv_hom_id_assoc];congr 1;let φ := (NatTrans.mapHomologicalComplex η (ComplexShape.down ℕ)).app PN.complex
  have hι : CategoryStruct.comp (HomologicalComplex.homologyMap φ 0)
    (HomologicalComplex.homologyι ((FB.mapHomologicalComplex _).obj PN.complex) 0) =
    CategoryStruct.comp
     (HomologicalComplex.homologyι ((FA.mapHomologicalComplex _).obj PN.complex) 0)
     (HomologicalComplex.opcyclesMap φ 0) :=
   HomologicalComplex.homologyι_naturality φ 0
  change CategoryStruct.comp (HomologicalComplex.homologyMap φ 0)
   (CategoryStruct.comp (HomologicalComplex.homologyι ((FB.mapHomologicalComplex _).obj PN.complex) 0)
    (PN.fromLeftDerivedZero' FB)) =
   CategoryStruct.comp
    (HomologicalComplex.homologyι ((FA.mapHomologicalComplex _).obj PN.complex) 0)
    (CategoryStruct.comp (PN.fromLeftDerivedZero' FA) (η.app (ModuleCat.of R N)))
  rw [← Category.assoc,hι,Category.assoc,hop]
 exact congrArg (fun φ : torMod R A N 0 ⟶ ModuleCat.of R (B ⊗[R] N) => φ.hom x) h1
lemma z67 {R:Type} [CommRing R]
  (M N:Type) [AddCommGroup M] [Module R M] [Module.Flat R M]
  [AddCommGroup N] [Module R N] (i : ℕ) :
  Subsingleton (torMod R M N (i+1)):=by
 let PN:=projectiveResolution (ModuleCat.of R N);let F:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R M);let e:torMod R M N (i+1) ≅ ((F.mapHomologicalComplex _).obj PN.complex).homology (i+1):=PN.isoLeftDerivedObj F (i+1)
 have hex:((F.mapHomologicalComplex _).obj PN.complex).ExactAt (i+1):=by
  rw [HomologicalComplex.exactAt_iff' _ (i+2) (i+1) i (by simp) (by simp)];rw [ShortComplex.moduleCat_exact_iff]
  have q1:Function.Exact (PN.complex.d (i+2) (i+1)).hom (PN.complex.d (i+1) i).hom:=by
   intro x;constructor
   · exact (ShortComplex.moduleCat_exact_iff _).mp (PN.exact_succ i) x
   ·
    rintro ⟨y,rfl⟩
    exact congrArg (fun φ : PN.complex.X (i+2) ⟶ PN.complex.X i => φ.hom y)
     (PN.complex.d_comp_d (i+2) (i+1) i)
  intro t ht;exact (Module.Flat.lTensor_exact M q1 t).mp ht
 have q0:IsZero (((F.mapHomologicalComplex _).obj PN.complex).homology (i+1)):=hex.isZero_homology;exact ModuleCat.isZero_iff_subsingleton.mp (IsZero.of_iso q0 e)
private lemma z68 {R:Type} [CommRing R]
  {A B C:ModuleCat.{0} R}
  (f:A →ₗ[R] B) (g:B →ₗ[R] C) (hf:Injective f) (hfg:Function.Exact f g) :
  Nonempty (A ≃ₗ[R] LinearMap.ker g):=by
 refine ⟨LinearEquiv.ofBijective
  {
   toFun:=fun a=>⟨f a,LinearMap.mem_ker.mpr ((hfg (f a)).mpr ⟨a,rfl⟩)⟩
   map_add':=fun x y=>Subtype.ext (map_add f x y)
   map_smul':=fun r x=>Subtype.ext (map_smul f r x) }
  ⟨fun x y h=>hf (congrArg Subtype.val h),fun ⟨b,hb⟩=>let ⟨a,ha⟩:=(hfg b).mp (LinearMap.mem_ker.mp hb);⟨a,Subtype.ext ha⟩⟩⟩
private lemma z69 {R:Type} [CommRing R]
    {A B A' B':ModuleCat.{0} R}
    (f:A →ₗ[R] B) (f':A' →ₗ[R] B')
    (eA:A ≃ₗ[R] A') (eB:B ≃ₗ[R] B')
    (hsq:∀ a,eB (f a)=f' (eA a)) :
    Nonempty (LinearMap.ker f ≃ₗ[R] LinearMap.ker f') :=
  ⟨{ toFun:=fun x=>⟨eA x.1,by rw [LinearMap.mem_ker,← hsq x.1,LinearMap.mem_ker.mp x.2,map_zero]⟩
     invFun:=fun y=>⟨eA.symm y.1,by
       rw [LinearMap.mem_ker];apply eB.injective;rw [map_zero,hsq,eA.apply_symm_apply]
       exact LinearMap.mem_ker.mp y.2⟩
     map_add':=fun _ _=>Subtype.ext (map_add eA _ _)
     map_smul':=fun _ _=>Subtype.ext (map_smul eA _ _)
     left_inv:=fun _=>Subtype.ext (eA.symm_apply_apply _)
     right_inv:=fun _=>Subtype.ext (eA.apply_symm_apply _) }⟩
private lemma z70 {R M N F K:Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup F] [Module R F] [Module.Projective R F] [Module.Flat R F]
  [AddCommGroup K] [Module R K]
  (incl:K →ₗ[R] F) (p:F →ₗ[R] M)
  (q1:Injective incl) (hp:Surjective p)
  (hex:LinearMap.range incl=LinearMap.ker p) :
  Nonempty (torMod R M N 1 ≃ₗ[R] torMod R N M 1) ∧
  (∀ k : ℕ,Nonempty (torMod R K N (k+1) ≃ₗ[R] torMod R N K (k+1))→Nonempty (torMod R M N (k+2) ≃ₗ[R] torMod R N M (k+2))):=by
 obtain ⟨δL,hL1,_,hL3⟩:=z65 incl p q1 hp hex N;obtain ⟨δR,hR1,_,hR3⟩:=horseshoe_tor_les N incl p q1 hp hex;constructor
 ·
  have : Subsingleton (torMod R F N 1):=z67 F N 0;have : Subsingleton (torMod R N F 1):=tor_succ_subsingleton_of_projective N F 0
  have hδL_inj:Injective (δL 0):=by
   rw [injective_iff_map_eq_zero];intro x hx;obtain ⟨y,rfl⟩:=(hL3 0 x).mp hx;rw [Subsingleton.elim y 0,map_zero]
  have hδR_inj:Injective (δR 0):=by
   rw [injective_iff_map_eq_zero];intro x hx;obtain ⟨y,rfl⟩:=(hR3 0 x).mp hx;rw [Subsingleton.elim y 0,map_zero]
  obtain ⟨eL1⟩:=z68 (δL 0) (z58 incl N 0) hδL_inj (hL1 0);obtain ⟨eR1⟩:=z68 (δR 0) (torMap N incl 0) hδR_inj (hR1 0);let q2:torMod R K N 0 ≃ₗ[R] torMod R N K 0:=(torZeroEquiv R K N).trans ((TensorProduct.comm R K N).trans (torZeroEquiv R N K).symm);let q0:torMod R F N 0 ≃ₗ[R] torMod R N F 0:=(torZeroEquiv R F N).trans ((TensorProduct.comm R F N).trans (torZeroEquiv R N F).symm)
  have hsq:∀ x:torMod R K N 0,q0 (z58 incl N 0 x)=torMap N incl 0 (q2 x):=fun x=>by
   apply (torZeroEquiv R N F).injective;rw [torZeroEquiv_naturality];simp only [q0,q2,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,z66]
   generalize torZeroEquiv R K N x=t
   induction t using TensorProduct.induction_on with
   | zero=>simp
   | tmul k n=>simp
   | add t₁ t₂ ih₁ ih₂=>simp [ih₁,ih₂]
  obtain ⟨eKer⟩:=z69 (z58 incl N 0) (torMap N incl 0) q2 q0 hsq;exact ⟨eL1.trans (eKer.trans eR1.symm)⟩
 ·
  intro k ⟨eIH⟩;have : Subsingleton (torMod R F N (k+2)):=z67 F N (k+1);have : Subsingleton (torMod R N F (k+2)):=tor_succ_subsingleton_of_projective N F (k+1);have : Subsingleton (torMod R F N (k+1)):=z67 F N k;have : Subsingleton (torMod R N F (k+1)):=tor_succ_subsingleton_of_projective N F k
  have hδL_bij:Bijective (δL (k+1)):=by
   constructor
   ·
    rw [injective_iff_map_eq_zero];intro x hx;obtain ⟨y,rfl⟩:=(hL3 (k+1) x).mp hx;rw [Subsingleton.elim y 0,map_zero]
   · intro y;exact (hL1 (k+1) y).mp (Subsingleton.elim _ 0)
  have hδR_bij:Bijective (δR (k+1)):=by
   constructor
   ·
    rw [injective_iff_map_eq_zero];intro x hx;obtain ⟨y,rfl⟩:=(hR3 (k+1) x).mp hx;rw [Subsingleton.elim y 0,map_zero]
   · intro y;exact (hR1 (k+1) y).mp (Subsingleton.elim _ 0)
  exact ⟨(LinearEquiv.ofBijective (δL (k+1)) hδL_bij).trans
   (eIH.trans (LinearEquiv.ofBijective (δR (k+1)) hδR_bij).symm)⟩
lemma z71 {R:Type} [CommRing R] :
  ∀ (i : ℕ) (M N:Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],Nonempty (torMod R M N i ≃ₗ[R] torMod R N M i):=by
 intro i
 induction i with
 | zero =>
  intro M N _ _ _ _;exact ⟨(torZeroEquiv R M N).trans ((TensorProduct.comm R M N).trans (torZeroEquiv R N M).symm)⟩
 | succ i ih =>
  intro M N _ _ _ _;let F:=M →₀ R;let p:F →ₗ[R] M:=Finsupp.linearCombination R id
  have hp:Surjective p:=fun m =>
   ⟨Finsupp.single m 1,by
    dsimp only [p]
    rw [Finsupp.linearCombination_single,one_smul,id_eq]⟩
  let K:=LinearMap.ker p
  have q0:=z70 (R:=R) (M:=M) (N:=N) (F:=F) (K := ↥K)
   K.subtype p Subtype.val_injective hp (Submodule.range_subtype K)
  cases i with
  | zero=>exact q0.1
  | succ k=>exact q0.2 k (ih (↥K) N)
lemma z72 {R:Type} [CommRing R]
  (M N:Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
  Module.intersectionMultiplicity R M N=Module.intersectionMultiplicity R N M:=by
 unfold Module.intersectionMultiplicity
 refine finsum_congr fun i => ?_
 obtain ⟨e⟩:=z71 (R:=R) i M N;rw [e.length_eq]

private lemma support_tensor_subset_inter
    {T : Type} [CommRing T]
    {M N : Type} [AddCommGroup M] [Module T M] [Module.Finite T M]
    [AddCommGroup N] [Module T N] [Module.Finite T N] :
    Module.support T (M ⊗[T] N) ⊆ Module.support T M ∩ Module.support T N := by
  intro q hq
  rw [Module.mem_support_iff_of_finite] at hq
  refine ⟨?_, ?_⟩
  · rw [Module.mem_support_iff_of_finite]
    intro r hr
    apply hq
    rw [Module.mem_annihilator]
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact smul_zero r
    | add x₁ x₂ hx₁ hx₂ => rw [smul_add, hx₁, hx₂, add_zero]
    | tmul m n =>
      rw [TensorProduct.smul_tmul', Module.mem_annihilator.mp hr m, TensorProduct.zero_tmul]
  · rw [Module.mem_support_iff_of_finite]
    intro r hr
    apply hq
    rw [Module.mem_annihilator]
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact smul_zero r
    | add x₁ x₂ hx₁ hx₂ => rw [smul_add, hx₁, hx₂, add_zero]
    | tmul m n =>
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul,
        Module.mem_annihilator.mp hr n, TensorProduct.tmul_zero]

private lemma inter_subset_support_tensor
    {T : Type} [CommRing T]
    {M N : Type} [AddCommGroup M] [Module T M] [Module.Finite T M]
    [AddCommGroup N] [Module T N] [Module.Finite T N] :
    Module.support T M ∩ Module.support T N ⊆ Module.support T (M ⊗[T] N) := by
  rintro q ⟨hqM, hqN⟩
  let Rq := Localization.AtPrime q.asIdeal
  let k := IsLocalRing.ResidueField Rq
  have nt_of_equiv : ∀ {α β : Type} (e : α ≃ β), Nontrivial α → Nontrivial β := fun e h =>
    ⟨let ⟨a, b, hab⟩ := h.exists_pair_ne; ⟨e a, e b, fun h' => hab (e.injective h')⟩⟩
  have hntM : Nontrivial (LocalizedModule q.asIdeal.primeCompl M) :=
    (Module.mem_support_iff (R := T) (M := M)).mp hqM
  have hntN : Nontrivial (LocalizedModule q.asIdeal.primeCompl N) :=
    (Module.mem_support_iff (R := T) (M := N)).mp hqN
  let Mq := Rq ⊗[T] M
  let Nq := Rq ⊗[T] N
  have _ : Nontrivial Mq :=
    nt_of_equiv (IsLocalizedModule.iso q.asIdeal.primeCompl (TensorProduct.mk T Rq M 1)).toEquiv hntM
  have _ : Nontrivial Nq :=
    nt_of_equiv (IsLocalizedModule.iso q.asIdeal.primeCompl (TensorProduct.mk T Rq N 1)).toEquiv hntN
  have _ : Nontrivial (k ⊗[Rq] Mq) := by
    let eMk : k ⊗[Rq] Mq ≃ₗ[Rq] Mq ⧸ (maximalIdeal Rq • (⊤ : Submodule Rq Mq)) :=
      TensorProduct.quotTensorEquivQuotSMul Mq (maximalIdeal Rq)
    have hqnt : Nontrivial (Mq ⧸ (maximalIdeal Rq • (⊤ : Submodule Rq Mq))) := by
      rw [Submodule.Quotient.nontrivial_iff, ne_comm]
      exact Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (IsLocalRing.maximalIdeal_le_jacobson _)
    exact nt_of_equiv eMk.symm.toEquiv hqnt
  have _ : Nontrivial (k ⊗[Rq] Nq) := by
    let eNk : k ⊗[Rq] Nq ≃ₗ[Rq] Nq ⧸ (maximalIdeal Rq • (⊤ : Submodule Rq Nq)) :=
      TensorProduct.quotTensorEquivQuotSMul Nq (maximalIdeal Rq)
    have hqnt : Nontrivial (Nq ⧸ (maximalIdeal Rq • (⊤ : Submodule Rq Nq))) := by
      rw [Submodule.Quotient.nontrivial_iff, ne_comm]
      exact Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (IsLocalRing.maximalIdeal_le_jacobson _)
    exact nt_of_equiv eNk.symm.toEquiv hqnt
  have hntMNk : Nontrivial ((k ⊗[Rq] Mq) ⊗[k] (k ⊗[Rq] Nq)) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : k ⊗[Rq] Mq)
    obtain ⟨y, hy⟩ := exists_ne (0 : k ⊗[Rq] Nq)
    let bM := Module.Basis.ofVectorSpace k (k ⊗[Rq] Mq)
    let bN := Module.Basis.ofVectorSpace k (k ⊗[Rq] Nq)
    have hneM : Nonempty (Module.Basis.ofVectorSpaceIndex k (k ⊗[Rq] Mq)) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact hx (bM.repr.injective (Subsingleton.elim _ _))
    have hneN : Nonempty (Module.Basis.ofVectorSpaceIndex k (k ⊗[Rq] Nq)) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact hy (bN.repr.injective (Subsingleton.elim _ _))
    obtain ⟨i⟩ := hneM
    obtain ⟨j⟩ := hneN
    exact ⟨⟨(bM.tensorProduct bN) (i, j), 0, (bM.tensorProduct bN).ne_zero (i, j)⟩⟩
  let e1 : k ⊗[Rq] (Mq ⊗[Rq] Nq) ≃ₗ[k] (k ⊗[Rq] Mq) ⊗[k] (k ⊗[Rq] Nq) :=
    ((AlgebraTensorModule.assoc Rq Rq k k Mq Nq).symm).trans
      ((AlgebraTensorModule.cancelBaseChange Rq k k (k ⊗[Rq] Mq) Nq).symm)
  let e2 : Rq ⊗[T] (M ⊗[T] N) ≃ₗ[Rq] Mq ⊗[Rq] Nq :=
    ((AlgebraTensorModule.assoc T T Rq Rq M N).symm).trans
      ((AlgebraTensorModule.cancelBaseChange T Rq Rq Mq N).symm)
  let e3 : k ⊗[Rq] (Rq ⊗[T] (M ⊗[T] N)) ≃ₗ[k] (k ⊗[Rq] Mq) ⊗[k] (k ⊗[Rq] Nq) :=
    (AlgebraTensorModule.congr (LinearEquiv.refl k k) e2).trans e1
  have _ : Nontrivial (k ⊗[Rq] (Rq ⊗[T] (M ⊗[T] N))) := nt_of_equiv e3.symm.toEquiv hntMNk
  rw [Module.mem_support_iff_of_finite]
  intro r hr
  by_contra hrq
  have hunit : IsUnit (algebraMap T Rq r) :=
    IsLocalization.map_units Rq (⟨r, hrq⟩ : q.asIdeal.primeCompl)
  have hunitk : IsUnit (algebraMap Rq k (algebraMap T Rq r)) :=
    hunit.map (algebraMap Rq k)
  obtain ⟨z, hz⟩ := exists_ne (0 : k ⊗[Rq] (Rq ⊗[T] (M ⊗[T] N)))
  have hkill : (algebraMap Rq k (algebraMap T Rq r)) • z = 0 := by
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => exact smul_zero _
    | add z₁ z₂ hz₁ hz₂ => rw [smul_add, hz₁, hz₂, add_zero]
    | tmul c w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w₁ w₂ hw₁ hw₂ => rw [TensorProduct.tmul_add, smul_add, hw₁, hw₂, add_zero]
      | tmul s u =>
        calc (algebraMap Rq k (algebraMap T Rq r)) • (c ⊗ₜ[Rq] (s ⊗ₜ[T] u))
            = (algebraMap Rq k (algebraMap T Rq r) * c) ⊗ₜ[Rq] (s ⊗ₜ[T] u) := rfl
          _ = ((algebraMap T Rq r) • c) ⊗ₜ[Rq] (s ⊗ₜ[T] u) := by rw [Algebra.smul_def]
          _ = c ⊗ₜ[Rq] ((algebraMap T Rq r) • (s ⊗ₜ[T] u)) := TensorProduct.smul_tmul _ c _
          _ = c ⊗ₜ[Rq] ((algebraMap T Rq r * s) ⊗ₜ[T] u) := rfl
          _ = c ⊗ₜ[Rq] ((r • s) ⊗ₜ[T] u) := by rw [Algebra.smul_def]
          _ = c ⊗ₜ[Rq] (s ⊗ₜ[T] (r • u)) := by rw [TensorProduct.smul_tmul]
          _ = 0 := by rw [Module.mem_annihilator.mp hr u, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
  exact hz (by
    have hinv := congrArg (fun v => ((hunitk.unit⁻¹ : kˣ) : k) • v) hkill
    rw [smul_zero, smul_smul] at hinv
    have hmul1 : ((hunitk.unit⁻¹ : kˣ) : k) * algebraMap Rq k (algebraMap T Rq r) = 1 := by
      have hu : (hunitk.unit : k) = algebraMap Rq k (algebraMap T Rq r) := hunitk.unit_spec
      calc ((hunitk.unit⁻¹ : kˣ) : k) * algebraMap Rq k (algebraMap T Rq r)
          = ((hunitk.unit⁻¹ : kˣ) : k) * (hunitk.unit : k) := by rw [hu]
        _ = 1 := Units.inv_mul hunitk.unit
    rw [hmul1, one_smul] at hinv
    exact hinv)

private lemma isFiniteLength_iff_supportDim_le_zero
    {T : Type} [CommRing T] [IsNoetherianRing T]
    {X : Type} [AddCommGroup X] [Module T X] [Module.Finite T X] :
    IsFiniteLength T X ↔ Module.supportDim T X ≤ 0 := by
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
  constructor
  · intro hfin
    have hArtX : IsArtinian T X := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
    obtain ⟨s, hs⟩ := ‹Module.Finite T X›
    let φ : T →ₗ[T] (s → X) := {
      toFun := fun t i => t • (i : X)
      map_add' := fun a b => by ext i; exact add_smul a b (i : X)
      map_smul' := fun a b => by ext i; exact mul_smul a b (i : X)
    }
    have hker : LinearMap.ker φ = Module.annihilator T X := by
      ext t
      simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, Module.mem_annihilator, φ,
        LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro h x
        have hx : x ∈ Submodule.span T (s : Set X) := by rw [hs]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro y hy; exact h ⟨y, hy⟩
        · exact smul_zero t
        · intro y z _ _ hy hz; rw [smul_add, hy, hz, add_zero]
        · intro c y _ hy; rw [smul_comm, hy, smul_zero]
      · intro h i; exact h (i : X)
    let emb : (T ⧸ Module.annihilator T X) →ₗ[T] (s → X) :=
      (Module.annihilator T X).liftQ φ (le_of_eq hker.symm)
    have hemb_inj : Function.Injective emb := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
    have hArtQ_T : IsArtinian T (T ⧸ Module.annihilator T X) :=
      isArtinian_of_injective emb hemb_inj
    have hArtQ : IsArtinianRing (T ⧸ Module.annihilator T X) := by
      rw [IsArtinianRing]
      exact isArtinian_of_tower T hArtQ_T
    have hdimLE : Ring.KrullDimLE 0 (T ⧸ Module.annihilator T X) :=
      (isArtinianRing_iff_krullDimLE_zero (R := T ⧸ Module.annihilator T X)).mp hArtQ
    exact (Ring.krullDimLE_iff (R := T ⧸ Module.annihilator T X) (n := 0)).mp hdimLE
  · intro hdim0
    have hdimLE : Ring.KrullDimLE 0 (T ⧸ Module.annihilator T X) :=
      (Ring.krullDimLE_iff (R := T ⧸ Module.annihilator T X) (n := 0)).mpr hdim0
    have hArtQ : IsArtinianRing (T ⧸ Module.annihilator T X) :=
      (isArtinianRing_iff_krullDimLE_zero (R := T ⧸ Module.annihilator T X)).mpr hdimLE
    let actHom : (T ⧸ Module.annihilator T X) →+* AddMonoid.End X :=
      Ideal.Quotient.lift (Module.annihilator T X) (Module.toAddMonoidEnd T X) (by
        intro t ht
        ext x
        exact Module.mem_annihilator.mp ht x)
    let _ : Module (T ⧸ Module.annihilator T X) X := {
      smul := fun r x => actHom r x
      one_smul := fun x => by change actHom 1 x = x; rw [map_one]; rfl
      mul_smul := fun r s x => by change actHom (r * s) x = actHom r (actHom s x); rw [map_mul]; rfl
      smul_zero := fun r => (actHom r).map_zero
      smul_add := fun r x y => (actHom r).map_add x y
      add_smul := fun r s x => by change actHom (r + s) x = actHom r x + actHom s x; rw [map_add]; rfl
      zero_smul := fun x => by change actHom 0 x = 0; rw [map_zero]; rfl
    }
    have hsmul_mk : ∀ (t : T) (x : X),
        (Ideal.Quotient.mk (Module.annihilator T X) t) • x = t • x := fun _ _ => rfl
    have hfinQ : Module.Finite (T ⧸ Module.annihilator T X) X := by
      obtain ⟨s, hs⟩ := ‹Module.Finite T X›
      refine ⟨s, ?_⟩
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Submodule.span T (s : Set X) := by rw [hs]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro y hy; exact Submodule.subset_span hy
      · exact Submodule.zero_mem _
      · intro y z _ _ hy hz; exact Submodule.add_mem _ hy hz
      · intro t y _ hy
        rw [← hsmul_mk t y]
        exact Submodule.smul_mem _ _ hy
    have hArtQX : IsArtinian (T ⧸ Module.annihilator T X) X := inferInstance
    have hArtX : IsArtinian T X := by
      let e : Submodule T X ≃o Submodule (T ⧸ Module.annihilator T X) X := {
        toFun := fun N => {
          carrier := N
          add_mem' := N.add_mem
          zero_mem' := N.zero_mem
          smul_mem' := fun r x hx => by
            obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
            rw [hsmul_mk t x]
            exact N.smul_mem t hx
        }
        invFun := fun N => {
          carrier := N
          add_mem' := N.add_mem
          zero_mem' := N.zero_mem
          smul_mem' := fun t x hx => by
            rw [← hsmul_mk t x]
            exact N.smul_mem (Ideal.Quotient.mk (Module.annihilator T X) t) hx
        }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl
      }
      let embLT : ((· < ·) : Submodule T X → Submodule T X → Prop) ↪r
          ((· < ·) : Submodule (T ⧸ Module.annihilator T X) X →
            Submodule (T ⧸ Module.annihilator T X) X → Prop) := {
        toFun := e
        inj' := e.injective
        map_rel_iff' := e.lt_iff_lt
      }
      exact (isArtinian_iff T X).mpr (RelEmbedding.wellFounded embLT ((isArtinian_iff _ X).mp hArtQX))
    exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, hArtX⟩

lemma isFiniteLength_tensor_of_injective
    {T : Type} [CommRing T] [IsNoetherianRing T]
    {L₁ L₂ N : Type} [AddCommGroup L₁] [Module T L₁] [Module.Finite T L₁]
    [AddCommGroup L₂] [Module T L₂] [Module.Finite T L₂]
    [AddCommGroup N] [Module T N] [Module.Finite T N]
    (f : L₁ →ₗ[T] L₂) (hf : Function.Injective f)
    (hfin : IsFiniteLength T (L₂ ⊗[T] N)) :
    IsFiniteLength T (L₁ ⊗[T] N) := by
  rw [isFiniteLength_iff_supportDim_le_zero] at hfin ⊢
  have hsub : Module.support T (L₁ ⊗[T] N) ⊆ Module.support T (L₂ ⊗[T] N) :=
    support_tensor_subset_inter.trans
      ((Set.inter_subset_inter_left _ (Module.support_subset_of_injective f hf)).trans
        inter_subset_support_tensor)
  exact (Order.krullDim_le_of_strictMono (fun a => ⟨a.1, hsub a.2⟩) (fun _ _ h => h)).trans hfin

lemma isFiniteLength_tensor_of_surjective
    {T : Type} [CommRing T]
    {L₂ L₃ N : Type} [AddCommGroup L₂] [Module T L₂] [AddCommGroup L₃] [Module T L₃]
    [AddCommGroup N] [Module T N]
    (g : L₂ →ₗ[T] L₃) (hg : Function.Surjective g)
    (hfin : IsFiniteLength T (L₂ ⊗[T] N)) :
    IsFiniteLength T (L₃ ⊗[T] N) :=
  hfin.of_surjective (LinearMap.rTensor_surjective N hg)

end SerreTorSESAdditivity
end

section
open CategoryTheory Module TensorProduct Function SerreTorSESAdditivity

namespace SerreRegularCut

variable {R : Type} [CommRing R]
variable (M : Type) [AddCommGroup M] [Module R M]

def independent (N : Type) [AddCommGroup N] [Module R N] : Prop :=
  ∀ n : ℕ, Subsingleton (torMod R M N (n+1))


theorem multiplicity_eq_length {N : Type} [AddCommGroup N] [Module R N]
    (h : independent (R:=R) M N) :
    Module.intersectionMultiplicity R M N = (Module.length R (M ⊗[R] N)).toNat := by
  unfold Module.intersectionMultiplicity
  rw [finsum_eq_single _ 0]
  · simpa only [pow_zero, one_mul] using
      congrArg (fun l : ℕ∞ => (l.toNat : ℤ)) (torZeroEquiv R M N).length_eq
  · intro j hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    letI : Subsingleton (torMod R M N (n+1)) := h n
    simp


end SerreRegularCut
end

section
/-! A finite-kernel endomorphism of a Noetherian module has kernel length
at most cokernel length. Work on its stabilized generalized kernel. -/
namespace SerreEndomorphism
open Function LinearMap Filter
variable {R : Type*} [CommRing R] {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private lemma length_decompose (g : M →ₗ[R] N) :
    Module.length R M = Module.length R g.ker + Module.length R g.range := by
  have E := Module.length_eq_add_of_exact g.ker.subtype g.rangeRestrict
    g.ker.subtype_injective g.surjective_rangeRestrict
    (LinearMap.exact_iff.mpr (by simp))
  exact E

lemma ker_pow_finite (f : Module.End R M) (H : IsFiniteLength R f.ker) :
    ∀ n : ℕ, IsFiniteLength R (f^n).ker := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero]
    change IsFiniteLength R (LinearMap.id (R:=R) (M:=M)).ker
    rw [LinearMap.ker_id]
    exact .of_subsingleton
  | succ n ih =>
    let K := (f^(n+1)).ker
    let L := (f^n).ker
    let g : K →ₗ[R] L := (f.comp K.subtype).codRestrict L (by
      intro x
      change (f^n) (f x.val) = 0
      simpa only [pow_succ, Module.End.mul_apply] using (show (f^(n+1)) x.val = 0 from x.property))
    let j : g.ker →ₗ[R] f.ker := (K.subtype.comp g.ker.subtype).codRestrict f.ker (by
      intro y
      exact congrArg Subtype.val y.property)
    have hj : Injective j := by intro x y he; exact Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => (z : M)) he))
    have hjf := H.of_injective (f:=j) hj
    have hrf := ih.of_injective (f:=g.range.subtype) g.range.subtype_injective
    apply Module.length_ne_top_iff.mp
    change Module.length R K ≠ ⊤
    rw [length_decompose g]
    exact WithTop.add_ne_top.mpr ⟨Module.length_ne_top_iff.mpr hjf, Module.length_ne_top_iff.mpr hrf⟩

private lemma finite_index_zero (f : Module.End R M) (h : IsFiniteLength R M) :
    Module.length R f.ker = Module.length R (M ⧸ f.range) := by
  have hd := length_decompose f
  have he := Module.length_eq_add_of_exact f.range.subtype f.range.mkQ
    f.range.subtype_injective f.range.mkQ_surjective (by rw [LinearMap.exact_iff]; simp)
  have hr : Module.length R f.range ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (h.of_injective f.range.subtype_injective)
  have hk : Module.length R f.ker ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (h.of_injective f.ker.subtype_injective)
  have hc : Module.length R (M ⧸ f.range) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (h.of_surjective f.range.mkQ_surjective)
  have hh := congrArg ENat.toNat (hd.symm.trans he)
  rw [ENat.toNat_add hk hr, ENat.toNat_add hr hc] at hh
  have eq : (Module.length R f.ker).toNat = (Module.length R (M ⧸ f.range)).toNat := by omega
  simpa only [ENat.natCast_toNat hk, ENat.natCast_toNat hc] using congrArg (fun n : ℕ => (n : ℕ∞)) eq

theorem kernel_length_le_cokernel [IsNoetherian R M]
    (f : Module.End R M) (hf : IsFiniteLength R f.ker) :
    Module.length R f.ker ≤ Module.length R (M ⧸ f.range) := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 f.eventually_iSup_ker_pow_eq
  let K := (f^(n+1)).ker
  have stab : (f^(n+2)).ker = K := (hn (n+2) (by omega)).symm.trans (hn (n+1) (by omega))
  have pre (y : M) (hy : f y ∈ K) : y ∈ K := by
    rw [← stab]
    change (f^(n+2)) y = 0
    simpa only [pow_succ f (n+1), Module.End.mul_apply] using (show (f^(n+1)) (f y) = 0 from hy)
  let g : Module.End R K := (f.comp K.subtype).codRestrict K (by
    intro x
    change (f^(n+1)) (f x.val) = 0
    calc (f^(n+1)) (f x.val) = f ((f^(n+1)) x.val) := by
            change (f^(n+1) * f) x.val = (f * f^(n+1)) x.val
            rw [← pow_succ, ← pow_succ']
         _ = 0 := by rw [show (f^(n+1)) x.val = 0 from x.property, map_zero])
  have leK : f.ker ≤ K := by
    intro x hx
    change (f^(n+1)) x = 0
    rw [pow_succ, Module.End.mul_apply, show f x = 0 from hx, map_zero]
  let j : f.ker →ₗ[R] g.ker :=
    (Submodule.inclusion leK).codRestrict g.ker (by intro x; exact Subtype.ext x.property)
  have hj : Injective j := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : g.ker => (z.val : M)) he)
  let a := f.range.mkQ.comp K.subtype
  have fact : g.range ≤ a.ker := by
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x.val,rfl⟩
  let q := g.range.liftQ a fact
  have hq : Injective q := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x,rfl⟩ := g.range.mkQ_surjective z
    have hx : (x : M) ∈ f.range := (Submodule.Quotient.mk_eq_zero _).mp hz
    obtain ⟨y,hy⟩ := hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨⟨y,pre y (hy ▸ x.property)⟩,Subtype.ext hy⟩
  calc Module.length R f.ker ≤ Module.length R g.ker := Module.length_le_of_injective j hj
    _ = Module.length R (K ⧸ g.range) := finite_index_zero g (ker_pow_finite f hf (n+1))
    _ ≤ Module.length R (M ⧸ f.range) := Module.length_le_of_injective q hq

private lemma cokernel_pow_finite (f : Module.End R M)
    (h : IsFiniteLength R (M ⧸ f.range)) : ∀ n : ℕ, IsFiniteLength R (M ⧸ (f^n).range) := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero]
    change IsFiniteLength R (M ⧸ (LinearMap.id (R:=R) (M:=M)).range)
    rw [LinearMap.range_id]
    exact .of_subsingleton
  | succ n ih =>
    let U := (f^(n+1)).range
    let V := (f^n).range
    have leUV : U ≤ V := by
      rintro x ⟨y,rfl⟩
      exact ⟨f y,by rw [pow_succ, Module.End.mul_apply]⟩
    let p : (M ⧸ U) →ₗ[R] (M ⧸ V) := U.liftQ V.mkQ (by simpa using leUV)
    let g : (M ⧸ f.range) →ₗ[R] (M ⧸ U) := f.range.liftQ (U.mkQ.comp (f^n)) (by
      rintro _ ⟨y,rfl⟩
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨y,by rw [pow_succ,Module.End.mul_apply]⟩)
    have eq : g.range = p.ker := by
      ext z
      obtain ⟨x,rfl⟩ := U.mkQ_surjective z
      constructor
      · rintro ⟨w, hw⟩
        obtain ⟨y,rfl⟩ := f.range.mkQ_surjective w
        have h1 := congrArg p hw
        change V.mkQ ((f^n) y) = p (U.mkQ x) at h1
        exact h1.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩)
      · intro hx
        have hv : x ∈ V := (Submodule.Quotient.mk_eq_zero _).mp hx
        obtain ⟨y, rfl⟩ := hv
        exact ⟨f.range.mkQ y,rfl⟩
    have hker : IsFiniteLength R p.ker :=
      (LinearEquiv.ofEq _ _ eq).isFiniteLength (h.of_surjective g.surjective_rangeRestrict)
    have hran : IsFiniteLength R p.range := ih.of_injective p.range.subtype_injective
    apply Module.length_ne_top_iff.mp
    change Module.length R (M ⧸ U) ≠ ⊤
    rw [length_decompose p]
    exact WithTop.add_ne_top.mpr ⟨Module.length_ne_top_iff.mpr hker,Module.length_ne_top_iff.mpr hran⟩

theorem kernel_length_le_cokernel_unconditional [IsNoetherian R M] (f : Module.End R M) :
    Module.length R f.ker ≤ Module.length R (M ⧸ f.range) := by
  by_cases h : Module.length R (M ⧸ f.range) = ⊤
  · rw [h]; exact le_top
  obtain ⟨N,hN⟩ := eventually_atTop.1 f.eventually_disjoint_ker_pow_range_pow
  let U := (f^(N+1)).range
  let j := U.mkQ.comp f.ker.subtype
  have inj : Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hr : x.val ∈ U := (Submodule.Quotient.mk_eq_zero _).mp hx
    have hk : x.val ∈ (f^(N+1)).ker := by
      change (f^(N+1)) x.val = 0
      rw [pow_succ, Module.End.mul_apply, show f x.val = 0 from x.property, map_zero]
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp (hN (N+1) (by omega))) x.val hk hr
  apply kernel_length_le_cokernel f
  exact (cokernel_pow_finite f (Module.length_ne_top_iff.mp h) (N+1)).of_injective (f:=j) inj


end SerreEndomorphism
end

section
/-! The Euler characteristic of an injective endomorphism's cokernel when
positive Tor before the cut has finite length and vanishes in large degrees. -/
namespace SerreFiniteTor
open CategoryTheory Module TensorProduct Function LinearMap SerreTorSESAdditivity
variable {R : Type} [CommRing R] {M N : Type}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private lemma length_decompose (g : M →ₗ[R] N) :
    Module.length R M = Module.length R g.ker + Module.length R g.range := by
  have E := Module.length_eq_add_of_exact g.ker.subtype g.rangeRestrict
    g.ker.subtype_injective g.surjective_rangeRestrict
    (LinearMap.exact_iff.mpr (by simp))
  exact E

private lemma finite_index_zero (f : Module.End R M) (h : IsFiniteLength R M) :
    Module.length R f.ker = Module.length R (M ⧸ f.range) := by
  have hd := length_decompose f
  have he := Module.length_eq_add_of_exact f.range.subtype f.range.mkQ
    f.range.subtype_injective f.range.mkQ_surjective (by rw [LinearMap.exact_iff]; simp)
  have hr : Module.length R f.range ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (h.of_injective f.range.subtype_injective)
  have hk : Module.length R f.ker ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (h.of_injective f.ker.subtype_injective)
  have hc : Module.length R (M ⧸ f.range) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (h.of_surjective f.range.mkQ_surjective)
  have hh := congrArg ENat.toNat (hd.symm.trans he)
  rw [ENat.toNat_add hk hr, ENat.toNat_add hr hc] at hh
  have eq : (Module.length R f.ker).toNat = (Module.length R (M ⧸ f.range)).toNat := by omega
  simpa only [ENat.natCast_toNat hk, ENat.natCast_toNat hc] using congrArg (fun n : ℕ => (n : ℕ∞)) eq


private lemma telescope (a k : ℕ → ℤ) (hstep : ∀ j, a (j+1) = k (j+1) + k j)
    (d : ℕ) (tail : ∀ j ≥ d, k j = 0) :
    (∑ᶠ j : ℕ, (-1 : ℤ)^j * a j) = a 0 - k 0 := by
  classical
  have partialSum (n : ℕ) : (∑ j ∈ Finset.range (n+1), (-1 : ℤ)^j * a j) =
      a 0 - k 0 + (-1 : ℤ)^n * k n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hstep n, pow_succ]
      ring
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (d+1))]
  · rw [partialSum,tail d le_rfl,mul_zero,add_zero]
  · intro j hj
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hj ⊢
    by_contra h
    obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
    exact hj (by rw [hstep,tail (i+1) (by omega),tail i (by omega)]; simp)

variable (M N) {C : Type} [AddCommGroup C] [Module R C]

theorem finite_tor_index [IsNoetherian R (M ⊗[R] N)]
    (i : Module.End R N) (p : N →ₗ[R] C) (hi : Injective i) (hp : Surjective p)
    (he : i.range = p.ker)
    (hfin : ∀ j : ℕ, IsFiniteLength R (torMod R M N (j+1)))
    (htail : ∃ d : ℕ, ∀ j ≥ d, Subsingleton (torMod R M N j))
    (hC : IsFiniteLength R (M ⊗[R] C)) :
    Module.intersectionMultiplicity R M C =
      ((Module.length R (M ⊗[R] C)).toNat : ℤ) -
      (Module.length R (i.lTensor M).ker).toNat ∧
    0 ≤ Module.intersectionMultiplicity R M C := by
  classical
  let T (j : ℕ) := torMod R M N j
  let V (j : ℕ) := torMod R M C j
  let f (j : ℕ) := torMap M i j
  let g (j : ℕ) := torMap M p j
  obtain ⟨δ, left, mid, right⟩ := horseshoe_tor_les M i p hi hp he
  let e := torZeroEquiv R M N
  let eC := torZeroEquiv R M C
  have hg : Surjective (g 0) := by
    intro x
    obtain ⟨y,hy⟩ := LinearMap.lTensor_surjective M hp (eC x)
    refine ⟨e.symm y,eC.injective ?_⟩
    change torZeroEquiv R M C (torMap M p 0 (e.symm y)) = eC x
    rw [torZeroEquiv_naturality, show torZeroEquiv R M N (e.symm y) = y from e.apply_symm_apply y, hy]
  let e0 : ((T 0) ⧸ (f 0).range) ≃ₗ[R] V 0 :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp (mid 0)).symm).trans
      ((g 0).quotKerEquivOfSurjective hg)
  let ek : (f 0).ker ≃ₗ[R] (i.lTensor M).ker := e.submoduleMap _ ≪≫ₗ
    LinearEquiv.ofEq _ _ (by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        change i.lTensor M (torZeroEquiv R M N y) = 0
        rw [← torZeroEquiv_naturality, show torMap M i 0 y = 0 from hy, map_zero]
      · intro hx
        refine ⟨e.symm x,?_,e.apply_symm_apply x⟩
        apply e.injective
        change torZeroEquiv R M N (torMap M i 0 (e.symm x)) = e 0
        rw [torZeroEquiv_naturality,show torZeroEquiv R M N (e.symm x) = x from e.apply_symm_apply x,map_zero]
        exact hx)
  letI : IsNoetherian R (T 0) := isNoetherian_of_injective e.toLinearMap e.injective
  have hcz : IsFiniteLength R (T 0 ⧸ (f 0).range) := (e0.trans eC).symm.isFiniteLength hC
  have hcz' := Module.length_ne_top_iff.mpr hcz
  have hk0 := SerreEndomorphism.kernel_length_le_cokernel_unconditional (f 0)
  have hkfin (n : ℕ) : Module.length R (f n).ker ≠ ⊤ := by
    cases n with
    | zero => exact ne_top_of_le_ne_top hcz' hk0
    | succ k => exact Module.length_ne_top_iff.mpr ((hfin k).of_injective (f (k+1)).ker.subtype_injective)
  let a (n : ℕ) : ℤ := (Module.length R (V n)).toNat
  let k (n : ℕ) : ℤ := (Module.length R (f n).ker).toNat
  have hstep (n : ℕ) : a (n+1) = k (n+1) + k n := by
    let j := n+1
    have kerLen : Module.length R (δ n).ker = Module.length R (f j).ker := calc
      _ = Module.length R (g j).range := (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp (right n))).length_eq
      _ = Module.length R (T j ⧸ (f j).range) :=
        (((g j).quotKerEquivRange.symm).trans
          (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp (mid j)))).length_eq
      _ = _ := (finite_index_zero (f j) (hfin n)).symm
    have ranLen : Module.length R (δ n).range = Module.length R (f n).ker :=
      (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp (left n)).symm).length_eq
    have hh := length_decompose (δ n)
    rw [kerLen,ranLen] at hh
    have hnat := congrArg ENat.toNat hh
    rw [ENat.toNat_add (hkfin j) (hkfin n)] at hnat
    dsimp only [a,k,V]
    exact_mod_cast hnat
  obtain ⟨d,hd⟩ := htail
  have tz (j : ℕ) (hj : d ≤ j) : k j = 0 := by
    letI : Subsingleton (T j) := hd j hj
    change ((Module.length R (f j).ker).toNat : ℤ) = 0
    simp
  have idx : Module.intersectionMultiplicity R M C = a 0 - k 0 := telescope a k hstep d tz
  have eL := eC.length_eq
  have kL := ek.length_eq
  have bound : k 0 ≤ a 0 := by
    have cn : Module.length R (T 0 ⧸ (f 0).range) = Module.length R (V 0) := e0.length_eq
    have H := hk0
    rw [← ENat.natCast_toNat (hkfin 0), ← ENat.natCast_toNat hcz'] at H
    rw [cn] at H
    dsimp only [a,k]
    exact_mod_cast H
  constructor
  · rw [idx]
    dsimp only [a,k,V]
    rw [eL,kL]
  · rw [idx]; omega

end SerreFiniteTor
end

section
/-! Finite sets of primes controlling the kernel of an element on a finite
module whose quotient by an ideal has finite length. -/
namespace SerreFilterParameter
open Function Filter IsLocalRing
open scoped Pointwise TensorProduct
variable {R : Type} [CommRing R]

abbrev mult (T : Type) [AddCommGroup T] [Module R T] (x : R) := DistribSMul.toLinearMap R T x

private lemma finite_middle {A B D : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup D] [Module R D] (i : A →ₗ[R] B) (p : B →ₗ[R] D)
    (hi : Injective i) (h : Exact i p) (hA : IsFiniteLength R A) (hD : IsFiniteLength R D) :
    IsFiniteLength R B := by
  have eq := Module.length_eq_add_of_exact i p.rangeRestrict hi p.surjective_rangeRestrict
    (LinearMap.exact_iff.mpr (by rw [LinearMap.ker_rangeRestrict]; exact LinearMap.exact_iff.mp h))
  have hr := hD.of_injective p.range.subtype_injective
  apply Module.length_ne_top_iff.mp
  rw [eq]
  exact WithTop.add_ne_top.mpr ⟨Module.length_ne_top_iff.mpr hA,Module.length_ne_top_iff.mpr hr⟩

private lemma finite_kernel_extension {A B D : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup D] [Module R D] (i : A →ₗ[R] B) (p : B →ₗ[R] D)
    (hi : Injective i) (h : Exact i p) (r : R) (hA : IsFiniteLength R (mult A r).ker)
    (hD : IsFiniteLength R (mult D r).ker) : IsFiniteLength R (mult B r).ker := by
  let kmap {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y) :
      (mult X r).ker →ₗ[R] (mult Y r).ker :=
    (f.comp (mult X r).ker.subtype).codRestrict _ (by
      intro x; change r • f x.val = 0
      rw [← f.map_smul,show r • x.val = 0 from x.property,map_zero])
  apply finite_middle (kmap i) (kmap p) (fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))) _ hA hD
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (h x.val).mp (congrArg Subtype.val hx)
    have ky : r • y = 0 := hi (by rw [i.map_smul,hy,i.map_zero]; exact x.property)
    exact ⟨⟨y,ky⟩,Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact Subtype.ext ((h (i y.val)).mpr ⟨y.val,rfl⟩)

theorem finite_primes_for_kernel [IsNoetherianRing R] (T : Type) [AddCommGroup T] [Module R T]
    [Module.Finite R T] (J : Ideal R) (hl : IsFiniteLength R (T ⊗[R] (R ⧸ J))) :
    ∃ B : Finset (PrimeSpectrum R), (∀ p ∈ B, ¬ J ≤ p.asIdeal) ∧
      ∀ x : R, (∀ p ∈ B, x ∉ p.asIdeal) → IsFiniteLength R (mult T x).ker := by
  classical
  revert hl
  apply IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R (inferInstance : Module.Finite R T)
    (motive := fun A _ _ _ => IsFiniteLength R (A ⊗[R] (R ⧸ J)) →
      ∃ B : Finset (PrimeSpectrum R), (∀ p ∈ B, ¬ J ≤ p.asIdeal) ∧
        ∀ x : R, (∀ p ∈ B, x ∉ p.asIdeal) → IsFiniteLength R (mult A x).ker)
  · intro A _ _ _ _ _
    exact ⟨∅,by simp,fun _ _ => .of_subsingleton⟩
  · intro A _ _ _ P e h
    by_cases leP : J ≤ P.asIdeal
    · have hzero : (J • ⊤ : Submodule R (R ⧸ P.asIdeal)) = ⊥ := by
        apply Submodule.le_annihilator_iff.mp
        rw [Submodule.annihilator_top,Ideal.annihilator_quotient]
        exact leP
      have hA := (((e.rTensor (R ⧸ J)).trans (TensorProduct.tensorQuotEquivQuotSMul _ J)).trans
        ((Submodule.quotEquivOfEqBot _ hzero).trans e.symm)).isFiniteLength h
      exact ⟨∅,by simp,fun x _ => hA.of_injective (mult A x).ker.subtype_injective⟩
    · refine ⟨{P},by simpa using leP,?_⟩
      intro x avoid
      have nonzero : Ideal.Quotient.mk P.asIdeal x ≠ 0 :=
        fun hx => avoid P (by simp) (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      have inj : Injective (mult A x) := by
        intro a b hab
        apply e.injective
        apply mul_left_cancel₀ nonzero
        change x • e a = x • e b
        change x • a = x • b at hab
        rw [← e.map_smul, ← e.map_smul, hab]
      rw [LinearMap.ker_eq_bot.mpr inj]
      exact .of_subsingleton
  · intro A _ _ _ B _ _ _ D _ _ _ i p hi hp hex hA hD hl
    obtain ⟨Fa,ha,ka⟩ := hA (SerreTorSESAdditivity.isFiniteLength_tensor_of_injective i hi hl)
    obtain ⟨Fd,hd,kd⟩ := hD (SerreTorSESAdditivity.isFiniteLength_tensor_of_surjective p hp hl)
    refine ⟨Fa ∪ Fd, ?_, ?_⟩
    · intro P hP
      exact (Finset.mem_union.mp hP).elim (ha P) (hd P)
    · intro x avoid
      exact finite_kernel_extension i p hi hex x
        (ka x fun P hP => avoid P (Finset.mem_union_left _ hP))
        (kd x fun P hP => avoid P (Finset.mem_union_right _ hP))

private lemma eventually_avoids [IsLocalRing R] (P : PrimeSpectrum R) (r v : R)
    (vm : v ∈ maximalIdeal R) (hv : v ∉ P.asIdeal) :
    ∀ᶠ n : ℕ in atTop, r + v^n ∉ P.asIdeal := by
  by_cases some : ∃ n : ℕ, r + v^n ∈ P.asIdeal
  · obtain ⟨n,hn⟩ := some
    refine eventually_atTop.2 ⟨n+1, ?_⟩
    intro k hk hkP
    have d : 0 < k-n := by omega
    have vm' := (maximalIdeal R).pow_mem_of_mem vm (k-n) d
    have unit := isUnit_one_sub_self_of_mem_nonunits _ ((mem_maximalIdeal _).mp vm')
    have prod : v^n * (1 - v^(k-n)) ∈ P.asIdeal := by
      have hh := P.asIdeal.sub_mem hn hkP
      have eq : n+(k-n)=k := by omega
      convert hh using 1
      rw [mul_sub,mul_one,← pow_add,eq]; ring
    rcases P.isPrime.mem_or_mem prod with hp | hp
    · exact hv (P.isPrime.mem_of_pow_mem n hp)
    · exact P.isPrime.ne_top (P.asIdeal.eq_top_of_isUnit_mem hp unit)
  · exact Eventually.of_forall fun n hn => some ⟨n,hn⟩

theorem choose_offset [IsLocalRing R] (r : R) (I : Ideal R) (hm : I ≤ maximalIdeal R)
    (F : Finset (PrimeSpectrum R)) (h : ∀ P ∈ F, ¬ (Ideal.span {r} ⊔ I) ≤ P.asIdeal) :
    ∃ a ∈ I, ∀ P ∈ F, r+a ∉ P.asIdeal := by
  classical
  let S := F.filter fun P => ¬ I ≤ P.asIdeal
  have chooseV : ∃ v ∈ I, ∀ P ∈ S, v ∉ P.asIdeal := by
    by_contra! hbad
    have sub : (I : Set R) ⊆ ⋃ P ∈ (S : Set (PrimeSpectrum R)), (P.asIdeal : Set R) := by
      intro x hx
      obtain ⟨P,hP,hxP⟩ := hbad x hx
      exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨hP,hxP⟩⟩
    by_cases hS : S.Nonempty
    · obtain ⟨P₀,h₀⟩ := hS
      obtain ⟨P,hP,hI⟩ := (Ideal.subset_union_prime_finite (f:=PrimeSpectrum.asIdeal)
        S.finite_toSet P₀ P₀ (fun p _ _ _ => p.isPrime)).mp sub
      exact (Finset.mem_filter.mp hP).2 hI
    · exact (hbad 0 I.zero_mem).elim fun _ hx => hS ⟨_,hx.1⟩
  obtain ⟨v,hv,avoid⟩ := chooseV
  have allP : ∀ᶠ n : ℕ in atTop, ∀ P ∈ S, r+v^n ∉ P.asIdeal :=
    (eventually_all_finset S).mpr fun P hP => eventually_avoids P r v (hm hv) (avoid P hP)
  obtain ⟨n,hn,hn'⟩ := (allP.and (eventually_gt_atTop 0)).exists
  refine ⟨v^n,I.pow_mem_of_mem hv n hn',?_⟩
  intro P hP
  by_cases hI : I ≤ P.asIdeal
  · intro mem
    have ha := hI (I.pow_mem_of_mem hv n hn')
    have hr : r ∈ P.asIdeal := by simpa using P.asIdeal.sub_mem mem ha
    exact h P hP (sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr)) hI)
  · exact hn P (Finset.mem_filter.mpr ⟨hP,hI⟩)

end SerreFilterParameter
end

section
namespace SerreCICuts
open CategoryTheory Module TensorProduct Function LinearMap SerreTorSESAdditivity RingTheory.Sequence IsLocalRing
open scoped Pointwise
variable {R : Type} [CommRing R] (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem cut_preserves_finiteness {C : Type} [AddCommGroup C] [Module R C]
    (i : Module.End R N) (p : N →ₗ[R] C) (hi : Injective i) (hp : Surjective p)
    (he : i.range = p.ker)
    (hfin : ∀ j : ℕ, IsFiniteLength R (torMod R M N (j+1)))
    (htail : ∃ d : ℕ, ∀ j ≥ d, Subsingleton (torMod R M N j))
    (hk : IsFiniteLength R (i.lTensor M).ker) :
    (∀ j : ℕ, IsFiniteLength R (torMod R M C (j+1))) ∧
    (∃ d : ℕ, ∀ j ≥ d, Subsingleton (torMod R M C j)) := by
  let f (j : ℕ) := torMap M i j
  let g (j : ℕ) := torMap M p j
  obtain ⟨δ, left, _, right⟩ := horseshoe_tor_les M i p hi hp he
  let e := torZeroEquiv R M N
  have kfin (n : ℕ) : IsFiniteLength R (f n).ker := by
    cases n with
    | zero =>
      let kmap : (f 0).ker →ₗ[R] (i.lTensor M).ker :=
        (e.toLinearMap.comp (f 0).ker.subtype).codRestrict _ (by
          intro x
          change i.lTensor M (torZeroEquiv R M N x.val) = 0
          rw [← torZeroEquiv_naturality, show torMap M i 0 x.val = 0 from x.property,map_zero])
      exact hk.of_injective (f:=kmap) fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h))
    | succ k => exact (hfin k).of_injective (f (k+1)).ker.subtype_injective
  constructor
  · intro j
    have ran : IsFiniteLength R (δ j).range :=
      (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp (left j))).isFiniteLength (kfin j)
    have ker : IsFiniteLength R (δ j).ker :=
      (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp (right j)).symm).isFiniteLength
        ((hfin j).of_surjective (g (j+1)).surjective_rangeRestrict)
    have eqL := Module.length_eq_add_of_exact (δ j).ker.subtype (δ j).rangeRestrict
      (δ j).ker.subtype_injective (δ j).surjective_rangeRestrict
      (LinearMap.exact_iff.mpr (by simp))
    exact Module.length_ne_top_iff.mp (eqL ▸ WithTop.add_ne_top.mpr
      ⟨Module.length_ne_top_iff.mpr ker,Module.length_ne_top_iff.mpr ran⟩)
  · obtain ⟨d,hd⟩ := htail
    refine ⟨d+1, ?_⟩
    rintro (_|j) hj
    · omega
    · let := hd j (by omega)
      let := hd (j+1) (by omega)
      have inj : Injective (δ j) := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨y,rfl⟩ := (right j x).mp hx
        rw [Subsingleton.elim y 0,map_zero]
      exact inj.subsingleton

theorem eq_ideal_shear (r a : R) (rs : List R) (ha : a ∈ Ideal.ofList rs) :
    Ideal.ofList ((r+a) :: rs) = Ideal.ofList (r :: rs) := by
  rw [Ideal.ofList_cons,Ideal.ofList_cons]
  refine le_antisymm (sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) le_sup_right)
    (sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) le_sup_right)
  · exact (Ideal.span {r} ⊔ Ideal.ofList rs).add_mem
      (le_sup_left (b:=Ideal.ofList rs) (Ideal.subset_span (Set.mem_singleton r)))
      (le_sup_right (a:=Ideal.span {r}) ha)
  · have h := sub_mem (le_sup_left (b:=Ideal.ofList rs) (Ideal.subset_span (Set.mem_singleton (r+a))))
        (le_sup_right (a:=Ideal.span {r+a}) ha)
    simpa using h

theorem regular_shear [IsLocalRing R] [IsNoetherian R N] (r a : R) (rs : List R)
    (hw : IsWeaklyRegular N (r :: rs)) (hm : ∀ x ∈ r :: rs, x ∈ maximalIdeal R)
    (ha : a ∈ Ideal.ofList rs) : IsWeaklyRegular N ((r+a) :: rs) := by
  have rot (x : R) : (x :: rs).Perm (rs ++ [x]) := List.perm_append_comm (l₁:=[x]) (l₂:=rs)
  have tailM : Ideal.ofList rs ≤ maximalIdeal R := Ideal.span_le.mpr fun x hx => hm x (List.mem_cons_of_mem _ hx)
  obtain ⟨ht,hl⟩ := (isWeaklyRegular_append_iff N rs [r]).mp
    (IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal hw (rot r) hm)
  let U := (Ideal.ofList rs • ⊤ : Submodule R N)
  have kill (z : N ⧸ U) : a • z = 0 := by
    obtain ⟨y,rfl⟩ := U.mkQ_surjective z
    rw [← U.mkQ.map_smul]
    exact (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.smul_mem_smul ha (Submodule.mem_top : y ∈ ⊤))
  have hs : IsSMulRegular (N ⧸ U) (r+a) := by
    intro x y he
    apply (isWeaklyRegular_singleton_iff _ r).mp hl
    change (r+a) • x = (r+a) • y at he
    simpa only [add_smul,kill,add_zero] using he
  have hnew := (isWeaklyRegular_append_iff N rs [r+a]).mpr ⟨ht,(isWeaklyRegular_singleton_iff _ _).mpr hs⟩
  apply IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal hnew (rot _).symm
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hm x (List.mem_cons_of_mem _ hx)
  · obtain rfl := List.mem_singleton.mp hx
    exact (maximalIdeal R).add_mem (hm r List.mem_cons_self) (tailM ha)

end SerreCICuts
end

section
/-! Nonnegative intersection multiplicity against a complete-intersection
quotient over a Noetherian local ring, with no regularity assumption on M. -/
namespace SerreCompleteIntersection
open CategoryTheory Module TensorProduct Function LinearMap SerreTorSESAdditivity RingTheory.Sequence IsLocalRing
open scoped Pointwise
variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]

omit [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M] in
private theorem congr_right {A B : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (e : A ≃ₗ[R] B) :
    Module.intersectionMultiplicity R M A = Module.intersectionMultiplicity R M B := by
  unfold Module.intersectionMultiplicity
  apply finsum_congr
  intro i
  have eq := (((Tor (ModuleCat.{0} R) i).obj (ModuleCat.of R M)).mapIso e.toModuleIso).toLinearEquiv.length_eq
  rw [eq]

theorem nonnegative_sequence (rs : List R) (hne : rs ≠ [])
    (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hw : IsWeaklyRegular N rs) (hm : ∀ x ∈ rs, x ∈ maximalIdeal R)
    (hfin : ∀ j : ℕ, IsFiniteLength R (torMod R M N (j+1)))
    (htail : ∃ d : ℕ, ∀ j ≥ d, Subsingleton (torMod R M N j))
    (hl : IsFiniteLength R (M ⊗[R] (N ⧸ (Ideal.ofList rs • ⊤ : Submodule R N)))) :
    0 ≤ Module.intersectionMultiplicity R M (N ⧸ (Ideal.ofList rs • ⊤ : Submodule R N)) := by
  classical
  induction rs generalizing N with
  | nil => exact False.elim (hne rfl)
  | cons r rs ih =>
    let T := M ⊗[R] N
    let J := Ideal.ofList (r :: rs)
    let e := (TensorProduct.assoc R M N (R ⧸ J)).trans
      ((TensorProduct.tensorQuotEquivQuotSMul N J).lTensor M)
    obtain ⟨F, hF, fker⟩ := SerreFilterParameter.finite_primes_for_kernel T J (e.symm.isFiniteLength hl)
    have hm' : ∀ x ∈ rs, x ∈ maximalIdeal R := fun x hx => hm x (List.mem_cons_of_mem _ hx)
    obtain ⟨a, ha, avoid⟩ := SerreFilterParameter.choose_offset r (Ideal.ofList rs) (Ideal.span_le.mpr hm') F
      (by simpa only [J,Ideal.ofList_cons] using hF)
    let u := r+a
    have hu := (isWeaklyRegular_cons_iff N u rs).mp (SerreCICuts.regular_shear N r a rs hw hm ha)
    let C := QuotSMulTop u N
    let U : Submodule R N := u • ⊤
    let i := DistribSMul.toLinearMap R N u
    have hEx : i.range = U.mkQ.ker := by rw [Submodule.ker_mkQ, LinearMap.range_eq_map]; rfl
    let eQ := (Submodule.quotEquivOfEq
      (Ideal.ofList (r :: rs) • ⊤ : Submodule R N) (Ideal.ofList (u :: rs) • ⊤)
      (by rw [SerreCICuts.eq_ideal_shear r a rs ha])).trans
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner N u rs)
    have hlen := (eQ.lTensor M).isFiniteLength hl
    rw [congr_right M eQ]
    by_cases empty : rs = []
    · subst rs
      let ez : (C ⧸ (Ideal.ofList ([] : List R) • ⊤ : Submodule R C)) ≃ₗ[R] C :=
        Submodule.quotEquivOfEqBot _ (by simp)
      rw [congr_right M ez]
      exact (SerreFiniteTor.finite_tor_index M N i U.mkQ hu.1 U.mkQ_surjective hEx
        hfin htail ((ez.lTensor M).isFiniteLength hlen)).2
    · have hkernel : IsFiniteLength R (i.lTensor M).ker := by
        dsimp only [i]
        rw [LinearMap.lTensor_smul_action]
        exact fker u avoid
      obtain ⟨hn,ht⟩ := SerreCICuts.cut_preserves_finiteness M N i U.mkQ hu.1 U.mkQ_surjective hEx hfin htail hkernel
      exact ih empty C hu.2 hm' hn ht hlen

theorem nonnegative_complete_intersection (rs : List R) (hr : RingTheory.Sequence.IsRegular R rs)
    (hl : IsFiniteLength R (M ⊗[R] (R ⧸ Ideal.ofList rs))) :
    0 ≤ Module.intersectionMultiplicity R M (R ⧸ Ideal.ofList rs) := by
  have hind := tor_succ_subsingleton_of_projective (R:=R) M R
  let e : (R ⧸ (Ideal.ofList rs • ⊤ : Submodule R R)) ≃ₗ[R] (R ⧸ Ideal.ofList rs) :=
    Submodule.quotEquivOfEq _ _ (by rw [Ideal.smul_eq_mul, Ideal.mul_top])
  by_cases hn : rs = []
  · subst rs
    rw [← congr_right M e]
    let ez : (R ⧸ (Ideal.ofList ([] : List R) • ⊤ : Submodule R R)) ≃ₗ[R] R :=
      Submodule.quotEquivOfEqBot _ (by simp)
    rw [congr_right M ez, SerreRegularCut.multiplicity_eq_length M hind]
    positivity
  · have hm (x : R) (hx : x ∈ rs) : x ∈ maximalIdeal R := by
      refine IsLocalRing.le_maximalIdeal ?_ (Ideal.subset_span (show x ∈ {r | r ∈ rs} from hx))
      intro eq
      exact hr.top_ne_smul (by rw [show Ideal.ofList rs = ⊤ from eq,Submodule.top_smul])
    rw [← congr_right M e]
    apply nonnegative_sequence M rs hn R hr.toIsWeaklyRegular hm _ _ ((e.lTensor M).symm.isFiniteLength hl)
    · intro j
      let := hind j
      exact .of_subsingleton
    · refine ⟨1, ?_⟩
      rintro (_|j) hj
      · omega
      · exact hind j

end SerreCompleteIntersection
end

open scoped TensorProduct
open IsLocalRing SerreTorSESAdditivity

theorem OMA.solution : OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1_H2_R1.H1 := by
  intro R _ _ _ P rs reg hrad
  let Q := Ideal.ofList rs
  have fin : IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)) := by
    apply Module.length_ne_top_iff.mp
    apply length_ne_top_of_annihilated_radical_eq_maximalIdeal hrad
    intro r hr z
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hr
    have annP : u ∈ Module.annihilator R (R ⧸ P) := by rwa [Ideal.annihilator_quotient]
    have annQ : v ∈ Module.annihilator R (R ⧸ Q) := by rwa [Ideal.annihilator_quotient]
    induction z using TensorProduct.induction_on with
    | zero => exact smul_zero _
    | add z₁ z₂ h₁ h₂ => rw [smul_add,h₁,h₂,add_zero]
    | tmul x y =>
        rw [add_smul,TensorProduct.smul_tmul',Module.mem_annihilator.mp annP x,TensorProduct.zero_tmul,
          TensorProduct.smul_tmul',TensorProduct.smul_tmul,Module.mem_annihilator.mp annQ y,TensorProduct.tmul_zero,add_zero]
  have nn := SerreCompleteIntersection.nonnegative_complete_intersection (R ⧸ P) rs reg fin
  refine ⟨nn, ?_⟩
  change 0 ≤ Module.intersectionMultiplicity R (R ⧸ Q) (R ⧸ P)
  rw [z72 (R ⧸ Q) (R ⧸ P)]
  exact nn

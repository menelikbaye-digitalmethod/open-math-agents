import OMAStatements.S_mo_491233

/-!
# Stably complex representations

Proof of `OMA.S_mo_491233.main`:
Suppose `Γ` is a finite group, `V` is a finite-dimensional real `Γ`-representation, and
`V ⊕ W ≅ U` as real `Γ`-representations for finite-dimensional complex `Γ`-representations `W, U`.
Working over the semisimple group algebra `A = ℝ[Γ]` (Maschke's theorem), we prove by strong
induction on `dim_ℝ V` that `V` admits an `A`-linear complex structure `J : V →ₗ[A] V` with
`J ∘ₗ J = -1`, which turns `V` into a finite-dimensional complex `Γ`-representation whose
realification is isomorphic to `V`.

At each inductive step on `0 < dim_ℝ V`, pick a minimal nonzero `A`-submodule `S ⊆ V` (hence simple)
and an `A`-complement `V'` (`V ≃ₗ[A] S × V'`).
- If `End_A(S)` is strictly larger than `ℝ · 1`, then `End_A(S)` is a finite-dimensional division
  `ℝ`-algebra, so some `T ∉ ℝ · 1` has quadratic minimal polynomial over `ℝ`, yielding `J_S² = -1`;
  we absorb `S` into `W` and recurse on `V'`.
- Otherwise `End_A(S) = ℝ · 1`, so `dim_ℝ Hom_A(S, S) = 1`. Any `A`-module with an `A`-linear complex
  structure makes `Hom_A(S, -)` a `ℂ`-vector space of even real dimension, so `dim_ℝ Hom_A(S, V')`
  is odd hence positive. By Schur's lemma, a nonzero map `S →ₗ[A] V'` embeds `S` into `V'`, giving
  a second copy `V ≃ₗ[A] (S × S) × V''`; we equip `S × S` with `(x, y) ↦ (-y, x)`, absorb `S × S`
  into `W`, and recurse on `V''`.
-/

namespace OMA.P_mo_491233

open MonoidAlgebra

private def HasComplexJ (A M : Type*) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  ∃ J : M →ₗ[A] M, J ∘ₗ J = -1

private lemma hasComplexJ_congr {A M N : Type*} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (h : HasComplexJ A N) :
    HasComplexJ A M := by
  rcases h with ⟨J, hJ⟩
  refine ⟨e.symm.toLinearMap ∘ₗ J ∘ₗ e.toLinearMap, ?_⟩
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have hx := congrArg (fun f : N →ₗ[A] N => e.symm (f (e x))) hJ
  simpa using hx

private lemma hasComplexJ_prod {A M N : Type*} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (hM : HasComplexJ A M) (hN : HasComplexJ A N) :
    HasComplexJ A (M × N) := by
  rcases hM with ⟨JM, hJM⟩
  rcases hN with ⟨JN, hJN⟩
  refine ⟨JM.prodMap JN, ?_⟩
  refine LinearMap.ext fun p => ?_
  cases p with
  | mk m n =>
    have hm := LinearMap.congr_fun hJM m
    have hn := LinearMap.congr_fun hJN n
    exact Prod.ext hm hn

private lemma hasComplexJ_double {A S : Type*} [Ring A] [AddCommGroup S] [Module A S] :
    HasComplexJ A (S × S) := by
  refine ⟨{
    toFun := fun p => (-p.2, p.1)
    map_add' := fun p q => by ext <;> simp [add_comm]
    map_smul' := fun a p => by ext <;> simp [smul_neg] }, ?_⟩
  ext p <;> simp

private structure RealifyMod {Γ W : Type} [Group Γ] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ Γ W) where
  val : W

section RealifyModInstances

variable {Γ W : Type} [Group Γ] [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ Γ W}

private instance : AddCommGroup (RealifyMod ρ) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := by
    change RealifyMod.mk ((x.val + y.val) + z.val) = RealifyMod.mk (x.val + (y.val + z.val))
    rw [add_assoc]
  zero := ⟨0⟩
  zero_add x := by change RealifyMod.mk (0 + x.val) = x; rw [zero_add]
  add_zero x := by change RealifyMod.mk (x.val + 0) = x; rw [add_zero]
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := by change RealifyMod.mk (0 • x.val) = RealifyMod.mk 0; rw [zero_smul]
  nsmul_succ n x := by
    change RealifyMod.mk ((n + 1) • x.val) = RealifyMod.mk (n • x.val + x.val)
    rw [add_smul, one_smul]
  neg x := ⟨-x.val⟩
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := by change RealifyMod.mk ((0 : ℤ) • x.val) = RealifyMod.mk 0; rw [zero_smul]
  zsmul_succ' n x := by
    change RealifyMod.mk (((n : ℤ) + 1) • x.val) = RealifyMod.mk ((n : ℤ) • x.val + x.val)
    rw [add_smul, one_smul]
  zsmul_neg' n x := by
    change RealifyMod.mk (Int.negSucc n • x.val) = RealifyMod.mk (-((n.succ : ℤ) • x.val))
    rw [negSucc_zsmul, natCast_zsmul, Nat.succ_eq_add_one]
  neg_add_cancel x := by
    change RealifyMod.mk (-x.val + x.val) = RealifyMod.mk 0
    rw [neg_add_cancel]
  add_comm x y := by
    change RealifyMod.mk (x.val + y.val) = RealifyMod.mk (y.val + x.val)
    rw [add_comm]

private instance : Module ℝ (RealifyMod ρ) where
  smul r x := ⟨(r : ℂ) • x.val⟩
  one_smul x := by change RealifyMod.mk ((1 : ℂ) • x.val) = x; rw [one_smul]
  mul_smul r s x := by
    change RealifyMod.mk (((r * s : ℝ) : ℂ) • x.val) =
      RealifyMod.mk ((r : ℂ) • ((s : ℂ) • x.val))
    rw [Complex.ofReal_mul, mul_smul]
  smul_zero r := by change RealifyMod.mk ((r : ℂ) • (0 : W)) = RealifyMod.mk 0; rw [smul_zero]
  smul_add r x y := by
    change RealifyMod.mk ((r : ℂ) • (x.val + y.val)) =
      RealifyMod.mk ((r : ℂ) • x.val + (r : ℂ) • y.val)
    rw [smul_add]
  add_smul r s x := by
    change RealifyMod.mk (((r + s : ℝ) : ℂ) • x.val) =
      RealifyMod.mk ((r : ℂ) • x.val + (s : ℂ) • x.val)
    rw [Complex.ofReal_add, add_smul]
  zero_smul x := by
    change RealifyMod.mk (((0 : ℝ) : ℂ) • x.val) = RealifyMod.mk 0
    rw [Complex.ofReal_zero, zero_smul]

private noncomputable def realifyAlgHom (ρ : Representation ℂ Γ W) :
    ℝ[Γ] →ₐ[ℝ] Module.End ℝ (RealifyMod ρ) :=
  MonoidAlgebra.lift ℝ (Module.End ℝ (RealifyMod ρ)) Γ
    { toFun := fun g => {
        toFun := fun x => ⟨ρ g x.val⟩
        map_add' := fun x y => congrArg RealifyMod.mk (map_add (ρ g) x.val y.val)
        map_smul' := fun r x => by
          change RealifyMod.mk (ρ g ((r : ℂ) • x.val)) =
            RealifyMod.mk ((r : ℂ) • ρ g x.val)
          rw [map_smul] }
      map_one' := by
        ext x; cases x
        apply congrArg RealifyMod.mk
        simp
      map_mul' := fun g h => by
        ext x; cases x
        apply congrArg RealifyMod.mk
        simp }

private noncomputable instance : Module ℝ[Γ] (RealifyMod ρ) :=
  Module.compHom (RealifyMod ρ) (realifyAlgHom ρ).toRingHom

private instance : IsScalarTower ℝ ℝ[Γ] (RealifyMod ρ) where
  smul_assoc r a x := by
    change (realifyAlgHom ρ (r • a)) x = r • (realifyAlgHom ρ a) x
    rw [map_smul]
    rfl

private instance : SMulCommClass ℝ ℝ[Γ] (RealifyMod ρ) where
  smul_comm r a x := (map_smul (realifyAlgHom ρ a) r x).symm

private lemma finiteDimensional_realifyMod [FiniteDimensional ℂ W] (ρ : Representation ℂ Γ W) :
    FiniteDimensional ℝ (RealifyMod ρ) := by
  let _ : Module ℝ W := Module.restrictScalars ℝ ℂ W
  have : IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W
  have : FiniteDimensional ℝ W := Module.Finite.trans ℂ W
  let e : W ≃ₗ[ℝ] RealifyMod ρ := {
    toFun := RealifyMod.mk
    invFun := RealifyMod.val
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e

private lemma hasComplexJ_realifyMod (ρ : Representation ℂ Γ W) :
    HasComplexJ ℝ[Γ] (RealifyMod ρ) := by
  let J : RealifyMod ρ →ₗ[ℝ] RealifyMod ρ := {
    toFun := fun x => ⟨Complex.I • x.val⟩
    map_add' := fun x y => congrArg RealifyMod.mk (smul_add Complex.I x.val y.val)
    map_smul' := fun r x => by
      change RealifyMod.mk (Complex.I • ((r : ℂ) • x.val)) =
        RealifyMod.mk ((r : ℂ) • (Complex.I • x.val))
      rw [smul_comm Complex.I (r : ℂ)] }
  refine ⟨{
    toFun := J
    map_add' := J.map_add
    map_smul' := fun a x => by
      induction a using MonoidAlgebra.induction_on with
      | of g =>
        dsimp only [RingHom.id_apply]
        change (RealifyMod.mk (Complex.I • (realifyAlgHom ρ (MonoidAlgebra.of ℝ Γ g) x).val) :
            RealifyMod ρ) =
          realifyAlgHom ρ (MonoidAlgebra.of ℝ Γ g) ⟨Complex.I • x.val⟩
        simp [realifyAlgHom]
      | add a b ha hb =>
        dsimp only [RingHom.id_apply] at ha hb ⊢
        rw [add_smul, J.map_add, ha, hb, ← add_smul]
      | smul r a ha =>
        dsimp only [RingHom.id_apply] at ha ⊢
        rw [smul_assoc, J.map_smul, ha, smul_assoc] }, ?_⟩
  ext x
  cases x with
  | mk w =>
    change (RealifyMod.mk (Complex.I • (Complex.I • w)) : RealifyMod ρ) =
      (RealifyMod.mk (-w) : RealifyMod ρ)
    apply congrArg RealifyMod.mk
    rw [← mul_smul, Complex.I_mul_I, neg_one_smul]

end RealifyModInstances

private structure ComplexWrap (V : Type) [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V)
    (_hJ : J ∘ₗ J = -1) where
  val : V

section WrapInstances

variable {V : Type} [AddCommGroup V] [Module ℝ V] {J : V →ₗ[ℝ] V} {hJ : J ∘ₗ J = -1}

private instance : AddCommGroup (ComplexWrap V J hJ) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := by
    change ComplexWrap.mk ((x.val + y.val) + z.val) = ComplexWrap.mk (x.val + (y.val + z.val))
    rw [add_assoc]
  zero := ⟨0⟩
  zero_add x := by change ComplexWrap.mk (0 + x.val) = x; rw [zero_add]
  add_zero x := by change ComplexWrap.mk (x.val + 0) = x; rw [add_zero]
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := by change ComplexWrap.mk (0 • x.val) = ComplexWrap.mk 0; rw [zero_smul]
  nsmul_succ n x := by
    change ComplexWrap.mk ((n + 1) • x.val) = ComplexWrap.mk (n • x.val + x.val)
    rw [add_smul, one_smul]
  neg x := ⟨-x.val⟩
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := by change ComplexWrap.mk ((0 : ℤ) • x.val) = ComplexWrap.mk 0; rw [zero_smul]
  zsmul_succ' n x := by
    change ComplexWrap.mk (((n : ℤ) + 1) • x.val) = ComplexWrap.mk ((n : ℤ) • x.val + x.val)
    rw [add_smul, one_smul]
  zsmul_neg' n x := by
    change ComplexWrap.mk (Int.negSucc n • x.val) = ComplexWrap.mk (-((n.succ : ℤ) • x.val))
    rw [negSucc_zsmul, natCast_zsmul, Nat.succ_eq_add_one]
  neg_add_cancel x := by
    change ComplexWrap.mk (-x.val + x.val) = ComplexWrap.mk 0
    rw [neg_add_cancel]
  add_comm x y := by
    change ComplexWrap.mk (x.val + y.val) = ComplexWrap.mk (y.val + x.val)
    rw [add_comm]

private instance : Module ℂ (ComplexWrap V J hJ) where
  smul z x := ⟨z.re • x.val + z.im • J x.val⟩
  one_smul x := by
    change ComplexWrap.mk ((1 : ℂ).re • x.val + (1 : ℂ).im • J x.val) = x
    simp
  mul_smul z w x := by
    cases x
    have hJJ : ∀ v : V, J (J v) = -v := fun v => by
      have h := LinearMap.congr_fun hJ v
      simpa using h
    change ComplexWrap.mk ((z * w).re • _ + (z * w).im • J _) =
      ComplexWrap.mk (z.re • (w.re • _ + w.im • J _) + z.im • J (w.re • _ + w.im • J _))
    simp only [Complex.mul_re, Complex.mul_im, map_add, map_smul, hJJ]
    congr 1
    module
  smul_zero z := by
    change ComplexWrap.mk (z.re • (0 : V) + z.im • J 0) = ComplexWrap.mk 0
    simp
  smul_add z x y := by
    cases x; cases y
    change ComplexWrap.mk (z.re • (_ + _) + z.im • J (_ + _)) =
      ComplexWrap.mk ((z.re • _ + z.im • J _) + (z.re • _ + z.im • J _))
    simp only [map_add, smul_add]
    congr 1
    module
  add_smul z w x := by
    cases x
    change ComplexWrap.mk ((z + w).re • _ + (z + w).im • J _) =
      ComplexWrap.mk ((z.re • _ + z.im • J _) + (w.re • _ + w.im • J _))
    simp only [Complex.add_re, Complex.add_im, add_smul]
    congr 1
    module
  zero_smul x := by
    change ComplexWrap.mk ((0 : ℂ).re • x.val + (0 : ℂ).im • J x.val) = ComplexWrap.mk 0
    simp

end WrapInstances

private lemma exists_complex_rep_of_hasComplexJ {Γ V : Type} [Group Γ] [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (ρV : Representation ℝ Γ V)
    (hJ : HasComplexJ ℝ[Γ] ρV.asModule) :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X) (_ : FiniteDimensional ℂ X)
      (ρX : Representation ℂ Γ X),
      Nonempty (ρV.Equiv (OMA.S_mo_491233.realify ρX)) := by
  classical
  rcases hJ with ⟨JA, hJA⟩
  let J : V →ₗ[ℝ] V := {
    toFun := fun v => ρV.asModuleEquiv (JA (ρV.asModuleEquiv.symm v))
    map_add' := fun x y => by simp
    map_smul' := fun r x => by
      simp only [RingHom.id_apply, Representation.asModuleEquiv_symm_map_smul]
      have hcomm : JA (algebraMap ℝ ℝ[Γ] r • ρV.asModuleEquiv.symm x) =
          algebraMap ℝ ℝ[Γ] r • JA (ρV.asModuleEquiv.symm x) := JA.map_smul _ _
      rw [hcomm, algebraMap_smul, map_smul] }
  have hJJ : J ∘ₗ J = -1 := by
    ext v
    have h := LinearMap.congr_fun hJA (ρV.asModuleEquiv.symm v)
    simpa [J] using congrArg ρV.asModuleEquiv h
  have hJ_equiv : ∀ g : Γ, ∀ v : V, J (ρV g v) = ρV g (J v) := by
    intro g v
    have hs : ρV.asModuleEquiv.symm (ρV g v) = MonoidAlgebra.of ℝ Γ g • ρV.asModuleEquiv.symm v :=
      ρV.asModuleEquiv_symm_map_rho g v
    have hmap : JA (MonoidAlgebra.of ℝ Γ g • ρV.asModuleEquiv.symm v) =
        MonoidAlgebra.of ℝ Γ g • JA (ρV.asModuleEquiv.symm v) := JA.map_smul _ _
    simp only [J, LinearMap.coe_mk, AddHom.coe_mk, hs, hmap]
    have hback := ρV.asModuleEquiv_symm_map_rho g
      (ρV.asModuleEquiv (JA (ρV.asModuleEquiv.symm v)))
    simp only [LinearEquiv.symm_apply_apply] at hback
    have hback2 := congrArg ρV.asModuleEquiv hback.symm
    simpa only [LinearEquiv.apply_symm_apply] using hback2
  have hfinC : FiniteDimensional ℂ (ComplexWrap V J hJJ) := by
    obtain ⟨s, hs⟩ := (inferInstance : Module.Finite ℝ V).fg_top
    change Module.Finite ℂ (ComplexWrap V J hJJ)
    rw [Module.finite_def]
    refine ⟨s.image ComplexWrap.mk, ?_⟩
    rw [Submodule.eq_top_iff']
    intro x
    cases x with
    | mk v =>
      have hx : v ∈ Submodule.span ℝ (s : Set V) := by rw [hs]; trivial
      induction hx using Submodule.span_induction with
      | mem u hu =>
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hu))
      | zero => exact Submodule.zero_mem _
      | add u w _ _ hu hw =>
        change (⟨u + w⟩ : ComplexWrap V J hJJ) ∈ _
        exact Submodule.add_mem _ hu hw
      | smul r u _ hu =>
        have hsm : (⟨r • u⟩ : ComplexWrap V J hJJ) = (r : ℂ) • (⟨u⟩ : ComplexWrap V J hJJ) := by
          change ComplexWrap.mk (r • u) =
            ComplexWrap.mk ((r : ℂ).re • u + (r : ℂ).im • J u)
          simp
        rw [hsm]
        exact Submodule.smul_mem _ (r : ℂ) hu
  let ρX : Representation ℂ Γ (ComplexWrap V J hJJ) := {
    toFun := fun g => {
      toFun := fun x => ⟨ρV g x.val⟩
      map_add' := fun x y => by
        cases x; cases y
        exact congrArg ComplexWrap.mk (map_add (ρV g) _ _)
      map_smul' := fun z x => by
        cases x
        change ComplexWrap.mk (ρV g (z.re • _ + z.im • J _)) =
          ComplexWrap.mk (z.re • ρV g _ + z.im • J (ρV g _))
        simp [map_add, map_smul, hJ_equiv g] }
    map_one' := by ext x; cases x; apply congrArg ComplexWrap.mk; simp
    map_mul' := fun g h => by ext x; cases x; apply congrArg ComplexWrap.mk; simp }
  refine ⟨ComplexWrap V J hJJ, inferInstance, inferInstance, hfinC, ρX, ⟨?_⟩⟩
  refine Representation.Equiv.mk {
    toFun := fun v => (RestrictScalars.addEquiv ℝ ℂ (ComplexWrap V J hJJ)).symm ⟨v⟩
    invFun := fun x => (RestrictScalars.addEquiv ℝ ℂ (ComplexWrap V J hJJ) x).val
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun r v => by
      apply (RestrictScalars.addEquiv ℝ ℂ (ComplexWrap V J hJJ)).injective
      change (⟨r • v⟩ : ComplexWrap V J hJJ) =
        ((r : ℂ) • (⟨v⟩ : ComplexWrap V J hJJ))
      change ComplexWrap.mk (r • v) = ComplexWrap.mk ((r : ℂ).re • v + (r : ℂ).im • J v)
      simp } (fun g => by ext v; rfl)

private lemma submodule_finite_real {A M : Type} [Ring A] [Algebra ℝ A] [AddCommGroup M]
    [Module A M] [Module ℝ M] [IsScalarTower ℝ A M] [FiniteDimensional ℝ M]
    (N : Submodule A M) : FiniteDimensional ℝ N := by
  let f : N →ₗ[ℝ] M := {
    toFun := fun x => x.1
    map_add' := fun _ _ => rfl
    map_smul' := fun r x => by
      change (r • x).1 = r • x.1
      rw [← algebraMap_smul A r, ← algebraMap_smul A r]
      rfl }
  exact Module.Finite.of_injective f Subtype.val_injective

private lemma exists_simple_submodule {A V : Type} [Ring A] [Algebra ℝ A]
    [AddCommGroup V] [Module A V]
    [Module ℝ V] [IsScalarTower ℝ A V] [FiniteDimensional ℝ V] [Nontrivial V] :
    ∃ S : Submodule A V, IsSimpleModule A S := by
  classical
  have hne : ∃ d : ℕ, ∃ S : Submodule A V, S ≠ ⊥ ∧ Module.finrank ℝ S = d :=
    ⟨Module.finrank ℝ V, ⊤, top_ne_bot, finrank_top _ _⟩
  let d₀ := Nat.find hne
  obtain ⟨S, hS_ne, hS_dim⟩ := Nat.find_spec hne
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2 hS_ne
  have : FiniteDimensional ℝ S := submodule_finite_real S
  refine ⟨S, { eq_bot_or_eq_top := fun T => ?_ }⟩
  by_cases hT : T = ⊥
  · exact Or.inl hT
  · right
    by_contra hlt
    let T' : Submodule A V := T.map S.subtype
    have hT'_ne : T' ≠ ⊥ := by
      intro h0
      apply hT
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hx' : S.subtype x ∈ T' := Submodule.mem_map_of_mem hx
      rw [h0, Submodule.mem_bot] at hx'
      exact S.injective_subtype (by simpa using hx')
    have hT_ne_top : T.restrictScalars ℝ ≠ ⊤ := by
      intro htop
      apply hlt
      ext x
      simpa using Submodule.ext_iff.1 htop x
    have eTT' : T ≃ₗ[ℝ] T' := {
      toFun := fun x => ⟨S.subtype x.1, Submodule.mem_map_of_mem x.2⟩
      invFun := fun y => ⟨Classical.choose (Submodule.mem_map.1 y.2),
        (Classical.choose_spec (Submodule.mem_map.1 y.2)).1⟩
      left_inv := fun x => Subtype.ext (S.injective_subtype
        (Classical.choose_spec (Submodule.mem_map.1 (Submodule.mem_map_of_mem x.2))).2)
      right_inv := fun y => Subtype.ext
        (Classical.choose_spec (Submodule.mem_map.1 y.2)).2
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        apply Subtype.ext
        change S.subtype (r • x.1) = r • S.subtype x.1
        rw [← algebraMap_smul A r, ← algebraMap_smul A r, S.subtype.map_smul] }
    have hdim_lt : Module.finrank ℝ T' < d₀ := by
      change Module.finrank ℝ T' < Nat.find hne
      rw [← hS_dim, ← eTT'.finrank_eq]
      exact Submodule.finrank_lt hT_ne_top
    exact Nat.find_min hne hdim_lt ⟨T', hT'_ne, rfl⟩

private lemma hasComplexJ_of_not_all_scalar {A S : Type} [Ring A] [Algebra ℝ A]
    [AddCommGroup S] [Module A S] [Module ℝ S] [IsScalarTower ℝ A S] [SMulCommClass ℝ A S]
    [FiniteDimensional ℝ S] [IsSimpleModule A S]
    (hnot : ∃ T : Module.End A S, ¬ ∃ r : ℝ, T = r • (1 : Module.End A S)) :
    HasComplexJ A S := by
  classical
  let _ : DivisionRing (Module.End A S) := Module.End.instDivisionRing
  have hfinE : Module.Finite ℝ (Module.End A S) := by
    let incl : Module.End A S →ₗ[ℝ] Module.End ℝ S := {
      toFun := fun f => f.restrictScalars ℝ
      map_add' := fun f g => by ext x; rfl
      map_smul' := fun r f => by ext x; rfl }
    have hinj : Function.Injective incl := fun f g h => by
      ext x
      exact LinearMap.congr_fun h x
    exact Module.Finite.of_injective incl hinj
  rcases hnot with ⟨T, hT_not⟩
  have hint : IsIntegral ℝ T := Algebra.IsIntegral.isIntegral T
  let p : Polynomial ℝ := minpoly ℝ T
  have hirr : Irreducible p := minpoly.irreducible hint
  have hdeg_le : p.natDegree ≤ 2 := hirr.natDegree_le_two
  have hdeg_pos : 0 < p.natDegree := minpoly.natDegree_pos hint
  have hdeg_ne1 : p.natDegree ≠ 1 := by
    intro h1
    have hmon : p.Monic := minpoly.monic hint
    have hlead : p.coeff 1 = 1 := by
      rw [← h1]
      exact hmon.leadingCoeff
    have hpeq : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one h1.le, hlead, Polynomial.C_1, one_mul]
    have haev : Polynomial.aeval T p = 0 := minpoly.aeval ℝ T
    rw [hpeq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
    apply hT_not
    refine ⟨-p.coeff 0, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one] at haev
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left haev
  have hdeg2 : p.natDegree = 2 := by omega
  have hmon : p.Monic := minpoly.monic hint
  have hp_eq : p = Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 0) := by
    ext n
    rcases lt_trichotomy n 2 with hn | rfl | hn
    · interval_cases n <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    · have hlead : p.coeff 2 = 1 := by
        rw [← hdeg2]
        exact hmon.leadingCoeff
      simp [hlead, Polynomial.coeff_X_pow]
    · have hc : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hc, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, hn.ne',
        (show 1 ≠ n by omega), (show n ≠ 0 by omega)]
  let a : ℝ := p.coeff 1
  let b : ℝ := p.coeff 0
  have haev : T ^ 2 + a • T + b • (1 : Module.End A S) = 0 := by
    have h : Polynomial.aeval T p = 0 := minpoly.aeval ℝ T
    rw [hp_eq] at h
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
    exact h
  have hdisc : a ^ 2 - 4 * b < 0 := by
    by_contra hle
    push Not at hle
    let s : ℝ := Real.sqrt (a ^ 2 - 4 * b)
    let r₁ : ℝ := (a + s) / 2
    let r₂ : ℝ := (a - s) / 2
    have hs2 : s ^ 2 = a ^ 2 - 4 * b := Real.sq_sqrt hle
    have hr_sum : r₁ + r₂ = a := by simp only [r₁, r₂]; ring
    have hr_prod : r₁ * r₂ = b := by
      simp only [r₁, r₂]
      linear_combination -hs2 / 4
    have hfac : (T + r₁ • (1 : Module.End A S)) * (T + r₂ • (1 : Module.End A S)) = 0 := by
      have h1 : (T + r₁ • (1 : Module.End A S)) * (T + r₂ • (1 : Module.End A S)) =
          T ^ 2 + (r₁ + r₂) • T + (r₁ * r₂) • (1 : Module.End A S) := by
        simp only [mul_add, add_mul, ← sq, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
          smul_add, smul_smul, add_smul, mul_comm r₂ r₁]
        abel
      rw [h1, hr_sum, hr_prod, haev]
    rcases mul_eq_zero.1 hfac with h0 | h0
    · exact hT_not ⟨-r₁, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0⟩
    · exact hT_not ⟨-r₂, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0⟩
  let d : ℝ := Real.sqrt (4 * b - a ^ 2) / 2
  have hd_pos : 0 < d := div_pos (Real.sqrt_pos.2 (by linarith)) two_pos
  have hd2 : d ^ 2 = b - a ^ 2 / 4 := by
    simp only [d, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 4 * b - a ^ 2)]
    ring
  let J : Module.End A S := d⁻¹ • (T + (a / 2) • (1 : Module.End A S))
  refine ⟨J, ?_⟩
  change J * J = -1
  have hT2 : T ^ 2 + a • T = (-b) • (1 : Module.End A S) := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left haev
  have hJ2 : J * J = (d⁻¹ * d⁻¹) • (T ^ 2 + a • T + (a ^ 2 / 4) • (1 : Module.End A S)) := by
    simp only [J, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [mul_add, add_mul, add_mul, ← sq T]
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
    rw [show a / 2 * (a / 2) = a ^ 2 / 4 by ring, add_assoc, ← add_assoc ((a / 2) • T),
      ← add_smul, show a / 2 + a / 2 = a by ring, add_assoc]
  rw [hJ2, hT2, ← add_smul, show -b + a ^ 2 / 4 = -(d ^ 2) by linarith [hd2], smul_smul]
  rw [show d⁻¹ * d⁻¹ * -(d ^ 2) = -1 by field_simp [hd_pos.ne'], neg_one_smul]

private structure HomWrap (A S M : Type) [Ring A] [AddCommGroup S] [Module A S]
    [AddCommGroup M] [Module A M] (J : M →ₗ[A] M) (_hJ : J ∘ₗ J = -1) where
  val : S →ₗ[A] M

section HomInstances

variable {A S M : Type} [Ring A] [AddCommGroup S] [Module A S]
  [AddCommGroup M] [Module A M] {J : M →ₗ[A] M} {hJ : J ∘ₗ J = -1}

private instance : AddCommGroup (HomWrap A S M J hJ) where
  add f g := ⟨f.val + g.val⟩
  add_assoc f g h := by
    change HomWrap.mk ((f.val + g.val) + h.val) = HomWrap.mk (f.val + (g.val + h.val))
    rw [add_assoc]
  zero := ⟨0⟩
  zero_add f := by change HomWrap.mk (0 + f.val) = f; rw [zero_add]
  add_zero f := by change HomWrap.mk (f.val + 0) = f; rw [add_zero]
  nsmul n f := ⟨n • f.val⟩
  nsmul_zero f := by change HomWrap.mk (0 • f.val) = HomWrap.mk 0; rw [zero_smul]
  nsmul_succ n f := by
    change HomWrap.mk ((n + 1) • f.val) = HomWrap.mk (n • f.val + f.val)
    rw [add_smul, one_smul]
  neg f := ⟨-f.val⟩
  zsmul z f := ⟨z • f.val⟩
  zsmul_zero' f := by change HomWrap.mk ((0 : ℤ) • f.val) = HomWrap.mk 0; rw [zero_smul]
  zsmul_succ' n f := by
    change HomWrap.mk (((n : ℤ) + 1) • f.val) = HomWrap.mk ((n : ℤ) • f.val + f.val)
    rw [add_smul, one_smul]
  zsmul_neg' n f := by
    change HomWrap.mk (Int.negSucc n • f.val) = HomWrap.mk (-((n.succ : ℤ) • f.val))
    rw [negSucc_zsmul, natCast_zsmul, Nat.succ_eq_add_one]
  neg_add_cancel f := by
    change HomWrap.mk (-f.val + f.val) = HomWrap.mk 0
    rw [neg_add_cancel]
  add_comm f g := by
    change HomWrap.mk (f.val + g.val) = HomWrap.mk (g.val + f.val)
    rw [add_comm]

private instance [Algebra ℝ A] [Module ℝ M] [IsScalarTower ℝ A M] [SMulCommClass ℝ A M] :
    Module ℂ (HomWrap A S M J hJ) where
  smul z f := ⟨z.re • f.val + z.im • (J ∘ₗ f.val)⟩
  one_smul f := by
    change HomWrap.mk ((1 : ℂ).re • f.val + (1 : ℂ).im • (J ∘ₗ f.val)) = f
    simp
  mul_smul z w f := by
    cases f with
    | mk fv =>
      have hJJ : J ∘ₗ J = -1 := hJ
      have hJr : ∀ (r : ℝ) (m : M), J (r • m) = r • J m := fun r m => by
        rw [← algebraMap_smul A r, ← algebraMap_smul A r, J.map_smul]
      change HomWrap.mk ((z * w).re • fv + (z * w).im • (J ∘ₗ fv)) =
        HomWrap.mk (z.re • (w.re • fv + w.im • (J ∘ₗ fv)) +
          z.im • (J ∘ₗ (w.re • fv + w.im • (J ∘ₗ fv))))
      apply congrArg HomWrap.mk
      ext x
      have hJx : J (J (fv x)) = -fv x := by
        have h := LinearMap.congr_fun hJJ (fv x)
        simpa using h
      simp only [Complex.mul_re, Complex.mul_im, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, map_add, hJr, hJx]
      module
  smul_zero z := by
    change HomWrap.mk (z.re • (0 : S →ₗ[A] M) + z.im • (J ∘ₗ 0)) = HomWrap.mk 0
    simp
  smul_add z f g := by
    cases f with
    | mk fv =>
      cases g with
      | mk gv =>
        change HomWrap.mk (z.re • (fv + gv) + z.im • (J ∘ₗ (fv + gv))) =
          HomWrap.mk ((z.re • fv + z.im • (J ∘ₗ fv)) + (z.re • gv + z.im • (J ∘ₗ gv)))
        apply congrArg HomWrap.mk
        ext x
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add, smul_add]
        module
  add_smul z w f := by
    cases f with
    | mk fv =>
      change HomWrap.mk ((z + w).re • fv + (z + w).im • (J ∘ₗ fv)) =
        HomWrap.mk ((z.re • fv + z.im • (J ∘ₗ fv)) + (w.re • fv + w.im • (J ∘ₗ fv)))
      apply congrArg HomWrap.mk
      ext x
      simp only [Complex.add_re, Complex.add_im, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, add_smul]
      module
  zero_smul f := by
    change HomWrap.mk ((0 : ℂ).re • f.val + (0 : ℂ).im • (J ∘ₗ f.val)) = HomWrap.mk 0
    simp

end HomInstances

private lemma finite_hom_real {A S M : Type} [Ring A] [Algebra ℝ A]
    [AddCommGroup S] [Module A S] [Module ℝ S] [IsScalarTower ℝ A S] [SMulCommClass ℝ A S]
    [FiniteDimensional ℝ S]
    [AddCommGroup M] [Module A M] [Module ℝ M] [IsScalarTower ℝ A M] [SMulCommClass ℝ A M]
    [FiniteDimensional ℝ M] :
    FiniteDimensional ℝ (S →ₗ[A] M) :=
  Module.Finite.of_injective
    ({ toFun := fun f => f.restrictScalars ℝ
       map_add' := fun _ _ => by ext; rfl
       map_smul' := fun _ _ => by ext; rfl } : (S →ₗ[A] M) →ₗ[ℝ] (S →ₗ[ℝ] M))
    (fun _ _ h => LinearMap.ext fun x => LinearMap.congr_fun h x)

private lemma even_finrank_hom_of_hasComplexJ {A S M : Type} [Ring A] [Algebra ℝ A]
    [AddCommGroup S] [Module A S] [Module ℝ S] [IsScalarTower ℝ A S] [SMulCommClass ℝ A S]
    [FiniteDimensional ℝ S]
    [AddCommGroup M] [Module A M] [Module ℝ M] [IsScalarTower ℝ A M] [SMulCommClass ℝ A M]
    [FiniteDimensional ℝ M]
    (hJ : HasComplexJ A M) :
    Even (Module.finrank ℝ (S →ₗ[A] M)) := by
  have : FiniteDimensional ℝ (S →ₗ[A] M) := finite_hom_real
  rcases hJ with ⟨J, hJ⟩
  let e : RestrictScalars ℝ ℂ (HomWrap A S M J hJ) ≃ₗ[ℝ] (S →ₗ[A] M) := {
    toFun := fun f => (RestrictScalars.addEquiv ℝ ℂ _ f).val
    invFun := fun f => (RestrictScalars.addEquiv ℝ ℂ _).symm ⟨f⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun r f => by
      change ((r : ℂ).re • (RestrictScalars.addEquiv ℝ ℂ _ f).val +
        (r : ℂ).im • (J ∘ₗ (RestrictScalars.addEquiv ℝ ℂ _ f).val)) =
        r • (RestrictScalars.addEquiv ℝ ℂ _ f).val
      simp }
  have hfinR : FiniteDimensional ℝ (HomWrap A S M J hJ) :=
    Module.Finite.equiv e.symm
  have hfinC : FiniteDimensional ℂ (HomWrap A S M J hJ) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ (HomWrap A S M J hJ)
  have hdim : Module.finrank ℝ (S →ₗ[A] M) =
      2 * Module.finrank ℂ (HomWrap A S M J hJ) := by
    rw [e.symm.finrank_eq]
    have hmul := Module.finrank_mul_finrank ℝ ℂ (HomWrap A S M J hJ)
    rw [Complex.finrank_real_complex] at hmul
    exact hmul.symm
  exact ⟨Module.finrank ℂ (HomWrap A S M J hJ), by omega⟩

private lemma finrank_hom_prod {A S M N : Type} [Ring A] [Algebra ℝ A]
    [AddCommGroup S] [Module A S] [Module ℝ S] [IsScalarTower ℝ A S] [SMulCommClass ℝ A S]
    [FiniteDimensional ℝ S]
    [AddCommGroup M] [Module A M] [Module ℝ M] [IsScalarTower ℝ A M] [SMulCommClass ℝ A M]
    [FiniteDimensional ℝ M]
    [AddCommGroup N] [Module A N] [Module ℝ N] [IsScalarTower ℝ A N] [SMulCommClass ℝ A N]
    [FiniteDimensional ℝ N] :
    Module.finrank ℝ (S →ₗ[A] M × N) =
      Module.finrank ℝ (S →ₗ[A] M) + Module.finrank ℝ (S →ₗ[A] N) := by
  have : FiniteDimensional ℝ (S →ₗ[A] M) := finite_hom_real
  have : FiniteDimensional ℝ (S →ₗ[A] N) := finite_hom_real
  let e : (S →ₗ[A] M × N) ≃ₗ[ℝ] (S →ₗ[A] M) × (S →ₗ[A] N) := {
    toFun := fun f => (LinearMap.fst A M N ∘ₗ f, LinearMap.snd A M N ∘ₗ f)
    invFun := fun p => p.1.prod p.2
    left_inv := fun f => by ext x <;> rfl
    right_inv := fun p => by ext x <;> rfl
    map_add' := fun f g => by ext x <;> rfl
    map_smul' := fun r f => by ext x <;> rfl }
  rw [e.finrank_eq, Module.finrank_prod]

private lemma finrank_hom_congr {A S M N : Type} [Ring A] [Algebra ℝ A]
    [AddCommGroup S] [Module A S] [Module ℝ S] [IsScalarTower ℝ A S] [SMulCommClass ℝ A S]
    [AddCommGroup M] [Module A M] [Module ℝ M] [IsScalarTower ℝ A M] [SMulCommClass ℝ A M]
    [AddCommGroup N] [Module A N] [Module ℝ N] [IsScalarTower ℝ A N] [SMulCommClass ℝ A N]
    (e : M ≃ₗ[A] N) :
    Module.finrank ℝ (S →ₗ[A] M) = Module.finrank ℝ (S →ₗ[A] N) := by
  let h : (S →ₗ[A] M) ≃ₗ[ℝ] (S →ₗ[A] N) := {
    toFun := fun f => e.toLinearMap ∘ₗ f
    invFun := fun g => e.symm.toLinearMap ∘ₗ g
    left_inv := fun f => by ext x; simp
    right_inv := fun g => by ext x; simp
    map_add' := fun f g => by ext x; simp
    map_smul' := fun r f => by
      ext x
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, RingHom.id_apply]
      change e (r • f x) = r • e (f x)
      rw [← algebraMap_smul A r, ← algebraMap_smul A r, e.map_smul] }
  exact h.finrank_eq

private lemma main_induction {A : Type} [Ring A] [Algebra ℝ A] [IsSemisimpleRing A] :
    ∀ (d : ℕ) (V W U : Type) [AddCommGroup V] [Module A V] [Module ℝ V] [IsScalarTower ℝ A V]
      [SMulCommClass ℝ A V] [FiniteDimensional ℝ V]
      [AddCommGroup W] [Module A W] [Module ℝ W] [IsScalarTower ℝ A W]
      [SMulCommClass ℝ A W] [FiniteDimensional ℝ W]
      [AddCommGroup U] [Module A U] [Module ℝ U] [IsScalarTower ℝ A U]
      [SMulCommClass ℝ A U] [FiniteDimensional ℝ U],
      Module.finrank ℝ V ≤ d →
      HasComplexJ A W → HasComplexJ A U →
      Nonempty ((V × W) ≃ₗ[A] U) →
      HasComplexJ A V := by
  intro d
  induction d with
  | zero =>
    intro V W U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd _ _ _
    have h0 : Module.finrank ℝ V = 0 := Nat.eq_zero_of_le_zero hd
    have : Subsingleton V := Module.finrank_zero_iff.1 h0
    refine ⟨0, ?_⟩
    ext x
    exact Subsingleton.elim _ _
  | succ d ih =>
    intro V W U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hW hU ⟨e⟩
    by_cases hV0 : Module.finrank ℝ V = 0
    · exact ih V W U (by omega) hW hU ⟨e⟩
    have : Nontrivial V := Module.finrank_pos_iff.1 (Nat.pos_of_ne_zero hV0)
    obtain ⟨S, hS⟩ := exists_simple_submodule (A := A) (V := V)
    have : IsSimpleModule A S := hS
    have : Nontrivial S := IsSimpleModule.nontrivial A S
    have : FiniteDimensional ℝ S := submodule_finite_real S
    have hS_pos : 0 < Module.finrank ℝ S := Module.finrank_pos
    have : IsSemisimpleModule A V := IsSemisimpleRing.isSemisimpleModule
    obtain ⟨V', hcompl⟩ := exists_isCompl S
    have : FiniteDimensional ℝ V' := submodule_finite_real V'
    let eV : V ≃ₗ[A] S × V' := (Submodule.prodEquivOfIsCompl S V' hcompl).symm
    have hdimV : Module.finrank ℝ V = Module.finrank ℝ S + Module.finrank ℝ V' := by
      have eVR : V ≃ₗ[ℝ] S × V' := {
        toFun := eV
        invFun := eV.symm
        left_inv := eV.left_inv
        right_inv := eV.right_inv
        map_add' := eV.map_add
        map_smul' := fun r x => by
          change (eV (r • x) : S × V') = r • (eV x : S × V')
          rw [← algebraMap_smul A r, ← algebraMap_smul A r, eV.map_smul] }
      rw [eVR.finrank_eq, Module.finrank_prod]
    by_cases hnot : ∃ T : Module.End A S, ¬ ∃ r : ℝ, T = r • (1 : Module.End A S)
    · have hJS : HasComplexJ A S := hasComplexJ_of_not_all_scalar hnot
      let eSW : (V' × (S × W)) ≃ₗ[A] ((S × V') × W) := {
        toFun := fun p => ((p.2.1, p.1), p.2.2)
        invFun := fun q => (q.1.2, (q.1.1, q.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      let e' : (V' × (S × W)) ≃ₗ[A] U :=
        eSW.trans ((eV.symm.prodCongr (LinearEquiv.refl A W)).trans e)
      have hJV' : HasComplexJ A V' :=
        ih V' (S × W) U (by omega) (hasComplexJ_prod hJS hW) hU ⟨e'⟩
      exact hasComplexJ_congr eV (hasComplexJ_prod hJS hJV')
    · push Not at hnot
      have hdim_end : Module.finrank ℝ (S →ₗ[A] S) = 1 := by
        have : FiniteDimensional ℝ (S →ₗ[A] S) := finite_hom_real
        rw [finrank_eq_one_iff']
        refine ⟨1, one_ne_zero, fun T => ?_⟩
        rcases hnot T with ⟨r, hr⟩
        exact ⟨r, hr.symm⟩
      have hW_even : Even (Module.finrank ℝ (S →ₗ[A] W)) := even_finrank_hom_of_hasComplexJ hW
      have hU_even : Even (Module.finrank ℝ (S →ₗ[A] U)) := even_finrank_hom_of_hasComplexJ hU
      have hhom_eq : Module.finrank ℝ (S →ₗ[A] S) + Module.finrank ℝ (S →ₗ[A] V') +
          Module.finrank ℝ (S →ₗ[A] W) = Module.finrank ℝ (S →ₗ[A] U) := by
        have h1 := finrank_hom_congr (S := S) (eV.symm.prodCongr (LinearEquiv.refl A W) |>.trans e)
        rw [finrank_hom_prod, finrank_hom_prod] at h1
        exact h1
      have hV'_pos : 0 < Module.finrank ℝ (S →ₗ[A] V') := by
        rcases hW_even with ⟨kw, hkw⟩
        rcases hU_even with ⟨ku, hku⟩
        omega
      have : Nontrivial (S →ₗ[A] V') := Module.finrank_pos_iff.1 hV'_pos
      obtain ⟨f, hf0⟩ := exists_ne (0 : S →ₗ[A] V')
      have hf_inj : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot]
        rcases (eq_bot_or_eq_top (LinearMap.ker f)) with hk | hk
        · exact hk
        · exfalso
          apply hf0
          ext x
          have hx : x ∈ LinearMap.ker f := by rw [hk]; trivial
          exact congrArg Subtype.val (LinearMap.mem_ker.1 hx)
      let S₂ : Submodule A V' := LinearMap.range f
      let eS : S ≃ₗ[A] S₂ := LinearEquiv.ofInjective f hf_inj
      have : IsSemisimpleModule A V' := IsSemisimpleRing.isSemisimpleModule
      obtain ⟨V'', hcompl2⟩ := exists_isCompl S₂
      have : FiniteDimensional ℝ V'' := submodule_finite_real V''
      let eV' : V' ≃ₗ[A] S × V'' :=
        (Submodule.prodEquivOfIsCompl S₂ V'' hcompl2).symm.trans
          (eS.symm.prodCongr (LinearEquiv.refl A V''))
      have hdimV' : Module.finrank ℝ V' = Module.finrank ℝ S + Module.finrank ℝ V'' := by
        have eV'R : V' ≃ₗ[ℝ] S × V'' := {
          toFun := eV'
          invFun := eV'.symm
          left_inv := eV'.left_inv
          right_inv := eV'.right_inv
          map_add' := eV'.map_add
          map_smul' := fun r x => by
            change (eV' (r • x) : S × V'') = r • (eV' x : S × V'')
            rw [← algebraMap_smul A r, ← algebraMap_smul A r, eV'.map_smul] }
        rw [eV'R.finrank_eq, Module.finrank_prod]
      have hJV'' : HasComplexJ A V'' := by
        let eSSW : (V'' × ((S × S) × W)) ≃ₗ[A] ((S × (S × V'')) × W) := {
          toFun := fun p => ((p.2.1.1, (p.2.1.2, p.1)), p.2.2)
          invFun := fun q => (q.1.2.2, ((q.1.1, q.1.2.1), q.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        let e_tot : (V'' × ((S × S) × W)) ≃ₗ[A] U :=
          eSSW.trans ((((LinearEquiv.refl A S).prodCongr eV'.symm).trans eV.symm).prodCongr
            (LinearEquiv.refl A W) |>.trans e)
        exact ih V'' ((S × S) × W) U (by omega)
          (hasComplexJ_prod hasComplexJ_double hW) hU ⟨e_tot⟩
      exact hasComplexJ_congr (eV.trans ((LinearEquiv.refl A S).prodCongr eV') |>.trans
        (LinearEquiv.prodAssoc A S S V'').symm)
        (hasComplexJ_prod hasComplexJ_double hJV'')

private lemma smulComm_asModule {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ Γ V) : SMulCommClass ℝ ℝ[Γ] ρ.asModule :=
  { smul_comm := fun r a x => by
      rw [← algebraMap_smul ℝ[Γ] r (a • x), ← algebraMap_smul ℝ[Γ] r x,
        ← mul_smul, ← mul_smul, Algebra.commutes] }

private lemma solution_aux : type_of% @OMA.S_mo_491233.main := by
  intro Γ V _ _ _ _ _ ρV ⟨W, U, instAddW, instModW, instFinW, instAddU, instModU, instFinU,
    ρW, ρU, ⟨e⟩⟩
  let _ : AddCommGroup W := instAddW
  let _ : Module ℂ W := instModW
  have : FiniteDimensional ℂ W := instFinW
  let _ : AddCommGroup U := instAddU
  let _ : Module ℂ U := instModU
  have : FiniteDimensional ℂ U := instFinU
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have : SMulCommClass ℝ ℝ[Γ] ρV.asModule := smulComm_asModule ρV
  have : FiniteDimensional ℝ (RealifyMod ρW) := finiteDimensional_realifyMod ρW
  have : FiniteDimensional ℝ (RealifyMod ρU) := finiteDimensional_realifyMod ρU
  let rW := RestrictScalars.addEquiv ℝ ℂ W
  let rU := RestrictScalars.addEquiv ℝ ℂ U
  let toF : (ρV.asModule × RealifyMod ρW) →ₗ[ℝ] RealifyMod ρU := {
    toFun := fun p => ⟨rU (e (ρV.asModuleEquiv p.1, rW.symm p.2.val))⟩
    map_add' := fun p q => by
      change RealifyMod.mk (rU (e (ρV.asModuleEquiv p.1 + ρV.asModuleEquiv q.1,
        rW.symm p.2.val + rW.symm q.2.val))) =
        RealifyMod.mk (rU (e (ρV.asModuleEquiv p.1, rW.symm p.2.val)) +
          rU (e (ρV.asModuleEquiv q.1, rW.symm q.2.val)))
      rw [← Prod.mk_add_mk, map_add, map_add]
    map_smul' := fun r p => by
      have hr1 : ρV.asModuleEquiv (r • p.1) = r • ρV.asModuleEquiv p.1 :=
        map_smul ρV.asModuleEquiv r p.1
      have hr2 : rW.symm ((r • p.2 : RealifyMod ρW).val) = r • rW.symm p.2.val := rfl
      change RealifyMod.mk (rU (e (ρV.asModuleEquiv (r • p.1),
        rW.symm ((r • p.2 : RealifyMod ρW).val)))) =
        r • RealifyMod.mk (rU (e (ρV.asModuleEquiv p.1, rW.symm p.2.val)))
      rw [hr1, hr2, ← Prod.smul_mk, map_smul]
      rfl }
  let eMod : (ρV.asModule × RealifyMod ρW) ≃ₗ[ℝ[Γ]] RealifyMod ρU := {
    toFun := toF
    invFun := fun u =>
      let q := e.symm (rU.symm u.val)
      (ρV.asModuleEquiv.symm q.1, ⟨rW q.2⟩)
    left_inv := fun p => by
      cases p with
      | mk p1 p2 =>
        cases p2
        apply Prod.ext <;> simp [toF, rW, rU]
    right_inv := fun u => by
      cases u
      change RealifyMod.mk (rU (e (ρV.asModuleEquiv (ρV.asModuleEquiv.symm _), rW.symm (rW _)))) =
        RealifyMod.mk _
      simp
    map_add' := fun p q => toF.map_add p q
    map_smul' := fun a p => by
      induction a using MonoidAlgebra.induction_on with
      | of g =>
        have h1 : ρV.asModuleEquiv (MonoidAlgebra.of ℝ Γ g • p.1) = ρV g (ρV.asModuleEquiv p.1) := by
          have h := congrArg ρV.asModuleEquiv
            (ρV.asModuleEquiv_symm_map_rho g (ρV.asModuleEquiv p.1))
          simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using h.symm
        have h2 : rW.symm ((MonoidAlgebra.of ℝ Γ g • p.2 : RealifyMod ρW).val) =
            (OMA.S_mo_491233.realify ρW) g (rW.symm p.2.val) := by
          change rW.symm ((realifyAlgHom ρW (MonoidAlgebra.of ℝ Γ g)) p.2).val =
            (OMA.S_mo_491233.realify ρW) g (rW.symm p.2.val)
          simp [realifyAlgHom]
          rfl
        have h3 := LinearMap.congr_fun (e.isIntertwining' g)
          (ρV.asModuleEquiv p.1, rW.symm p.2.val)
        change RealifyMod.mk (rU (e (ρV.asModuleEquiv (MonoidAlgebra.of ℝ Γ g • p.1),
          rW.symm ((MonoidAlgebra.of ℝ Γ g • p.2 : RealifyMod ρW).val)))) =
          MonoidAlgebra.of ℝ Γ g • (⟨rU (e (ρV.asModuleEquiv p.1, rW.symm p.2.val))⟩ :
            RealifyMod ρU)
        rw [h1, h2]
        have h3' : e (ρV g (ρV.asModuleEquiv p.1),
            (OMA.S_mo_491233.realify ρW) g (rW.symm p.2.val)) =
            (OMA.S_mo_491233.realify ρU) g (e (ρV.asModuleEquiv p.1, rW.symm p.2.val)) := h3
        rw [h3']
        change RealifyMod.mk (ρU g (rU (e (ρV.asModuleEquiv p.1, rW.symm p.2.val)))) =
          RealifyMod.mk ((realifyAlgHom ρU (MonoidAlgebra.of ℝ Γ g))
            ⟨rU (e (ρV.asModuleEquiv p.1, rW.symm p.2.val))⟩ |>.val)
        simp [realifyAlgHom]
      | add a b ha hb =>
        dsimp only [RingHom.id_apply] at ha hb ⊢
        rw [add_smul, toF.map_add, ha, hb, ← add_smul]
      | smul r a ha =>
        dsimp only [RingHom.id_apply] at ha ⊢
        rw [smul_assoc, toF.map_smul, ha, smul_assoc] }
  have hJV : HasComplexJ ℝ[Γ] ρV.asModule :=
    main_induction (Module.finrank ℝ ρV.asModule) ρV.asModule (RealifyMod ρW) (RealifyMod ρU)
      le_rfl (hasComplexJ_realifyMod ρW) (hasComplexJ_realifyMod ρU) ⟨eMod⟩
  exact exists_complex_rep_of_hasComplexJ ρV hJV

end OMA.P_mo_491233

theorem OMA.solution : type_of% @OMA.S_mo_491233.main :=
  OMA.P_mo_491233.solution_aux

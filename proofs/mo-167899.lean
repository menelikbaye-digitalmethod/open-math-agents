import OMAStatements.S_mo_167899
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing

open scoped TensorProduct
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_167899

private abbrev P := MvPolynomial ℕ ℚ
private abbrev A := FractionRing P
private abbrev R := A ⊗[ℚ] A
private abbrev D := MvPolynomial (ℕ ⊕ ℕ) ℚ
private abbrev K := FractionRing D

private noncomputable def z (i : ℕ) : R :=
  algebraMap P A (MvPolynomial.X i) ⊗ₜ[ℚ] 1 - 1 ⊗ₜ[ℚ] algebraMap P A (MvPolynomial.X i)

private noncomputable def I (k : ℕ) : Ideal R :=
  Ideal.span (z '' {i : ℕ | i < k})

private noncomputable abbrev N (k : ℕ) : ModuleCat.{0} R :=
  ModuleCat.of R (R ⧸ I k)

private lemma injectiveDimension_field_self_lt_top :
    CategoryTheory.injectiveDimension (ModuleCat.of A A) < ⊤ := by
  have hbaer : Module.Baer A A := by
    intro J g
    rcases Ideal.eq_bot_or_top J with hJ | hJ
    · refine ⟨0, fun x hx => ?_⟩
      have hx0 : x = 0 := by simpa [hJ] using hx
      subst hx0
      have hz0 : (⟨0, hx⟩ : J) = 0 := rfl
      simp [hz0]
    · refine ⟨g ⟨1, by simp [hJ]⟩ • LinearMap.id, fun x hx => ?_⟩
      have h1 : (⟨x, hx⟩ : J) = x • (⟨1, by simp [hJ]⟩ : J) := by
        ext
        simp
      rw [h1, map_smul]
      simp [smul_eq_mul, mul_comm]
  have : Module.Injective A A := hbaer.injective
  have : CategoryTheory.Injective (ModuleCat.of A A) :=
    Module.injective_object_of_injective_module (R := A) (M := A)
  have : HasInjectiveDimensionLT (ModuleCat.of A A) 1 := inferInstance
  have hlt : CategoryTheory.injectiveDimension (ModuleCat.of A A) < ((1 : ℕ) : WithBot ℕ∞) :=
    CategoryTheory.injectiveDimension_lt_iff.mpr this
  exact lt_of_lt_of_le hlt le_top

private lemma envAction_self_apply (r x : R) : envAction ℚ A A r x = r * x := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add r₁ r₂ hr₁ hr₂ =>
    simp [map_add, add_mul, hr₁, hr₂]
  | tmul a₁ a₂ =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      simp [map_add, mul_add, hx₁, hx₂]
    | tmul b₁ b₂ =>
      change (a₁ * b₁) ⊗ₜ[ℚ] (a₂ * b₂) = (a₁ ⊗ₜ[ℚ] a₂) * (b₁ ⊗ₜ[ℚ] b₂)
      rw [Algebra.TensorProduct.tmul_mul_tmul]

private lemma injectiveDimension_tensorEnvModule_self :
    CategoryTheory.injectiveDimension (tensorEnvModule ℚ A A) =
      CategoryTheory.injectiveDimension (ModuleCat.of R R) := by
  let e : (tensorEnvModule ℚ A A : Type) ≃ₗ[R] (ModuleCat.of R R : Type) :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => envAction_self_apply r x }
  exact ModuleCat.injectiveDimension_eq_of_linearEquiv e

private def σ (k i : ℕ) : ℕ ⊕ ℕ :=
  if i < k then Sum.inl i else Sum.inr i

private lemma σ_injective (k : ℕ) : Function.Injective (σ k) := by
  intro i j hij
  dsimp only [σ] at hij
  split_ifs at hij <;> simp_all

private noncomputable def α : A →ₐ[ℚ] K :=
  IsFractionRing.liftAlgHom (R := ℚ) (A := P) (K := A) (L := K)
    (g := (IsScalarTower.toAlgHom ℚ D K).comp (MvPolynomial.rename Sum.inl))
    ((IsFractionRing.injective D K).comp (MvPolynomial.rename_injective Sum.inl Sum.inl_injective))

private noncomputable def β (k : ℕ) : A →ₐ[ℚ] K :=
  IsFractionRing.liftAlgHom (R := ℚ) (A := P) (K := A) (L := K)
    (g := (IsScalarTower.toAlgHom ℚ D K).comp (MvPolynomial.rename (σ k)))
    ((IsFractionRing.injective D K).comp (MvPolynomial.rename_injective (σ k) (σ_injective k)))

private lemma α_algebraMap (p : P) :
    α (algebraMap P A p) = algebraMap D K (MvPolynomial.rename Sum.inl p) := by
  exact IsFractionRing.lift_algebraMap
    (g := ((IsScalarTower.toAlgHom ℚ D K).comp (MvPolynomial.rename Sum.inl)).toRingHom)
    ((IsFractionRing.injective D K).comp (MvPolynomial.rename_injective Sum.inl Sum.inl_injective))
    p

private lemma β_algebraMap (k : ℕ) (p : P) :
    β k (algebraMap P A p) = algebraMap D K (MvPolynomial.rename (σ k) p) := by
  exact IsFractionRing.lift_algebraMap
    (g := ((IsScalarTower.toAlgHom ℚ D K).comp (MvPolynomial.rename (σ k))).toRingHom)
    ((IsFractionRing.injective D K).comp (MvPolynomial.rename_injective (σ k) (σ_injective k)))
    p

private noncomputable def Φ (k : ℕ) : R →ₐ[ℚ] K :=
  Algebra.TensorProduct.lift α (β k) (fun _ _ => Commute.all _ _)

private noncomputable def ψ : D →ₐ[ℚ] R :=
  MvPolynomial.aeval
    (Sum.elim
      (fun i => algebraMap P A (MvPolynomial.X i) ⊗ₜ[ℚ] 1)
      (fun i => 1 ⊗ₜ[ℚ] algebraMap P A (MvPolynomial.X i)))

private def τ (k : ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.elim Sum.inl (σ k)

private noncomputable def ρ (k : ℕ) : D →ₐ[ℚ] D :=
  MvPolynomial.rename (τ k)

private lemma ψ_rename_inl (p : P) :
    ψ (MvPolynomial.rename Sum.inl p) = algebraMap P A p ⊗ₜ[ℚ] 1 := by
  let lhs : P →ₐ[ℚ] R := ψ.comp (MvPolynomial.rename Sum.inl)
  let rhs : P →ₐ[ℚ] R := Algebra.TensorProduct.includeLeft.comp (IsScalarTower.toAlgHom ℚ P A)
  have h : lhs = rhs := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [lhs, rhs, ψ]
  exact AlgHom.congr_fun h p

private lemma ψ_rename_inr (q : P) :
    ψ (MvPolynomial.rename Sum.inr q) = 1 ⊗ₜ[ℚ] algebraMap P A q := by
  let lhs : P →ₐ[ℚ] R := ψ.comp (MvPolynomial.rename Sum.inr)
  let rhs : P →ₐ[ℚ] R := Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom ℚ P A)
  have h : lhs = rhs := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [lhs, rhs, ψ]
  exact AlgHom.congr_fun h q

private lemma Φ_comp_ψ (k : ℕ) :
    (Φ k).comp ψ = (IsScalarTower.toAlgHom ℚ D K).comp (ρ k) := by
  apply MvPolynomial.algHom_ext
  rintro (i | i)
  · simp [Φ, ψ, α_algebraMap, ρ, τ]
  · simp [Φ, ψ, β_algebraMap, ρ, τ]

private lemma exists_common_denom (u : R) :
    ∃ s t : P, s ≠ 0 ∧ t ≠ 0 ∧ ∃ F : D,
      (algebraMap P A s ⊗ₜ[ℚ] algebraMap P A t) * u = ψ F := by
  induction u using TensorProduct.induction_on with
  | zero =>
    exact ⟨1, 1, one_ne_zero, one_ne_zero, 0, by simp⟩
  | tmul a b =>
    obtain ⟨p, s, hs, ha⟩ := IsFractionRing.div_surjective (A := P) a
    obtain ⟨q, t, ht, hb⟩ := IsFractionRing.div_surjective (A := P) b
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    have ht0 : t ≠ 0 := nonZeroDivisors.ne_zero ht
    have has : algebraMap P A s * a = algebraMap P A p := by
      have hne : algebraMap P A s ≠ 0 :=
        (map_ne_zero_iff (algebraMap P A) (IsFractionRing.injective P A)).mpr hs0
      rw [← ha, mul_div_cancel₀ _ hne]
    have hbt : algebraMap P A t * b = algebraMap P A q := by
      have hne : algebraMap P A t ≠ 0 :=
        (map_ne_zero_iff (algebraMap P A) (IsFractionRing.injective P A)).mpr ht0
      rw [← hb, mul_div_cancel₀ _ hne]
    refine ⟨s, t, hs0, ht0, MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q, ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, has, hbt, map_mul, ψ_rename_inl, ψ_rename_inr,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add u₁ u₂ h₁ h₂ =>
    obtain ⟨s₁, t₁, hs₁, ht₁, F₁, hF₁⟩ := h₁
    obtain ⟨s₂, t₂, hs₂, ht₂, F₂, hF₂⟩ := h₂
    refine ⟨s₁ * s₂, t₁ * t₂, mul_ne_zero hs₁ hs₂, mul_ne_zero ht₁ ht₂,
      (MvPolynomial.rename Sum.inl s₂ * MvPolynomial.rename Sum.inr t₂) * F₁ +
      (MvPolynomial.rename Sum.inl s₁ * MvPolynomial.rename Sum.inr t₁) * F₂, ?_⟩
    have hprod : (algebraMap P A (s₁ * s₂) ⊗ₜ[ℚ] algebraMap P A (t₁ * t₂)) =
        (algebraMap P A s₁ ⊗ₜ[ℚ] algebraMap P A t₁) *
        (algebraMap P A s₂ ⊗ₜ[ℚ] algebraMap P A t₂) := by
      rw [map_mul, map_mul, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hprod, mul_add]
    conv_rhs =>
      simp only [map_add, map_mul, ψ_rename_inl, ψ_rename_inr, ← hF₁, ← hF₂,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    ring

private noncomputable def J (k : ℕ) : Ideal D :=
  Ideal.span {f : D | ∃ i < k, MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i) = f}

private lemma sub_rename_mem_J (k : ℕ) (F : D) : F - ρ k F ∈ J k := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    simp [ρ]
  | add F₁ F₂ h₁ h₂ =>
    have heq : (F₁ + F₂) - ρ k (F₁ + F₂) = (F₁ - ρ k F₁) + (F₂ - ρ k F₂) := by
      rw [map_add]
      ring
    rw [heq]
    exact (J k).add_mem h₁ h₂
  | mul_X F x hF =>
    have hx : (MvPolynomial.X x : D) - MvPolynomial.X (τ k x) ∈ J k := by
      cases x with
      | inl i => simp [τ]
      | inr i =>
        dsimp only [τ, Sum.elim_inr, σ]
        split_ifs with hi
        · have hmem : (MvPolynomial.X (Sum.inl i) : D) - MvPolynomial.X (Sum.inr i) ∈ J k :=
            Ideal.subset_span ⟨i, hi, rfl⟩
          have hneg : (MvPolynomial.X (Sum.inr i) : D) - MvPolynomial.X (Sum.inl i) =
              -((MvPolynomial.X (Sum.inl i) : D) - MvPolynomial.X (Sum.inr i)) := by ring
          rw [hneg]
          exact (J k).neg_mem hmem
        · simp
    have hρX : ρ k (MvPolynomial.X x) = MvPolynomial.X (τ k x) := by
      simp [ρ]
    have heq : F * MvPolynomial.X x - ρ k (F * MvPolynomial.X x) =
        MvPolynomial.X x * (F - ρ k F) + ρ k F * (MvPolynomial.X x - MvPolynomial.X (τ k x)) := by
      rw [map_mul, hρX]
      ring
    rw [heq]
    exact (J k).add_mem ((J k).mul_mem_left _ hF) ((J k).mul_mem_left _ hx)

private lemma ψ_mem_I_of_mem_J (k : ℕ) {F : D} (hF : F ∈ J k) : ψ F ∈ I k := by
  have hle : J k ≤ (I k).comap ψ.toRingHom := by
    rw [J, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    change ψ (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) ∈ I k
    have heq : ψ (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) = z i := by
      simp [ψ, z]
    rw [heq]
    exact Ideal.subset_span ⟨i, hi, rfl⟩
  exact hle hF

private lemma mem_I_iff_Φ_eq_zero (k : ℕ) (u : R) : u ∈ I k ↔ Φ k u = 0 := by
  constructor
  · intro hu
    have hle : I k ≤ RingHom.ker (Φ k).toRingHom := by
      rw [I, Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hik : i < k := hi
      change Φ k (z i) = 0
      simp [Φ, z, α_algebraMap, β_algebraMap, σ, hik]
    exact hle hu
  · intro hu
    obtain ⟨s, t, hs, ht, F, hF⟩ := exists_common_denom u
    have hρ0 : ρ k F = 0 := by
      apply IsFractionRing.injective D K
      have h1 : (IsScalarTower.toAlgHom ℚ D K) (ρ k F) = Φ k (ψ F) :=
        (AlgHom.congr_fun (Φ_comp_ψ k) F).symm
      rw [map_zero]
      change (IsScalarTower.toAlgHom ℚ D K) (ρ k F) = 0
      rw [h1, ← hF, map_mul, hu, mul_zero]
    have hFJ : F ∈ J k := by
      have := sub_rename_mem_J k F
      rwa [hρ0, sub_zero] at this
    have hψI : ψ F ∈ I k := ψ_mem_I_of_mem_J k hFJ
    rw [← hF] at hψI
    have hsA : algebraMap P A s ≠ 0 :=
      (map_ne_zero_iff (algebraMap P A) (IsFractionRing.injective P A)).mpr hs
    have htA : algebraMap P A t ≠ 0 :=
      (map_ne_zero_iff (algebraMap P A) (IsFractionRing.injective P A)).mpr ht
    have hinv : ((algebraMap P A s)⁻¹ ⊗ₜ[ℚ] (algebraMap P A t)⁻¹) *
        ((algebraMap P A s ⊗ₜ[ℚ] algebraMap P A t) * u) = u := by
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hsA,
        inv_mul_cancel₀ htA]
      change (1 : R) * u = u
      rw [one_mul]
    rw [← hinv]
    exact (I k).mul_mem_left _ hψI

private lemma nontrivial_quot_I (k : ℕ) : Nontrivial (R ⧸ I k) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  intro htop
  have h1 : (1 : R) ∈ I k := by
    rw [htop]
    trivial
  have h0 : Φ k 1 = 0 := (mem_I_iff_Φ_eq_zero k 1).mp h1
  rw [map_one] at h0
  exact one_ne_zero h0

private lemma Φ_z_ne_zero (k : ℕ) : Φ k (z k) ≠ 0 := by
  have heq : Φ k (z k) =
      algebraMap D K (MvPolynomial.X (Sum.inl k) - MvPolynomial.X (Sum.inr k)) := by
    simp [Φ, z, α_algebraMap, β_algebraMap, σ]
  rw [heq]
  intro h0
  have hD : (MvPolynomial.X (Sum.inl k) : D) - MvPolynomial.X (Sum.inr k) = 0 := by
    apply IsFractionRing.injective D K
    simpa using h0
  have heval := congrArg (MvPolynomial.eval (Sum.elim (fun _ : ℕ => (1 : ℚ)) (fun _ : ℕ => 0))) hD
  simp at heval

private lemma I_le_I_succ (k : ℕ) : I k ≤ I (k + 1) := by
  apply Ideal.span_mono
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩

private lemma I_succ_eq (k : ℕ) : I (k + 1) = I k ⊔ Ideal.span {z k} := by
  apply le_antisymm
  · rw [I, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, hlt, rfl⟩)
    · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  · refine sup_le (I_le_I_succ k) ?_
    rw [Ideal.span_le]
    rintro _ rfl
    exact Ideal.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩

private noncomputable def mulZ (k : ℕ) : (R ⧸ I k) →ₗ[R] (R ⧸ I k) :=
  z k • LinearMap.id

private noncomputable def quotProj (k : ℕ) : (R ⧸ I k) →ₗ[R] (R ⧸ I (k + 1)) :=
  Submodule.factor (I_le_I_succ k)

private lemma mulZ_injective (k : ℕ) : Function.Injective (mulZ k) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using Submodule.Quotient.induction_on with | _ u =>
  have hmem : z k * u ∈ I k := by
    change Ideal.Quotient.mk (I k) (z k * u) = 0 at hq
    rwa [Ideal.Quotient.eq_zero_iff_mem] at hq
  have hΦ : Φ k (z k) * Φ k u = 0 := by
    rw [← map_mul]
    exact (mem_I_iff_Φ_eq_zero k (z k * u)).mp hmem
  have hu0 : Φ k u = 0 := (mul_eq_zero.mp hΦ).resolve_left (Φ_z_ne_zero k)
  change Ideal.Quotient.mk (I k) u = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact (mem_I_iff_Φ_eq_zero k u).mpr hu0

private lemma range_mulZ_eq_ker_quotProj (k : ℕ) :
    LinearMap.range (mulZ k) = LinearMap.ker (quotProj k) := by
  ext q
  induction q using Submodule.Quotient.induction_on with | _ u =>
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  change (∃ y, mulZ k y = Ideal.Quotient.mk (I k) u) ↔ Ideal.Quotient.mk (I (k + 1)) u = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, I_succ_eq k, Submodule.mem_sup]
  constructor
  · rintro ⟨q', hq'⟩
    induction q' using Submodule.Quotient.induction_on with | _ r =>
    change Ideal.Quotient.mk (I k) (z k * r) = Ideal.Quotient.mk (I k) u at hq'
    rw [Ideal.Quotient.eq] at hq'
    refine ⟨u - z k * r, (I k).neg_mem_iff.mp (by simpa [neg_sub] using hq'),
      z k * r, Ideal.mem_span_singleton.mpr ⟨r, rfl⟩, by ring⟩
  · rintro ⟨v, hv, w, hw, rfl⟩
    rw [Ideal.mem_span_singleton] at hw
    obtain ⟨r, rfl⟩ := hw
    refine ⟨Ideal.Quotient.mk (I k) r, ?_⟩
    change Ideal.Quotient.mk (I k) (z k * r) = Ideal.Quotient.mk (I k) (v + z k * r)
    rw [Ideal.Quotient.eq]
    have : z k * r - (v + z k * r) = -v := by ring
    rw [this]
    exact (I k).neg_mem hv

private lemma quotProj_comp_mulZ (k : ℕ) : (quotProj k).comp (mulZ k) = 0 := by
  apply LinearMap.ext
  intro q
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  have hmem : mulZ k q ∈ LinearMap.ker (quotProj k) := by
    rw [← range_mulZ_eq_ker_quotProj k]
    exact LinearMap.mem_range_self (mulZ k) q
  exact hmem

private noncomputable abbrev regShortComplex (k : ℕ) : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk (X₁ := N k) (X₂ := N k) (X₃ := N (k + 1))
    (ModuleCat.ofHom (mulZ k)) (ModuleCat.ofHom (quotProj k))
    (ModuleCat.hom_ext (quotProj_comp_mulZ k))

private lemma regShortComplex_shortExact (k : ℕ) : (regShortComplex k).ShortExact := by
  refine ModuleCat.shortComplex_shortExact (regShortComplex k) ?_ (mulZ_injective k)
    (Submodule.factor_surjective (I_le_I_succ k))
  rw [LinearMap.exact_iff]
  exact (range_mulZ_eq_ker_quotProj k).symm

private lemma ext_N_spec (k : ℕ) :
    Nonempty (Ext (N k) (ModuleCat.of R R) k ≃ₗ[R] (R ⧸ I k)) ∧
      ∀ j, k < j → Subsingleton (Ext (N k) (ModuleCat.of R R) j) := by
  induction k with
  | zero =>
    have hI0 : I 0 = ⊥ := by
      simp [I]
    let e0 : (R ⧸ I 0) ≃ₗ[R] R :=
      (Submodule.quotEquivOfEq _ _ hI0).trans (Submodule.quotEquivOfEqBot ⊥ rfl)
    have : Module.Projective R (R ⧸ I 0) :=
      Module.Projective.of_equiv e0.symm
    have : CategoryTheory.Projective (N 0) :=
      ModuleCat.projective_of_categoryTheory_projective (P := N 0)
    constructor
    · let eHom : (N 0 ⟶ ModuleCat.of R R) ≃ₗ[R] ((R ⧸ I 0) →ₗ[R] R) :=
        { toFun := fun f => f.hom
          invFun := fun f => ModuleCat.ofHom f
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let eEnd : ((R ⧸ I 0) →ₗ[R] R) ≃ₗ[R] (R →ₗ[R] R) :=
        LinearEquiv.arrowCongr e0 (LinearEquiv.refl R R)
      let eEval : (R →ₗ[R] R) ≃ₗ[R] R := LinearMap.ringLmapEquivSelf R R R
      exact ⟨(Ext.linearEquiv₀ (R := R)).trans
        (eHom.trans (eEnd.trans (eEval.trans e0.symm)))⟩
    · intro j hj
      cases j with
      | zero => omega
      | succ m => exact Ext.subsingleton_of_projective (N 0) (ModuleCat.of R R) m
  | succ k ih =>
    obtain ⟨⟨φ⟩, hvan⟩ := ih
    have hS : (regShortComplex k).ShortExact := regShortComplex_shortExact k
    have hvan_succ : ∀ j, k + 1 < j → Subsingleton (Ext (N (k + 1)) (ModuleCat.of R R) j) := by
      intro j hj
      cases j with
      | zero => omega
      | succ m =>
        have hkm : k < m := by omega
        have hkm1 : k < m + 1 := by omega
        refine ⟨fun a b => ?_⟩
        suffices ∀ x : Ext (N (k + 1)) (ModuleCat.of R R) (m + 1), x = 0 by
          rw [this a, this b]
        intro x
        have h0 : (Ext.mk₀ (regShortComplex k).g).comp x (zero_add (m + 1)) = 0 :=
          (hvan (m + 1) hkm1).elim _ _
        obtain ⟨x₁, rfl⟩ := Ext.contravariant_sequence_exact₃ hS (ModuleCat.of R R) x h0
          (add_comm 1 m)
        have hx₁ : x₁ = 0 := (hvan m hkm).elim _ _
        rw [hx₁, Ext.comp_zero]
    refine ⟨?_, hvan_succ⟩
    let δ : Ext (N k) (ModuleCat.of R R) k →ₗ[R] Ext (N (k + 1)) (ModuleCat.of R R) (k + 1) :=
      hS.extClass.precompOfLinear R (ModuleCat.of R R) (add_comm 1 k)
    have hδ_surj : Function.Surjective δ := by
      intro x₃
      have h0 : (Ext.mk₀ (regShortComplex k).g).comp x₃ (zero_add (k + 1)) = 0 :=
        (hvan (k + 1) (Nat.lt_succ_self k)).elim _ _
      exact Ext.contravariant_sequence_exact₃ hS (ModuleCat.of R R) x₃ h0 (add_comm 1 k)
    have hf_eq : (regShortComplex k).f = z k • 𝟙 (N k) := by
      apply ModuleCat.hom_ext
      rfl
    have hpre_f : ∀ y : Ext (N k) (ModuleCat.of R R) k,
        (Ext.mk₀ (regShortComplex k).f).comp y (zero_add k) = z k • y := by
      intro y
      have h1 : Ext.mk₀ (z k • 𝟙 (N k)) = z k • Ext.mk₀ (𝟙 (N k)) :=
        Ext.mk₀_smul (z k) (𝟙 (N k))
      rw [hf_eq, h1, Ext.smul_comp (R := R), Ext.mk₀_id_comp]
    have hker_δ : LinearMap.ker δ =
        LinearMap.range (z k • LinearMap.id : Ext (N k) (ModuleCat.of R R) k →ₗ[R] _) := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R R) x
          (add_comm 1 k) hx
        refine ⟨y, ?_⟩
        simpa [hpre_f y] using hy
      · rintro ⟨y, rfl⟩
        change hS.extClass.comp (z k • y) (add_comm 1 k) = 0
        rw [← hpre_f y]
        exact ShortComplex.ShortExact.extClass_comp_assoc hS y
    have hmap_ker : Submodule.map φ.toLinearMap (LinearMap.ker δ) = LinearMap.ker (quotProj k) := by
      rw [hker_δ, ← range_mulZ_eq_ker_quotProj k]
      ext w
      simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨φ y, by simp [mulZ]⟩
      · rintro ⟨v, rfl⟩
        exact ⟨z k • φ.symm v, ⟨φ.symm v, rfl⟩, by simp [mulZ]⟩
    let eQuot : (Ext (N k) (ModuleCat.of R R) k ⧸ LinearMap.ker δ) ≃ₗ[R]
        ((R ⧸ I k) ⧸ LinearMap.ker (quotProj k)) :=
      Submodule.Quotient.equiv (LinearMap.ker δ) (LinearMap.ker (quotProj k)) φ hmap_ker
    exact ⟨(δ.quotKerEquivOfSurjective hδ_surj).symm.trans
      (eQuot.trans ((quotProj k).quotKerEquivOfSurjective
        (Submodule.factor_surjective (I_le_I_succ k))))⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167899.main) := by
  intro hmain
  have hlt : CategoryTheory.injectiveDimension (tensorEnvModule ℚ A A) < ⊤ :=
    hmain ℚ A A injectiveDimension_field_self_lt_top
  rw [injectiveDimension_tensorEnvModule_self, lt_top_iff_ne_top,
    CategoryTheory.injectiveDimension_ne_top_iff] at hlt
  obtain ⟨d, hd⟩ := hlt
  have hsub : Subsingleton (Ext (N (d + 1)) (ModuleCat.of R R) (d + 1)) :=
    HasInjectiveDimensionLT.subsingleton (ModuleCat.of R R) (d + 1) (d + 1) le_rfl (N (d + 1))
  obtain ⟨⟨φ⟩, _⟩ := ext_N_spec (d + 1)
  have hsubN : Subsingleton (R ⧸ I (d + 1)) := φ.symm.injective.subsingleton
  have : Nontrivial (R ⧸ I (d + 1)) := nontrivial_quot_I (d + 1)
  exact not_subsingleton (R ⧸ I (d + 1)) hsubN

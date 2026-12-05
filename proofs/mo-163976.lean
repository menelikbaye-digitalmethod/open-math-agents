import OMAStatements.S_mo_163976
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Spectrum.Prime.RingHom

open CategoryTheory CategoryTheory.Abelian IsLocalRing

namespace OMA.S_mo_163976

noncomputable section

/- Use the idealization of the residue field of the discrete valuation ring `A`. -/
private abbrev A := PowerSeries ℚ
private abbrev K := ResidueField A

local instance : Module Aᵐᵒᵖ K :=
  Module.compHom K
    { toFun := MulOpposite.unop
      map_one' := rfl
      map_mul' := fun a b ↦ mul_comm b.unop a.unop
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

local instance : IsCentralScalar A K := ⟨fun _ _ ↦ rfl⟩
private abbrev R := TrivSqZeroExt A K

private abbrev projection : R →+* A := (TrivSqZeroExt.fstHom A A K).toRingHom

private theorem projection_surjective : Function.Surjective projection :=
  fun a ↦ ⟨TrivSqZeroExt.inl a, rfl⟩

local instance : IsLocalHom projection :=
  ⟨fun _ h ↦ TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h⟩

local instance : IsLocalRing R := projection.domain_isLocalRing

private theorem noetherian : IsNoetherianRing R := by
  let f : A × K →ₗ[A] R :=
    (TrivSqZeroExt.inlAlgHom A A K).toLinearMap.coprod (TrivSqZeroExt.inrHom A K)
  let : Module.Finite A R := Module.Finite.of_surjective f
    (fun r ↦ ⟨(r.fst, r.snd), TrivSqZeroExt.inl_fst_add_inr_snd_eq r⟩)
  exact IsNoetherianRing.of_finite A R

private theorem dimension : ringKrullDim R = 1 := by
  have hz : PrimeSpectrum.zeroLocus (RingHom.ker projection : Set R) = Set.univ := by
    rw [PrimeSpectrum.zeroLocus_eq_univ_iff]
    intro r hr
    change r ∈ TrivSqZeroExt.kerIdeal A K at hr
    change r ∈ nilradical R
    rw [mem_nilradical]
    refine ⟨2, ?_⟩
    have he := (TrivSqZeroExt.mem_kerIdeal_iff_inr A K r).mp hr
    rw [pow_two, he, TrivSqZeroExt.inr_mul_inr]
  let e : PrimeSpectrum A ≃o PrimeSpectrum R :=
    (Ideal.primeSpectrumOrderIsoZeroLocusOfSurj projection projection_surjective rfl).trans
      ((OrderIso.setCongr _ _ hz).trans OrderIso.Set.univ)
  exact (Order.krullDim_eq_of_orderIso e).symm.trans
    (IsDiscreteValuationRing.ringKrullDim_eq_one A)

local instance : Algebra R A := TrivSqZeroExt.algebraBase A K

private abbrev M := ModuleCat.of R A
private abbrev k := ResidueField R
private abbrev kObj := ModuleCat.of R k
private abbrev t : R := TrivSqZeroExt.inl (PowerSeries.X : A)

private theorem moduleFinite : Module.Finite R M :=
  Module.Finite.of_surjective (Algebra.linearMap R A) projection_surjective

private theorem residue_inr (b : K) : residue R (TrivSqZeroExt.inr b) = 0 := by
  rw [residue_eq_zero_iff]
  change ¬ IsUnit (TrivSqZeroExt.inr b : R)
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_inr]
  exact not_isUnit_zero

private theorem residue_fst (r : R) :
    residue R (TrivSqZeroExt.inl r.fst) = residue R r := by
  conv_rhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq r, map_add, residue_inr, add_zero]

private theorem residue_inl_eq_zero (a : A) :
    residue R (TrivSqZeroExt.inl a) = 0 ↔ (PowerSeries.X : A) ∣ a := by
  rw [residue_eq_zero_iff, ← maximalIdeal_comap projection, Ideal.mem_comap]
  change a ∈ maximalIdeal A ↔ (PowerSeries.X : A) ∣ a
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton]

private abbrev mulT : A →ₗ[R] A := LinearMap.lsmul R A t

private def reduce : A →ₗ[R] k where
  toFun a := residue R (TrivSqZeroExt.inl a)
  map_add' a b := map_add ((residue R).comp (TrivSqZeroExt.inlHom A K)) a b
  map_smul' r a := by
    change residue R (TrivSqZeroExt.inl (r.fst * a)) =
      residue R r * residue R (TrivSqZeroExt.inl a)
    rw [← residue_fst r]
    exact map_mul ((residue R).comp (TrivSqZeroExt.inlHom A K)) r.fst a

private theorem exact_mulT_reduce : Function.Exact mulT reduce := by
  intro a
  change residue R (TrivSqZeroExt.inl a) = 0 ↔ ∃ b : A, PowerSeries.X * b = a
  rw [residue_inl_eq_zero]
  exact exists_congr fun b ↦ eq_comm

private abbrev sequence : ShortComplex (ModuleCat R) :=
  ModuleCat.shortComplexOfCompEqZero mulT reduce <|
    LinearMap.ext fun b ↦ (exact_mulT_reduce (mulT b)).mpr ⟨b, rfl⟩

private theorem sequence_exact : sequence.ShortExact := by
  apply ModuleCat.shortComplex_shortExact sequence exact_mulT_reduce
  · intro a b h
    change PowerSeries.X * a = PowerSeries.X * b at h
    exact mul_left_cancel₀ PowerSeries.X_ne_zero h
  · intro b
    obtain ⟨r, rfl⟩ := residue_surjective b
    exact ⟨r.fst, residue_fst r⟩

private theorem t_smul_residue (a : k) : t • a = 0 := by
  change residue R t * a = 0
  rw [(residue_inl_eq_zero PowerSeries.X).mpr (dvd_refl _), zero_mul]

private theorem ext_mulT {n : ℕ} (x : Ext kObj M n) :
    x.comp (Ext.mk₀ sequence.f) (add_zero n) = 0 := by
  rw [show sequence.f = t • 𝟙 M from ModuleCat.lsmul_eq_smul_id M t, Ext.mk₀_smul,
    Ext.comp_smul, Ext.comp_mk₀_id]
  have ht : t • 𝟙 kObj = 0 := by
    apply ModuleCat.hom_ext
    ext a
    exact t_smul_residue a
  calc
    t • x = (t • Ext.mk₀ (𝟙 kObj)).comp x (zero_add n) := by simp
    _ = 0 := by rw [← Ext.mk₀_smul, ht, Ext.mk₀_zero, Ext.zero_comp]

private theorem ext_zero_subsingleton : Subsingleton (Ext kObj M 0) := by
  let := sequence_exact.mono_f
  apply subsingleton_of_forall_eq (0 : Ext kObj M 0)
  intro x
  apply Ext.postcomp_mk₀_injective_of_mono kObj sequence.f
  change _ = (0 : Ext kObj M 0).comp (Ext.mk₀ sequence.f) (add_zero 0)
  rw [Ext.zero_comp]
  exact ext_mulT x

/- The connecting map is an isomorphism because the adjacent maps vanish. -/
private def connectingEquiv : Ext kObj kObj 0 ≃ₗ[R] Ext kObj M 1 := by
  let δ := sequence_exact.extClass.postcompOfLinear R kObj (zero_add 1)
  refine LinearEquiv.ofBijective δ ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero δ).mpr
    intro x hx
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ kObj sequence_exact
      x (zero_add 1) hx
    have := ext_zero_subsingleton
    rw [Subsingleton.elim y 0, Ext.zero_comp] at hy
    exact hy.symm
  · intro x
    exact Ext.covariant_sequence_exact₁ kObj sequence_exact x (ext_mulT x) (zero_add 1)

private def residueEndEquiv : (k →ₗ[R] k) ≃ₗ[R] k := by
  let ev : (k →ₗ[R] k) →ₗ[R] k :=
    { toFun := fun f ↦ f 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective ev ⟨?_, ?_⟩
  · intro f g h
    have h1 : f 1 = g 1 := h
    ext a
    obtain ⟨r, rfl⟩ := residue_surjective a
    have hsmul : residue R r = r • (1 : k) := by
      change residue R r = residue R r * 1
      exact (mul_one _).symm
    rw [hsmul, map_smul, map_smul, h1]
  · intro a
    refine ⟨{ toFun := fun b ↦ b * a
              map_add' := fun _ _ ↦ add_mul _ _ _
              map_smul' := fun r b ↦ mul_assoc (residue R r) b a }, one_mul a⟩

private def ext_one_equiv : Ext kObj M 1 ≃ₗ[R] k :=
  connectingEquiv.symm.trans
    ((Ext.linearEquiv₀ (R := R)).trans (ModuleCat.homLinearEquiv.trans residueEndEquiv))

/- The square-zero summand gives a nonzero map from the residue field to the ring. -/
private theorem ring_ext_zero_nontrivial : Nontrivial (Ext kObj (ModuleCat.of R R) 0) := by
  let socle : R := TrivSqZeroExt.inr (1 : K)
  let f := LinearMap.toSpanSingleton R R socle
  have hkill : (maximalIdeal R : Submodule R R) ≤ LinearMap.ker f := by
    intro r hr
    have hrA : r.fst ∈ maximalIdeal A := by
      rwa [← maximalIdeal_comap projection] at hr
    have hrK : residue A r.fst = 0 := (residue_eq_zero_iff r.fst).mpr hrA
    change r * socle = 0
    ext
    · simp [socle]
    · change r.fst • (1 : K) + (MulOpposite.op (0 : A)) • r.snd = 0
      rw [MulOpposite.op_zero, zero_smul, add_zero]
      change residue A r.fst * 1 = 0
      rw [hrK, zero_mul]
  let g : k →ₗ[R] R := (maximalIdeal R : Submodule R R).liftQ f hkill
  have hg : (ModuleCat.ofHom g : kObj ⟶ ModuleCat.of R R) ≠ 0 := by
    intro h
    have hs : socle = 0 := by
      have he := congrArg (fun m : kObj ⟶ ModuleCat.of R R ↦ m (residue R 1)) h
      change (1 : R) • socle = 0 at he
      simpa using he
    exact one_ne_zero (congrArg TrivSqZeroExt.snd hs)
  exact ⟨⟨(Ext.linearEquiv₀ (R := R)).symm (ModuleCat.ofHom g), 0, fun h ↦
    hg ((Ext.linearEquiv₀ (R := R)).symm.injective (h.trans (map_zero _).symm))⟩⟩

private theorem existsExample : type_of% @main := by
  refine ⟨R, inferInstance, inferInstance, noetherian, 1, ?_, ?_, M, moduleFinite, ?_,
    ⟨ext_one_equiv⟩⟩
  · simpa only [Nat.cast_one] using dimension
  · intro h
    obtain ⟨⟨a, b, hab⟩⟩ := ring_ext_zero_nontrivial
    exact hab ((h.1 0 Nat.zero_lt_one).elim a b)
  · refine ⟨?_, ext_one_equiv.symm.injective.nontrivial⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ext_zero_subsingleton

end

end OMA.S_mo_163976

theorem OMA.solution : type_of% @OMA.S_mo_163976.main :=
  OMA.S_mo_163976.existsExample

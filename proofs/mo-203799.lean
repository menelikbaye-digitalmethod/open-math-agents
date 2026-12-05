import OMAStatements.S_mo_203799
import Mathlib

open scoped TensorProduct

namespace OMA.P203799


theorem exists_eval (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] (u : B) (hu : u ≠ 0) :
    ∃ φ : B →ₐ[k] k, φ u ≠ 0 := by
  let Bu := Localization.Away u
  have : IsDomain Bu := IsLocalization.isDomain_localization (M := Submonoid.powers u)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hu)
  have : Algebra.FiniteType k Bu := by
    have : Algebra.FiniteType B Bu := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers u) Bu
    exact Algebra.FiniteType.trans (S := B) inferInstance this
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Bu
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType k (Bu ⧸ m) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  have : Module.Finite k (Bu ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Bu ⧸ m)
  let e : k ≃ₐ[k] Bu ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k _) hb
  let ψ : B →ₐ[k] Bu ⧸ m := (Ideal.Quotient.mkₐ k m).comp (IsScalarTower.toAlgHom k B Bu)
  refine ⟨e.symm.toAlgHom.comp ψ, ?_⟩
  have hunit : IsUnit (ψ u) := (IsLocalization.Away.algebraMap_isUnit u).map (Ideal.Quotient.mk m)
  intro h0
  exact hunit.ne_zero (by simpa using h0)

theorem tensor_domain (k B E : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] [CommRing E] [IsDomain E] [Algebra k E] :
    IsDomain (E ⊗[k] B) := by
  have hnt : Nontrivial (E ⊗[k] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k E B
      (algebraMap k E).injective (algebraMap k B).injective
  have hnz : NoZeroDivisors (E ⊗[k] B) := by
    constructor
    intro t s hts
    by_contra hcon
    push_neg at hcon
    obtain ⟨ht, hs⟩ := hcon
    let bE := Module.Free.chooseBasis k E
    let Φ := TensorProduct.equivFinsuppOfBasisLeft (N := B) bE
    obtain ⟨i, hi⟩ : ∃ i, Φ t i ≠ 0 := by
      by_contra h
      push_neg at h
      apply ht
      apply Φ.injective
      ext j
      simpa using h j
    obtain ⟨j, hj⟩ : ∃ j, Φ s j ≠ 0 := by
      by_contra h
      push_neg at h
      apply hs
      apply Φ.injective
      ext l
      simpa using h l
    obtain ⟨φ, hφ⟩ := exists_eval k B (Φ t i * Φ s j) (mul_ne_zero hi hj)
    have h1 : φ (Φ t i) ≠ 0 := fun h => hφ (by rw [map_mul, h, zero_mul])
    have h2 : φ (Φ s j) ≠ 0 := fun h => hφ (by rw [map_mul, h, mul_zero])
    let Pm : E ⊗[k] B →ₐ[k] E :=
      (Algebra.TensorProduct.rid k k E).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k E) φ)
    have key : ∀ (r : E ⊗[k] B) (l : _), bE.repr (Pm r) l = φ (Φ r l) := by
      intro r l
      induction r using TensorProduct.induction_on with
      | zero => simp
      | tmul e b =>
        simp [Pm, Φ]
        ring
      | add x y hx hy => simp [hx, hy]
    have a1 : Pm t ≠ 0 := fun h => h1 (by rw [← key]; simp [h])
    have a2 : Pm s ≠ 0 := fun h => h2 (by rw [← key]; simp [h])
    exact mul_ne_zero a1 a2 (by rw [← map_mul, hts, map_zero])
  exact NoZeroDivisors.to_isDomain _



theorem key (K R M : Type) [Field K] [CommRing R] [IsDomain R] [Field M] [Algebra K R]
    [Algebra R M] [IsFractionRing R M] [Algebra K M] [IsScalarTower K R M]
    (x : M) (hx : IsIntegral K x)
    (hD : IsDomain (R ⊗[K] (Algebra.adjoin K {x}))) : x ∈ Set.range (algebraMap K M) := by
  by_contra hxK
  let E := Algebra.adjoin K {x}
  have hfin : Module.Finite K E := Algebra.finite_adjoin_simple_of_isIntegral hx
  let xE : E := ⟨x, Algebra.self_mem_adjoin_singleton K x⟩
  let μ : R ⊗[K] E →ₐ[K] M :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom K R M) E.val (fun _ _ => Commute.all _ _)
  have hμ : ∀ (r : R) (e : E), μ (r ⊗ₜ e) = algebraMap R M r * (e : M) := by
    intro r e
    simp [μ]
  have hinj : Function.Injective μ := by
    have hint : Algebra.IsIntegral R (R ⊗[K] E) := Algebra.IsIntegral.of_finite R _
    have hker : RingHom.ker (μ : R ⊗[K] E →+* M) = ⊥ := by
      apply Ideal.eq_bot_of_comap_eq_bot (R := R)
      rw [eq_bot_iff]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker] at hr
      have h1 : algebraMap R (R ⊗[K] E) r = r ⊗ₜ[K] (1 : E) := by
        simp [Algebra.TensorProduct.algebraMap_apply']
      have h2 : μ (r ⊗ₜ[K] (1 : E)) = algebraMap R M r := by
        rw [hμ]; simp
      have h3 : algebraMap R M r = 0 := by
        rw [← h2, ← h1]; exact hr
      have : r = 0 := (IsFractionRing.injective R M) (by rw [h3, map_zero])
      simp [this]
    exact (RingHom.injective_iff_ker_eq_bot (μ : R ⊗[K] E →+* M)).2 hker
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have heq : (b : R) ⊗ₜ[K] xE = a ⊗ₜ[K] (1 : E) := by
    apply hinj
    rw [hμ, hμ]
    simp only [xE, map_one, Subalgebra.coe_one, mul_one]
    rw [mul_comm]; exact hab
  have hx' : xE ∉ Submodule.span K {(1 : E)} := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    apply hxK
    refine ⟨c, ?_⟩
    have := congrArg (fun e : E => (e : M)) hc
    simpa [Algebra.smul_def] using this
  obtain ⟨f, hf, hf1⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx' inferInstance
  have hf1' : f 1 = 0 := by
    have : f 1 ∈ (Submodule.span K {(1 : E)}).map f := Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
    rw [hf1] at this
    simpa using this
  have := congrArg (fun t => TensorProduct.rid K R (LinearMap.lTensor R f t)) heq
  simp [hf1'] at this
  exact hf this

end OMA.P203799

theorem OMA.solution : type_of% @OMA.S_mo_203799.main := by
  intro k _ _ _ B _ _ _ _ A _ K _ _ _ _ _ L _ _ _ _ _ _
  have hdom : IsDomain (K ⊗[k] B) := OMA.P203799.tensor_domain k B K
  refine ⟨hdom, ?_⟩
  intro M _ _ _ _ _ z hz
  refine OMA.P203799.key K (K ⊗[k] B) M z hz.isIntegral ?_
  letI : Algebra k (Algebra.adjoin K {z}) :=
    ((algebraMap K (Algebra.adjoin K {z})).comp (algebraMap k K)).toAlgebra
  haveI : IsScalarTower k K (Algebra.adjoin K {z}) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsDomain ((Algebra.adjoin K {z}) ⊗[k] B) :=
    OMA.P203799.tensor_domain k B (Algebra.adjoin K {z})
  have e1 : (Algebra.adjoin K {z}) ⊗[K] (K ⊗[k] B) ≃ₐ[K] (Algebra.adjoin K {z}) ⊗[k] B :=
    Algebra.TensorProduct.cancelBaseChange k K K (Algebra.adjoin K {z}) B
  have e2 : (K ⊗[k] B) ⊗[K] (Algebra.adjoin K {z}) ≃ₐ[K] (Algebra.adjoin K {z}) ⊗[K] (K ⊗[k] B) :=
    Algebra.TensorProduct.comm K _ _
  exact (e2.trans e1).toMulEquiv.isDomain

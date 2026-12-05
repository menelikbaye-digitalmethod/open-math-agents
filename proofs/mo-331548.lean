import OMAStatements.S_mo_331548

open Algebra Polynomial
open scoped TensorProduct

namespace OMA.P_mo_331548

/-- A standard étale chart `B_s` has fibers of dimension at most the degree of its monic
polynomial. -/
theorem chartBound {A B K : Type*} [CommRing A] [CommRing B] [Field K]
    [Algebra A B] [Algebra A K] (s : B)
    (P : StandardEtalePresentation A (Localization.Away s)) :
    Module.finrank K (Localization.Away ((1 : K) ⊗ₜ[A] s)) ≤ P.f.natDegree := by
  let Q : StandardEtalePresentation K (K ⊗[A] Localization.Away s) := P.baseChange
  let pb := AdjoinRoot.powerBasis Q.monic_f.ne_zero
  let : Module.Finite K (AdjoinRoot Q.f) := Module.Finite.of_basis pb.basis
  let : IsArtinianRing (AdjoinRoot Q.f) := IsArtinianRing.of_finite K _
  let e := Q.equivRing.trans Q.P.equivAwayAdjoinRoot
  let a := AdjoinRoot.mk Q.f Q.g
  let m : AdjoinRoot Q.f →ₗ[K] Localization.Away a :=
    (IsScalarTower.toAlgHom K (AdjoinRoot Q.f) (Localization.Away a)).toLinearMap
  have hm : Function.Surjective m :=
    IsArtinianRing.localization_surjective (.powers a) _
  calc
    _ = Module.finrank K (K ⊗[A] Localization.Away s) :=
      (IsLocalization.Away.tensorProductEquivTMulRight A K s _).symm.toLinearEquiv.finrank_eq
    _ = Module.finrank K (Localization.Away a) := e.toLinearEquiv.finrank_eq
    _ ≤ Module.finrank K (AdjoinRoot Q.f) :=
      LinearMap.finrank_le_finrank_of_surjective hm
    _ = Q.f.natDegree := (AdjoinRoot.powerBasis Q.monic_f.ne_zero).finrank
    _ = P.f.natDegree := P.monic_f.natDegree_map (algebraMap A K)

/-- A ring embeds into the product of its localizations at a family generating the unit
ideal. -/
theorem localizationFamilyInjective {C : Type*} [CommRing C]
    {ι : Type*} (x : ι → C) (hx : Ideal.span (Set.range x) = ⊤) :
    Function.Injective (fun a (i : ι) ↦ algebraMap C (Localization.Away (x i)) a) := by
  intro a b hab
  apply sub_eq_zero.mp
  change a - b ∈ (⊥ : Submodule C C)
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hx
  rintro ⟨_, i, rfl⟩
  have hmap : algebraMap C (Localization.Away (x i)) (a - b) = 0 := by
    rw [map_sub, show algebraMap C _ a = algebraMap C _ b from congrFun hab i, sub_self]
  obtain ⟨⟨m, n, rfl⟩, hn⟩ :=
    (IsLocalization.map_eq_zero_iff (.powers (x i)) _ _).mp hmap
  exact ⟨n, hn⟩

/-- Uniform bound on the fiber dimensions of an étale algebra. -/
theorem bound {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] :
    ∃ N : ℕ, ∀ p : PrimeSpectrum A,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber B) ≤ N := by
  classical
  let good : Set B := {s | Algebra.IsStandardEtale A (Localization.Away s)}
  have hgood : Ideal.span good = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, hi⟩ := Ideal.exists_le_maximal _ hn
    let : m.IsPrime := hm.isPrime
    obtain ⟨s, hs, ht⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) m
    exact hs (hi (Ideal.subset_span (s := good) ht))
  obtain ⟨ss, hss, hspan⟩ := (Ideal.span_eq_top_iff_finite good).mp hgood
  let P (s : ss) : StandardEtalePresentation A (Localization.Away s.1) :=
    (hss s.2).nonempty_standardEtalePresentation.some
  refine ⟨∑ s : ss, (P s).f.natDegree, fun p ↦ ?_⟩
  let K := p.asIdeal.ResidueField
  let C := p.asIdeal.Fiber B
  let x (s : ss) : C := (1 : K) ⊗ₜ[A] (s : B)
  have hx : Ideal.span (Set.range x) = ⊤ := by
    have hmap := congrArg (Ideal.map
      (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := B)).toRingHom) hspan
    rw [Ideal.map_span, Ideal.map_top] at hmap
    convert hmap using 2
    ext t
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, s.2, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
  let L (s : ss) := Localization.Away (x s)
  let map (s : ss) : C →ₗ[K] L s := (IsScalarTower.toAlgHom K C (L s)).toLinearMap
  have hmap : Function.Injective (LinearMap.pi map) := localizationFamilyInjective x hx
  let : IsArtinianRing C := IsArtinianRing.of_finite K C
  let (s : ss) : Module.Finite K (L s) :=
    Module.Finite.of_surjective (map s)
      (IsArtinianRing.localization_surjective (.powers (x s)) _)
  calc
    _ ≤ Module.finrank K ((s : ss) → L s) :=
      LinearMap.finrank_le_finrank_of_injective hmap
    _ = ∑ s : ss, Module.finrank K (L s) := Module.finrank_pi_fintype K
    _ ≤ _ := Finset.sum_le_sum fun s _ ↦ chartBound s.1 (P s)

end OMA.P_mo_331548

theorem OMA.solution : type_of% @OMA.S_mo_331548.main := by
  intro A B _ _ f hf
  let : Algebra A B := f.toAlgebra
  have : Algebra.Etale A B := hf.toAlgebra
  obtain ⟨n, hn⟩ := OMA.P_mo_331548.bound (A := A) (B := B)
  have hle : ∀ p : PrimeSpectrum A,
      Module.rank p.asIdeal.ResidueField (p.asIdeal.Fiber B) ≤ (n : Cardinal) := by
    intro p
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hn p
  refine ⟨⟨(n : Cardinal), ?_⟩, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact hle p
  · exact lt_of_le_of_lt (ciSup_le' hle) (Cardinal.natCast_lt_aleph0 (n := n))

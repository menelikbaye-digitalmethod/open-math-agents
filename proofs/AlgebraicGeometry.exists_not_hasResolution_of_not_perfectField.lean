import FormalConjectures.Wikipedia.ResolutionOfSingularities
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Algebra.Polynomial.Taylor

open AlgebraicGeometry CategoryTheory Polynomial AdjoinRoot Ideal

theorem OMA.solution : type_of% @AlgebraicGeometry.exists_not_hasResolution_of_not_perfectField := by
  intro k _ hk
  obtain ⟨p, hp, hd⟩ : ∃ p : k[X], Irreducible p ∧ p.derivative = 0 := by
    by_contra! h; exact hk ⟨fun {p} hp => (separable_iff_derivative_ne_zero hp).2 (h p hp)⟩
  let : Fact (Irreducible p) := ⟨hp⟩
  let L := AdjoinRoot p
  let S := Spec (CommRingCat.of L)
  let s : S ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  refine ⟨S, s, inferInstance, (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance), inferInstance, inferInstance, ?_,
    fun ⟨Y, f, _, _, _, g, hg⟩ => ?_⟩
  · change topologicalKrullDim (PrimeSpectrum L) = 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  · have : Subsingleton S := inferInstanceAs (Subsingleton (PrimeSpectrum L))
    have : IsIso g.target.ι := by
      rw [TopologicalSpace.Opens.ext g.dense_target.nonempty.eq_univ (V := ⊤), ← Scheme.topIso_hom]
      infer_instance
    have : Smooth (g.iso.hom ≫ g.target.ι ≫ s) := by
      rw [← Category.assoc, show (g.iso.hom ≫ g.target.ι) = (g.source.ι ≫ f) by
        simpa only [Scheme.PartialIso.IsOver, Category.comp_id] using hg, Category.assoc]
      infer_instance
    have : Algebra.Smooth k L := RingHom.smooth_algebraMap.1 <|
      (HasRingHomProperty.Spec_iff (P := @Smooth)).1 <| by
        simpa only [Iso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc] using
          (inferInstance : Smooth (inv g.target.ι ≫ g.iso.inv ≫ g.iso.hom ≫ g.target.ι ≫ s))
    let π := mkₐ p
    let J := RingHom.ker π.toRingHom
    let q : k[X] →ₐ[k] k[X] ⧸ J ^ 2 := Ideal.Quotient.mkₐ k _
    obtain ⟨σ, hσ⟩ := (Algebra.FormallySmooth.iff_split_surjection π mk_surjective).1
      (inferInstance : Algebra.FormallySmooth k L)
    let x := q X
    let e := σ (root p) - x
    have he2 : e ^ 2 = 0 := by
      simpa only [AlgHom.ker_kerSquareLift, cotangentIdeal_square, mem_bot] using
        pow_mem_pow (show e ∈ RingHom.ker π.kerSquareLift.toRingHom by
          change π.kerSquareLift (σ (root p) - q X) = 0
          rw [map_sub, sub_eq_zero]
          exact (DFunLike.congr_fun hσ (root p)).trans (π.kerSquareLift_mk X).symm) 2
    have hroot : aeval (x + e) p = 0 := by
      rw [show x + e = σ (root p) from add_sub_cancel _ _]; exact aeval_algHom_eq_zero p σ
    rw [aeval_add_of_sq_eq_zero p x e he2, hd, map_zero, zero_mul, add_zero,
      show aeval x = q from algHom_ext (by simp [x])] at hroot
    have hm := Ideal.Quotient.eq_zero_iff_mem.1 hroot
    rw [show J = span {p} from Ideal.ext fun _ => (mk_eq_zero (f := p)).trans mem_span_singleton.symm,
      span_singleton_pow] at hm
    have := (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).1
      (by simpa using mem_span_singleton.1 hm : p ^ 2 ∣ p ^ 1)
    omega

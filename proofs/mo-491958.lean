import OMAStatements.S_mo_491958
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.ULift
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Spectrum.Prime.RingHom

noncomputable section

namespace OMA.S_mo_491958

universe w

open TrivSqZeroExt

private abbrev K := ZMod 2
private abbrev A := PowerSeries K

private instance : Algebra A K := (PowerSeries.constantCoeff (R := K)).toAlgebra

private instance : Module Aᵐᵒᵖ K :=
  Module.compHom K (RingEquiv.toOpposite A).symm.toRingHom

private instance : IsCentralScalar A K := ⟨fun _ _ => rfl⟩

private abbrev R := TrivSqZeroExt A K

private abbrev projection : R →+* A := (fstHom A A K).toRingHom

private instance : IsLocalHom projection :=
  ⟨fun _ h => isUnit_iff_isUnit_fst.mpr h⟩

private instance : IsLocalRing R := projection.domain_isLocalRing

private instance : IsNoetherianRing R := by
  have : Module.Finite A R := inferInstanceAs (Module.Finite A (A × K))
  exact IsNoetherianRing.of_finite A R

private lemma square_inr (m : K) : (inr m : R) ^ 2 = 0 := by
  rw [pow_two, inr_mul_inr A]

private lemma dim_counterexample : ringKrullDim R = 1 := by
  rw [← IsDiscreteValuationRing.ringKrullDim_eq_one A]
  apply le_antisymm
  · let f := PrimeSpectrum.comap (inlHom A K)
    apply Order.krullDim_le_of_strictMono f
    apply Monotone.strictMono_of_injective (fun _ _ h => Ideal.comap_mono h)
    intro P Q hpq
    have mem_inr (p : PrimeSpectrum R) (m : K) : inr m ∈ p.asIdeal :=
      p.isPrime.mem_of_pow_mem 2 (square_inr m ▸ p.asIdeal.zero_mem)
    apply PrimeSpectrum.ext
    ext z
    rw [← inl_fst_add_inr_snd_eq z]
    have hinl (p : PrimeSpectrum R) : inl z.fst + inr z.snd ∈ p.asIdeal ↔
        inl z.fst ∈ p.asIdeal := by
      exact p.asIdeal.add_mem_iff_left (mem_inr p z.snd)
    rw [hinl P, hinl Q]
    change z.fst ∈ (f P).asIdeal ↔ z.fst ∈ (f Q).asIdeal
    change (f P).asIdeal = (f Q).asIdeal at hpq
    rw [hpq]
  · exact ringKrullDim_le_of_surjective projection fst_surjective

private abbrev parameter : R := inl (PowerSeries.X : A)

private lemma parameter_radical :
    (Ideal.ofList [parameter]).radical = IsLocalRing.maximalIdeal R := by
  have hm : IsLocalRing.maximalIdeal R = (Ideal.span {PowerSeries.X} : Ideal A).comap projection := by
    rw [← PowerSeries.maximalIdeal_eq_span_X, IsLocalRing.maximalIdeal_comap]
  rw [Ideal.ofList_singleton]
  apply le_antisymm
  · apply (IsLocalRing.maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr
    apply Ideal.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    rw [hm]
    exact Ideal.subset_span (Set.mem_singleton _)
  · intro z hz
    have hfst : z.fst ∈ (Ideal.span {PowerSeries.X} : Ideal A) := by
      rw [hm, Ideal.mem_comap] at hz
      exact hz
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hfst
    rw [← inl_fst_add_inr_snd_eq z, hb]
    apply Ideal.add_mem
    · apply Ideal.le_radical
      apply Ideal.mem_span_singleton.mpr
      exact ⟨inl b, (inlHom A K).map_mul PowerSeries.X b⟩
    · exact Ideal.mem_radical_iff.mpr ⟨2, square_inr z.snd ▸ Ideal.zero_mem _⟩

private instance : IsLocalRing (ULift.{w} R) :=
  (ULift.ringEquiv : ULift.{w} R ≃+* R).symm.isLocalRing

private instance : IsNoetherianRing (ULift.{w} R) :=
  isNoetherianRing_of_ringEquiv R (ULift.ringEquiv : ULift.{w} R ≃+* R).symm

private lemma lifted_dim : ringKrullDim (ULift.{w} R) = 1 :=
  ULift.ringEquiv.ringKrullDim.trans dim_counterexample

private lemma lifted_parameter_radical :
    (Ideal.ofList [(ULift.up parameter : ULift.{w} R)]).radical =
      IsLocalRing.maximalIdeal (ULift.{w} R) := by
  let e : R ≃+* ULift.{w} R := ULift.ringEquiv.symm
  have hk : RingHom.ker e.toRingHom ≤ Ideal.ofList [parameter] := by
    rw [(RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective]
    exact bot_le
  rw [show [(ULift.up parameter : ULift.{w} R)] = [parameter].map e.toRingHom from rfl,
    ← Ideal.map_ofList, ← Ideal.map_radical_of_surjective e.surjective hk, parameter_radical]
  exact IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective

private lemma regular_parameter_forces_noninjective
    {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    {a b : B} (hb : b ≠ 0) (hab : a * b = 0) (ha : IsSMulRegular S a) :
    ¬ Function.Injective (algebraMap B S) := by
  intro hinj
  apply hb
  apply hinj
  rw [map_zero]
  apply ha.right_eq_zero_of_smul
  rw [Algebra.smul_def, ← map_mul, hab, map_zero]

end OMA.S_mo_491958

open OMA.S_mo_491958

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491958.main) := by
  intro h
  obtain ⟨S, _, _, hinj, _, hregular, _, _⟩ := h (ULift R)
  have hreg := hregular [ULift.up parameter] (by simp [lifted_dim]) lifted_parameter_radical
  have ha := ((RingTheory.Sequence.isWeaklyRegular_cons_iff S (ULift.up parameter) []).mp
    hreg.toIsWeaklyRegular).1
  let y : R := TrivSqZeroExt.inr 1
  have hy : y ≠ 0 := by
    intro hy
    exact one_ne_zero (congrArg TrivSqZeroExt.snd hy)
  have hxy : parameter * y = 0 := by
    rw [TrivSqZeroExt.inl_mul_inr]
    change TrivSqZeroExt.inr (PowerSeries.constantCoeff (R := K) PowerSeries.X * 1) = 0
    rw [PowerSeries.constantCoeff_X, zero_mul, TrivSqZeroExt.inr_zero]
  exact regular_parameter_forces_noninjective (b := ULift.up y)
    (fun hzero => hy (congrArg ULift.down hzero)) (congrArg ULift.up hxy) ha hinj

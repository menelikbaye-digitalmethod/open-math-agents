import OMAStatements.S_mo_261840
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Ideal.MonicSpan
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Ideal.Finsupp

/-! ## Polynomial subrings and the free-to-Cohen–Macaulay implication -/

section

open Ideal RingTheory.Sequence
open scoped Pointwise Polynomial

namespace OMA.S_mo_261840

private def MaximalSequences (R : Type*) [CommRing R] (n : ℕ) : Prop :=
  ∀ (m : Ideal R) [m.IsMaximal], ∃ s : List R,
    s.length = n ∧ Ideal.ofList s = m ∧ IsWeaklyRegular R s

private theorem intMaximalSequences : MaximalSequences ℤ 1 := by
  intro m hm
  let x := Submodule.IsPrincipal.generator m
  have hsp : Ideal.span {x} = m := Ideal.span_singleton_generator m
  have hx : x ≠ 0 := by
    intro hx
    have hb : m = ⊥ := by simpa [hx] using hsp.symm
    exact (Ideal.bot_lt_of_maximal m Int.not_isField).ne hb.symm
  refine ⟨[x], rfl, (Ideal.ofList_singleton x).trans hsp, ?_⟩
  exact (isWeaklyRegular_singleton_iff ℤ x).mpr
    (isSMulRegular_iff_right_eq_zero_of_smul.mpr (fun y hy ↦ (mul_eq_zero.mp hy).resolve_left hx))

private theorem maximalSequencesEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {n : ℕ} (h : MaximalSequences R n) : MaximalSequences S n := by
  intro m hm
  let : (m.comap e.toRingHom).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ e.surjective
  obtain ⟨s, hs, hsm, hreg⟩ := h (m.comap e.toRingHom)
  refine ⟨s.map e, by simpa, ?_, ?_⟩
  · change Ideal.ofList (s.map e.toRingHom) = m
    rw [← Ideal.map_ofList e.toRingHom, hsm, Ideal.map_comap_of_surjective e.toRingHom e.surjective]
  · exact (e.toAddEquiv.isWeaklyRegular_congr
      (List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr (fun x _ y ↦ map_mul e x y)))).mp hreg

private theorem maximalSequencesPolynomial {R : Type*} [CommRing R] [IsJacobsonRing R]
    {n : ℕ} (h : MaximalSequences R n) : MaximalSequences R[X] (n + 1) := by
  intro m hm
  let q := m.comap (Polynomial.C : R →+* R[X])
  let : q.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing m
  obtain ⟨s, hs, hsq, hreg⟩ := h q
  have hne : m ≠ q.map Polynomial.C := by
    intro he
    have hf : IsField ((R ⧸ q)[X]) := by
      have : (q.map (Polynomial.C : R →+* R[X])).IsMaximal := he ▸ hm
      exact (Ideal.polynomialQuotientEquivQuotientPolynomial q).isField
        (Ideal.Quotient.field (q.map (Polynomial.C : R →+* R[X]))).toIsField
    exact Polynomial.not_isField _ hf
  obtain ⟨f, hfm, hf⟩ := Polynomial.exists_monic_span_sup_map_eq R m inferInstance hne
  let t := s.map (Polynomial.C : R →+* R[X])
  have ht : Ideal.ofList t = q.map (Polynomial.C : R →+* R[X]) := by
    rw [← Ideal.map_ofList, hsq]
  refine ⟨t ++ [f], by simp [t, hs], ?_, ?_⟩
  · rw [Ideal.ofList_append, Ideal.ofList_singleton, ht, ← hf]
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
  refine ⟨?_, ?_⟩
  · simpa [t, Polynomial.algebraMap_eq] using hreg.of_flat (S := R[X])
  rw [show (Ideal.ofList t • (⊤ : Ideal R[X])) = Ideal.ofList t by simp, ht]
  let e := (Ideal.polynomialQuotientEquivQuotientPolynomial q).symm
  apply (e.toAddEquiv.isSMulRegular_congr
    (r := f) (s := f.map (Ideal.Quotient.mk q)) (fun x ↦ ?_)).mpr
  · exact (isSMulRegular_iff_right_eq_zero_of_smul).mpr <| by
      intro x hx
      exact (hfm.map (Ideal.Quotient.mk q)).mul_right_eq_zero_iff.mp hx
  · change e (Ideal.Quotient.mk _ f * x) = _ * e x
    rw [map_mul, Ideal.polynomialQuotientEquivQuotientPolynomial_symm_mk]

private theorem intJacobson : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.mpr fun p hp ↦ ?_
  by_cases h : p = ⊥
  · subst p
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    by_cases hx0 : x = 0
    · simp [hx0]
    obtain ⟨n, hn, hnprime⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hp0 : Prime (n : ℤ) := Nat.prime_iff_prime_int.mp hnprime
    let m : Ideal ℤ := Ideal.span {(n : ℤ)}
    have : m.IsPrime := (Ideal.span_singleton_prime hp0.ne_zero).mpr hp0
    have hm : m.IsMaximal := IsPrime.to_maximal_ideal
      (Ideal.span_singleton_eq_bot.not.mpr hp0.ne_zero)
    have hd : (n : ℤ) ∣ x :=
      Ideal.mem_span_singleton.mp ((Ideal.mem_sInf.mp hx) ⟨bot_le, hm⟩)
    have hnle := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
    omega
  · have : p.IsMaximal := IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem mvPolynomialMaximalSequences (n : ℕ) :
    MaximalSequences (MvPolynomial (Fin n) ℤ) (n + 1) := by
  have : IsJacobsonRing ℤ := intJacobson
  induction n with
  | zero =>
    exact maximalSequencesEquiv (MvPolynomial.isEmptyRingEquiv ℤ (Fin 0)).symm
      intMaximalSequences
  | succ n ih =>
    exact maximalSequencesEquiv (MvPolynomial.finSuccEquiv ℤ n).toRingEquiv.symm
      (maximalSequencesPolynomial ih)

private theorem ringDimMvPolynomial (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) ℤ) = (n : WithBot ℕ∞) + 1 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField, Nat.card_eq_fintype_card,
    Fintype.card_fin, add_comm]

private theorem dimLeOfIntegral (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] : ringKrullDim S ≤ ringKrullDim R := by
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
  intro p q hpq
  obtain ⟨hsub, x, hxq, hxp⟩ := SetLike.lt_iff_le_and_exists.mp (show p.asIdeal < q.asIdeal from hpq)
  let : p.asIdeal.IsPrime := p.2
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff hsub ⟨hxq, hxp⟩
    (Algebra.IsIntegral.isIntegral x)

private theorem aevalInjective {A : Type*} [CommRing A] {n : ℕ} (θ : Fin n → A)
    (hd : ringKrullDim A = (n : WithBot ℕ∞) + 1)
    (hfin : Module.Finite (Algebra.adjoin ℤ (Set.range θ)) A) :
    Function.Injective (MvPolynomial.aeval (R := ℤ) θ) := by
  let f := MvPolynomial.aeval (R := ℤ) θ
  let B := f.range
  have : Module.Finite ↥B A := by
    change Module.Finite ↥(MvPolynomial.aeval (R := ℤ) θ).range A
    rw [MvPolynomial.aeval_range]
    exact hfin
  have : Algebra.IsIntegral B A := inferInstance
  refine (injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_
  by_contra hx0
  have hxker : x ∈ RingHom.ker f.rangeRestrict.toRingHom := by
    rw [RingHom.mem_ker, ← Subtype.coe_inj]
    exact hx
  have := ringKrullDim_succ_le_of_surjective f.rangeRestrict.toRingHom
    f.rangeRestrict_surjective (mem_nonZeroDivisors_of_ne_zero hx0) hxker
  have hle := (add_le_add_left (dimLeOfIntegral B A) (1 : WithBot ℕ∞)).trans this
  rw [ringDimMvPolynomial, hd] at hle
  have hfalse : n + 2 ≤ n + 1 := by exact_mod_cast hle
  omega

private theorem freeImpliesCM {A : Type*} [CommRing A] [IsNoetherianRing A] {n : ℕ}
    (hd : ringKrullDim A = (n : WithBot ℕ∞) + 1)
    [Algebra (MvPolynomial (Fin n) ℤ) A] [Module.Free (MvPolynomial (Fin n) ℤ) A]
    [Module.Finite (MvPolynomial (Fin n) ℤ) A] :
    IsCohenMacaulay A := by
  let B := MvPolynomial (Fin n) ℤ
  let : Algebra.IsIntegral B A := inferInstance
  intro m hm
  let p := m.comap (algebraMap B A)
  have : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m
  obtain ⟨s, hlen, hs, hreg⟩ := mvPolynomialMaximalSequences n p
  let t := s.map (algebraMap B A)
  have hmemb : ∀ x ∈ t, x ∈ m := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    change y ∈ p
    rw [← hs]
    exact Ideal.subset_span hy
  let u := t.map (algebraMap A (Localization.AtPrime m))
  have hu : IsRegular (Localization.AtPrime m) u :=
    hreg.of_flat.isRegular_of_isLocalization_of_mem (Localization.AtPrime m) m hmemb
  have huMem : ∀ x ∈ u, x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ m y).mpr (hmemb _ hy)
  have hul : u.length = n + 1 := by simpa [u, t]
  refine ⟨u, le_antisymm ?_ ?_, huMem, hu⟩
  · have h := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular u hu
    have : Nontrivial ((Localization.AtPrime m) ⧸ Ideal.ofList u) := by
      apply Ideal.Quotient.nontrivial_iff.mpr
      exact (Ideal.span_le.mpr huMem).trans_lt (IsLocalRing.maximalIdeal.isMaximal _).lt_top |>.ne
    rw [← h]
    calc
      (u.length : WithBot ℕ∞) = 0 + (u.length : WithBot ℕ∞) := (zero_add _).symm
      _ ≤ _ := add_le_add_left Order.krullDim_nonneg _
  · rw [hul, Nat.cast_succ, ← hd, IsLocalization.AtPrime.ringKrullDim_eq_height m]
    exact Ideal.height_le_ringKrullDim_of_isPrime

end OMA.S_mo_261840

end

/-! ## Regular sequences and systems of parameters -/

section

open Ideal RingTheory.Sequence Submodule IsLocalRing
open scoped Pointwise

namespace OMA.S_mo_261840

private theorem associatedPrimeStep {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    {x : R} (hxm : x ∈ maximalIdeal R) (hx : IsSMulRegular M x)
    {p : Ideal R} (hp : IsAssociatedPrime p M) :
    ∃ q, IsAssociatedPrime q (QuotSMulTop x M) ∧ p < q := by
  obtain ⟨hprime, y, hy⟩ := isAssociatedPrime_iff.mp hp
  have hyn : y ≠ 0 := by
    intro hzero
    simp [hzero] at hy
    apply hprime.ne_top
    rw [hy]
    ext r
    simp [Submodule.mem_colon_singleton]
  have hxp : x ∉ p := by
    rw [hy, Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact fun hz ↦ hyn (hx.right_eq_zero_of_smul hz)
  have hz : ∃ z : M, (∀ r ∈ p, r • z = 0) ∧ z ∉ x • (⊤ : Submodule R M) := by
    by_contra! hall
    have hpow : ∀ k : ℕ, ∃ z : M, (∀ r ∈ p, r • z = 0) ∧ y = x ^ k • z := by
      intro k
      induction k with
      | zero =>
        refine ⟨y, fun r hr ↦ ?_, by simp⟩
        simpa [hy, Submodule.mem_colon_singleton] using hr
      | succ k ih =>
        obtain ⟨z, hz, heq⟩ := ih
        obtain ⟨w, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hall z hz)
        exact ⟨w, fun r hr ↦ hx.right_eq_zero_of_smul (by rw [smul_comm, hz r hr]),
          by simpa [pow_succ, mul_smul] using heq⟩
    have hmem : y ∈ (⨅ k : ℕ, (Ideal.span {x}) ^ k • ⊤ : Submodule R M) := by
      rw [Submodule.mem_iInf]
      intro k
      obtain ⟨z, _, heq⟩ := hpow k
      rw [heq, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
      exact Submodule.smul_mem_pointwise_smul z _ _ (Submodule.mem_top)
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (by
      simpa using (maximalIdeal.isMaximal R).ne_top ∘ top_unique ∘
        (fun h : Ideal.span {x} = ⊤ ↦ h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hxm))] at hmem
    exact hyn ((Submodule.mem_bot R).mp hmem)
  obtain ⟨z, hz, hz'⟩ := hz
  let z' : QuotSMulTop x M := Submodule.Quotient.mk z
  have hz0 : z' ≠ 0 := fun heq ↦ hz' ((Submodule.Quotient.mk_eq_zero _).mp heq)
  obtain ⟨q, hq, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R z' hz0
  have mem : ∀ r, r • z = 0 → r ∈ q := by
    intro r hr
    apply hle
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by change r • z ∈ _; rw [hr]; exact zero_mem _)
  refine ⟨q, hq, lt_of_le_of_ne (fun r hr ↦ mem r (hz r hr)) ?_⟩
  intro heq
  apply hxp
  rw [heq]
  apply hle
  simp only [Submodule.mem_colon_singleton, Submodule.mem_bot]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.smul_mem_pointwise_smul z _ _ Submodule.mem_top)

private theorem lengthLeCoheightAssociated {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (s : List R) (hsm : ∀ x ∈ s, x ∈ maximalIdeal R) (hr : IsWeaklyRegular M s)
    {p : Ideal R} (hp : IsAssociatedPrime p M) :
    s.length ≤ Order.coheight (⟨p, hp.isPrime⟩ : PrimeSpectrum R) := by
  induction s generalizing M p with
  | nil => simp
  | cons x s ih =>
    rw [isWeaklyRegular_cons_iff] at hr
    obtain ⟨q, hq, hpq⟩ := associatedPrimeStep (hsm x (by simp)) hr.1 hp
    have hb := ih (fun r hr ↦ hsm r (by simp [hr])) hr.2 hq
    have hbound := (add_le_add_left hb (1 : ℕ∞)).trans
      (Order.coheight_add_one_le (show (⟨p, hp.isPrime⟩ : PrimeSpectrum R) < ⟨q, hq.isPrime⟩ from hpq))
    simpa using hbound

private theorem supportDimLeLength {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (s : List R) (hsm : ∀ x ∈ s, x ∈ maximalIdeal R)
    (huniq : ∀ q ∈ Module.support R M, Ideal.ofList s ≤ q.asIdeal →
      q.asIdeal = maximalIdeal R) :
    Module.supportDim R M ≤ (s.length : WithBot ℕ∞) := by
  induction s generalizing M with
  | nil =>
    have : Subsingleton (Module.support R M) :=
      ⟨fun a b ↦ Subtype.ext (PrimeSpectrum.ext
        ((huniq a.1 a.2 (by simp)).trans (huniq b.1 b.2 (by simp)).symm))⟩
    simpa [Module.supportDim] using
      (Order.krullDim_nonpos_of_subsingleton (α := Module.support R M))
  | cons x s ih =>
    have h := ih (M := QuotSMulTop x M) (fun r hr ↦ hsm r (by simp [hr])) (by
      intro q hq hs
      rw [Module.support_quotSMulTop, Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus,
        Set.singleton_subset_iff] at hq
      exact huniq q hq.1 (by simpa using ⟨hq.2, hs⟩))
    have hx := Module.supportDim_le_supportDim_quotSMulTop_succ (M := M) (hsm x (by simp))
    simpa [Nat.cast_succ] using hx.trans (add_le_add_left h (1 : WithBot ℕ∞))

private theorem coheightLeSupportDimQuot {R : Type*} [CommRing R] (p : PrimeSpectrum R) :
    (Order.coheight p : WithBot ℕ∞) ≤ Module.supportDim R (R ⧸ p.asIdeal) := by
  have hs (q : PrimeSpectrum R) (hq : p ≤ q) : q ∈ Module.support R (R ⧸ p.asIdeal) :=
    Module.mem_support_iff_of_finite.mpr (by simpa [Ideal.annihilator_quotient] using hq)
  have : Nonempty (Module.support R (R ⧸ p.asIdeal)) := ⟨⟨p, hs p le_rfl⟩⟩
  rw [Module.supportDim, Order.krullDim_eq_iSup_length]
  apply WithBot.coe_le_coe.mpr
  apply Order.coheight_le
  intro l hl
  let f : Set.Ici p → Module.support R (R ⧸ p.asIdeal) := fun q ↦ ⟨q.1, hs q.1 q.2⟩
  let q : LTSeries (Module.support R (R ⧸ p.asIdeal)) := {
    length := l.length
    toFun := fun i ↦ f ⟨l i, hl.symm.trans_le (l.monotone (Fin.zero_le i))⟩
    step := fun i ↦ l.step i
  }
  exact le_iSup_of_le q le_rfl

open CategoryTheory in
set_option maxHeartbeats 2000000 in
private theorem parametersWeaklyRegular {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (s : List R) (hsm : ∀ x ∈ s, x ∈ maximalIdeal R)
    (huniq : ∀ q ∈ Module.support R M, Ideal.ofList s ≤ q.asIdeal →
      q.asIdeal = maximalIdeal R)
    (hex : ∃ t : List R, t.length = s.length ∧
      (∀ x ∈ t, x ∈ maximalIdeal R) ∧ IsRegular M t) :
    IsWeaklyRegular M s := by
  induction s generalizing M with
  | nil => exact IsWeaklyRegular.nil R M
  | cons x s ih =>
    have hxm := hsm x List.mem_cons_self
    obtain ⟨t, hlen, htm, ht⟩ := hex
    have hx : IsSMulRegular M x := by
      by_contra h
      have hxmem : x ∈ (⋃ p ∈ associatedPrimes R M, (p : Set R)) := by
        rw [biUnion_associatedPrimes_eq_compl_regular]
        exact h
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hxmem
      let P : PrimeSpectrum R := ⟨p, hp.isPrime⟩
      have hdim : Module.supportDim R (R ⧸ p) ≤ (s.length : WithBot ℕ∞) := by
        apply supportDimLeLength s (fun r hr ↦ hsm r (by simp [hr]))
        intro q hq hs
        have hpq : p ≤ q.asIdeal := by
          simpa [Ideal.annihilator_quotient] using Module.mem_support_iff_of_finite.mp hq
        apply huniq q (Module.mem_support_iff_of_finite.mpr (by simpa [Submodule.annihilator_top] using hp.annihilator_le.trans hpq))
        simpa using ⟨hpq hxp, hs⟩
      have hle := (WithBot.coe_le_coe.mpr (lengthLeCoheightAssociated t htm ht.1 hp)).trans
        ((coheightLeSupportDimQuot P).trans hdim)
      have hn : t.length ≤ s.length := by exact_mod_cast hle
      simp at hlen
      omega
    rw [isWeaklyRegular_cons_iff]
    refine ⟨hx, ih (fun r hr ↦ hsm r (by simp [hr])) ?_ ?_⟩
    · intro q hq hs
      rw [Module.support_quotSMulTop, Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus,
        Set.singleton_subset_iff] at hq
      exact huniq q hq.1 (by simpa using ⟨hq.2, hs⟩)
    simp only [List.length_cons] at hlen
    let m := maximalIdeal R
    let N := ModuleCat.of R (R ⧸ m)
    let Mc := ModuleCat.of R M
    let Qc := ModuleCat.of R (QuotSMulTop x M)
    have hN : Module.support R N = PrimeSpectrum.zeroLocus m := by
      change Module.support R (R ⧸ m) = _
      rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
    let hsmul (L : Type u) [AddCommGroup L] [Module R L] [Module.Finite R L] [Nontrivial L] :
        m • (⊤ : Submodule R L) < ⊤ :=
      (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (M := L)
        (IsLocalRing.maximalIdeal_le_jacobson _)).symm.lt_top
    have : Nontrivial M := ht.nontrivial
    have : Nontrivial (QuotSMulTop x M) := nontrivial_quotSMulTop_of_mem_maximalIdeal M hxm
    apply ModuleCat.exists_isRegular_of_exists_subsingleton_ext m s.length Qc
      (hsmul (QuotSMulTop x M)) N hN
    intro i hi
    have vanish := ModuleCat.subsingleton_ext_of_exists_isRegular m N hN.subset Mc (hsmul M) t htm ht
    have hleft : Subsingleton (Abelian.Ext N Mc i) := vanish i (by omega)
    have hright : Subsingleton (Abelian.Ext N Mc (i + 1)) := vanish (i + 1) (by omega)
    let e := ModuleCat.smulShortComplex Mc x
    have he : e.ShortExact := hx.smulShortComplex_shortExact
    have hex := Abelian.Ext.covariant_sequence_exact₃' N he i (i + 1) rfl
    exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros hex
      ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr hleft).eq_zero_of_src _)
      ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr hright).eq_zero_of_tgt _)

end OMA.S_mo_261840

end

/-! ## Regularity at the homogeneous maximal ideals -/

section

open Ideal RingTheory.Sequence
open scoped Pointwise DirectSum

namespace OMA.S_mo_261840

private theorem polynomial_sub_C_mem {ι : Type*} (f : MvPolynomial ι ℤ) :
    f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈
      Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι ℤ)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    simpa [map_add, add_sub_add_comm] using (Ideal.add_mem _ hf hg)
  | mul_X f i _ =>
    simpa using (Ideal.mul_mem_left
      (Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι ℤ))) f
      (Ideal.subset_span (Set.mem_range_self i)))

private theorem variableIdeal_eq_ker {ι : Type*} :
    Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι ℤ)) =
      RingHom.ker MvPolynomial.constantCoeff := by
  apply le_antisymm
  · exact Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp)
  · intro f hf
    simpa [RingHom.mem_ker.mp hf] using polynomial_sub_C_mem f

section Forward

variable {A : Type*} [CommRing A] {n : ℕ} (θ : Fin n → A)
variable (G : ℕ → Submodule ℤ A) [GradedAlgebra G]

private noncomputable def integerRangeEquiv {A : Type*} [CommRing A]
    (hinj : Function.Injective (algebraMap ℤ A)) : ℤ ≃+* (algebraMap ℤ A).range :=
  RingEquiv.ofBijective (algebraMap ℤ A).rangeRestrict
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), (algebraMap ℤ A).rangeRestrict_surjective⟩

private def gradeZeroProj
    (hzero : Set.range (algebraMap ℤ A) = (G 0 : Set A)) : A →+* (algebraMap ℤ A).range :=
  (GradedRing.projZeroRingHom G).codRestrict _ (fun x ↦ by
    change (DirectSum.decompose G x 0 : A) ∈ Set.range (algebraMap ℤ A)
    rw [hzero]
    exact (DirectSum.decompose G x 0).prop)

private noncomputable def augmentation
    (hinj : Function.Injective (algebraMap ℤ A))
    (hzero : Set.range (algebraMap ℤ A) = (G 0 : Set A)) : A →+* ℤ :=
  (integerRangeEquiv hinj).symm.toRingHom.comp (gradeZeroProj G hzero)

private theorem algebraMap_augmentation (x : A)
    (hinj : Function.Injective (algebraMap ℤ A))
    (hzero : Set.range (algebraMap ℤ A) = (G 0 : Set A)) :
    algebraMap ℤ A (augmentation G hinj hzero x) = DirectSum.decompose G x 0 := by
  change (((integerRangeEquiv hinj) ((integerRangeEquiv hinj).symm (gradeZeroProj G hzero x))) : A)
    = (DirectSum.decompose G x 0 : A)
  rw [RingEquiv.apply_symm_apply]
  rfl

private theorem augmentation_smul {x : A} {d : ℕ} (hx : x ∈ G d) (s : A)
    (hinj : Function.Injective (algebraMap ℤ A))
    (hzero : Set.range (algebraMap ℤ A) = (G 0 : Set A)) :
    (DirectSum.decompose G (s * x) d : A) = augmentation G hinj hzero s • x := by
  have h := DirectSum.coe_decompose_mul_add_of_right_mem G (i := 0) hx (a := s)
  rw [zero_add] at h
  rw [h, Algebra.smul_def, algebraMap_augmentation]

private theorem augmentation_homogeneous {x : A} {d : ℕ} (hd : 0 < d) (hx : x ∈ G d)
    (hinj : Function.Injective (algebraMap ℤ A))
    (hzero : Set.range (algebraMap ℤ A) = (G 0 : Set A)) :
    augmentation G hinj hzero x = 0 := by
  apply hinj
  rw [algebraMap_augmentation, map_zero]
  exact DirectSum.decompose_of_mem_ne G hx (Nat.ne_of_gt hd)

private theorem quotient_has_finite_span
    [Algebra (MvPolynomial (Fin n) ℤ) A]
    (halg : algebraMap (MvPolynomial (Fin n) ℤ) A = (MvPolynomial.aeval θ).toRingHom)
    [Module.Finite (MvPolynomial (Fin n) ℤ) A] :
    ∃ s : Finset A, ∀ a : A, ∃ b ∈ Submodule.span ℤ (s : Set A),
      a - b ∈ Ideal.span (Set.range θ) := by
  refine ⟨(Module.Finite.fg_top (R := MvPolynomial (Fin n) ℤ) (M := A)).choose, ?_⟩
  let s := (Module.Finite.fg_top (R := MvPolynomial (Fin n) ℤ) (M := A)).choose
  have hs : Submodule.span (MvPolynomial (Fin n) ℤ) (s : Set A) = ⊤ :=
    (Module.Finite.fg_top (R := MvPolynomial (Fin n) ℤ) (M := A)).choose_spec
  intro a
  have ha : a ∈ Submodule.span (MvPolynomial (Fin n) ℤ) (s : Set A) := hs.symm ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx => exact ⟨x, Submodule.subset_span hx, by simp⟩
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨u, hu, hu'⟩ := ihx
    obtain ⟨v, hv, hv'⟩ := ihy
    exact ⟨u + v, Submodule.add_mem _ hu hv, by
      rw [add_sub_add_comm]; exact Ideal.add_mem _ hu' hv'⟩
  | smul f x _ ih =>
    obtain ⟨y, hy, hy'⟩ := ih
    refine ⟨MvPolynomial.constantCoeff f • y, Submodule.smul_mem _ _ hy, ?_⟩
    have h := Ideal.mem_map_of_mem (MvPolynomial.aeval θ).toRingHom (polynomial_sub_C_mem f)
    rw [Ideal.map_span, ← Set.range_comp] at h
    have hfun : (MvPolynomial.aeval (R := ℤ) θ).toRingHom ∘ MvPolynomial.X = θ := by ext i; simp
    rw [hfun] at h
    simp only [map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C] at h
    rw [Algebra.smul_def, halg, Algebra.smul_def]
    rw [show (MvPolynomial.aeval θ).toRingHom f * x -
        (algebraMap ℤ A) (MvPolynomial.constantCoeff f) * y =
        (MvPolynomial.aeval θ).toRingHom f * (x - y) +
          ((MvPolynomial.aeval θ).toRingHom f -
            (algebraMap ℤ A) (MvPolynomial.constantCoeff f)) * y by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy') (Ideal.mul_mem_right _ _ h)

private theorem positive_mem_radical
    (hθ : ∀ i, ∃ d : ℕ, 0 < d ∧ θ i ∈ G d)
    (hspan : ∃ s : Finset A, ∀ a : A, ∃ b ∈ Submodule.span ℤ (s : Set A),
      a - b ∈ Ideal.span (Set.range θ))
    {d : ℕ} (hd : 0 < d) {x : A} (hx : x ∈ G d) :
    x ∈ (Ideal.span (Set.range θ)).radical := by
  classical
  let I := Ideal.span (Set.range θ)
  have hI : I.IsHomogeneous G := Ideal.homogeneous_span G _ (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, _, hj⟩ := hθ i
    exact ⟨j, hj⟩)
  obtain ⟨s, hs⟩ := hspan
  let D := (s.biUnion fun a ↦ (DirectSum.decompose G a).support).sup id
  have hvan {k : ℕ} (hk : D < k) {a : A} (ha : a ∈ Submodule.span ℤ (s : Set A)) :
      (DirectSum.decompose G a k : A) = 0 := by
    change GradedAlgebra.proj G k a = 0
    apply LinearMap.mem_ker.mp
    refine (Submodule.span_le.mpr ?_) ha
    intro b hb
    apply LinearMap.mem_ker.mpr
    have hm : k ∉ (DirectSum.decompose G b).support := fun hmem ↦
      hk.not_ge (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨b, hb, hmem⟩))
    simp [GradedAlgebra.proj_apply, DFinsupp.notMem_support_iff.mp hm]
  let k := D + 1
  have hk : x ^ k ∈ G (k • d) := SetLike.pow_mem_graded k hx
  obtain ⟨b, hb, hbx⟩ := hs (x ^ k)
  have h := hI.mem_iff.mp hbx (k • d)
  have hD : D < k • d := by
    change D < k * d
    exact (Nat.lt_succ_self D).trans_le (Nat.le_mul_of_pos_right k hd)
  change GradedAlgebra.proj G (k • d) (x ^ k - b) ∈ I at h
  rw [map_sub, GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same G hk, hvan hD hb, sub_zero] at h
  exact Ideal.mem_radical_iff.mpr ⟨k, h⟩

end Forward
private theorem series_getLast_toList {T : Type*} [Preorder T] (t : LTSeries T) :
    t.toList.getLast? = some t.last := by
  rw [List.getLast?_eq_some_getLast (by simp [RelSeries.toList]), RelSeries.getLast_toList]

private theorem heightLe_of_unique_prime_over {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S]
    {p : Ideal R} [p.IsPrime] [p.FiniteHeight]
    {q : Ideal S} [q.IsPrime] (h : p.primesOver S = {q}) :
    p.height ≤ q.height := by
  obtain ⟨l, hl, hlen⟩ := p.exists_ltSeries_length_eq_height
  obtain ⟨P, hP⟩ := (inferInstance : Nonempty (l.head.asIdeal.primesOver S))
  have : P.IsPrime := hP.1
  have : P.LiesOver l.head.asIdeal := hP.2
  obtain ⟨L, hL, _, heq⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  have hLast := congrArg List.getLast? heq
  simp only [List.getLast?_map, series_getLast_toList L, series_getLast_toList l,
    Option.map_some, Option.some.injEq] at hLast
  have hlast : L.last.asIdeal ∈ p.primesOver S :=
    ⟨L.last.2, ⟨by simpa [hl] using (congrArg PrimeSpectrum.asIdeal hLast).symm⟩⟩
  have hq : L.last.asIdeal = q := Set.mem_singleton_iff.mp (h ▸ hlast)
  rw [← hlen, ← hL, ← hq, PrimeSpectrum.height_eq_orderHeight]
  exact Order.length_le_height le_rfl

private theorem sub_augmentation_mem_radical {A : Type*} [CommRing A] {n : ℕ} (θ : Fin n → A)
    (G : ℕ → Submodule ℤ A) [GradedAlgebra G]
    (hinj : Function.Injective (algebraMap ℤ A))
    (hzero : Set.range (algebraMap ℤ A) = (G 0 : Set A))
    (hθ : ∀ i, ∃ d : ℕ, 0 < d ∧ θ i ∈ G d)
    (hspan : ∃ s : Finset A, ∀ a : A, ∃ b ∈ Submodule.span ℤ (s : Set A),
      a - b ∈ Ideal.span (Set.range θ)) (a : A) :
    a - algebraMap ℤ A (augmentation G hinj hzero a) ∈ (Ideal.span (Set.range θ)).radical := by
  induction a using DirectSum.Decomposition.inductionOn G with
  | zero => simp
  | @homogeneous d x =>
    by_cases hd : d = 0
    · subst d
      rw [algebraMap_augmentation, DirectSum.decompose_of_mem_same G x.2, sub_self]
      exact zero_mem _
    · rw [augmentation_homogeneous G (Nat.pos_of_ne_zero hd) x.2, map_zero, sub_zero]
      exact positive_mem_radical θ G hθ hspan (Nat.pos_of_ne_zero hd) x.2
  | add a b ha hb =>
    simpa only [map_add, add_sub_add_comm] using Ideal.add_mem _ ha hb

private theorem vertex_regular {A : Type*} [CommRing A] [IsNoetherianRing A]
    {n : ℕ} (θ : Fin n → A) (G : ℕ → Submodule ℤ A) [GradedAlgebra G]
    [Algebra (MvPolynomial (Fin n) ℤ) A] [Module.Finite (MvPolynomial (Fin n) ℤ) A]
    [FaithfulSMul (MvPolynomial (Fin n) ℤ) A]
    (halg : algebraMap (MvPolynomial (Fin n) ℤ) A = (MvPolynomial.aeval θ).toRingHom)
    (hinj : Function.Injective (algebraMap ℤ A))
    (hzero : Set.range (algebraMap ℤ A) = (G 0 : Set A))
    (hθ : ∀ i, ∃ d : ℕ, 0 < d ∧ θ i ∈ G d)
    (hdim : ringKrullDim A = (n : WithBot ℕ∞) + 1) (hCM : IsCohenMacaulay A)
    (z : ℤ) (hz : Prime z) :
    let p := (Ideal.span {z} : Ideal ℤ)
    let _ : p.IsPrime := (Ideal.span_singleton_prime hz.ne_zero).mpr hz
    let m := p.comap (augmentation G hinj hzero)
    IsWeaklyRegular (Localization.AtPrime m)
      ((List.ofFn θ ++ [algebraMap ℤ A z]).map (algebraMap A (Localization.AtPrime m))) := by
  classical
  let B := MvPolynomial (Fin n) ℤ
  let : Algebra.IsIntegral B A := inferInstance
  let a := augmentation G hinj hzero
  let p : Ideal ℤ := Ideal.span {z}
  have hp : p.IsPrime := (Ideal.span_singleton_prime hz.ne_zero).mpr hz
  have hpmax : p.IsMaximal := hp.isMaximal_of_ne_bot
    (Ideal.span_singleton_eq_bot.not.mpr hz.ne_zero)
  let m := p.comap a
  have hm : m.IsMaximal := Ideal.comap_isMaximal_of_surjective a
    (fun z ↦ ⟨algebraMap ℤ A z, by simp [a]⟩)
  let q := p.comap (MvPolynomial.constantCoeff : B →+* ℤ)
  have hq : q.IsMaximal := Ideal.comap_isMaximal_of_surjective _
    (fun z ↦ ⟨MvPolynomial.C z, MvPolynomial.constantCoeff_C _ _⟩)
  have hcomp : a.comp (algebraMap B A) = MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [halg]
      simp [a]
    · intro i
      obtain ⟨d, hd, hi⟩ := hθ i
      rw [RingHom.comp_apply, MvPolynomial.constantCoeff_X]
      change a ((algebraMap (MvPolynomial (Fin n) ℤ) A) (MvPolynomial.X i)) = 0
      rw [halg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      exact augmentation_homogeneous G hd hi hinj hzero
  have hmlo : m.LiesOver q := ⟨by
    change q = (p.comap a).comap (algebraMap B A)
    rw [Ideal.comap_comap, hcomp]⟩
  have hθa (i : Fin n) : a (θ i) = 0 := by
    obtain ⟨d, hd, hi⟩ := hθ i
    exact augmentation_homogeneous G hd hi hinj hzero
  have uniq {Q : Ideal A} [Q.IsPrime] (hQθ : ∀ i, θ i ∈ Q)
      (hQz : algebraMap ℤ A z ∈ Q) : m ≤ Q := by
    intro x hx
    have hxp : a x ∈ p := hx
    obtain ⟨v, hv⟩ := (Ideal.mem_span_singleton.mp hxp)
    have hr : x - algebraMap ℤ A (a x) ∈ Q :=
      (Ideal.IsPrime.radical_le_iff inferInstance).mpr (Ideal.span_le.mpr (by
        rintro _ ⟨i, rfl⟩; exact hQθ i)) <|
      sub_augmentation_mem_radical θ G hinj hzero hθ
        (quotient_has_finite_span θ halg) x
    have hvQ : algebraMap ℤ A (a x) ∈ Q := by
      rw [hv, map_mul]
      exact Ideal.mul_mem_right _ _ hQz
    simpa only [sub_add_cancel] using Ideal.add_mem _ hr hvQ
  have huniq : q.primesOver A = {m} := by
    apply Set.Subset.antisymm
    · intro Q hQ
      have hQp := hQ.1
      have hQlo := hQ.2
      have hqmap : q ≤ Q.comap (algebraMap B A) := (Ideal.over_def Q q).le
      refine Set.mem_singleton_iff.mpr ((hm.eq_of_le hQp.ne_top ?_).symm)
      apply uniq
      · intro i
        have hh := hqmap (show MvPolynomial.X i ∈ q by simp [q])
        change (algebraMap (MvPolynomial (Fin n) ℤ) A) _ ∈ Q at hh
        simpa [halg] using hh
      · have hh := hqmap (show MvPolynomial.C z ∈ q by
          change MvPolynomial.constantCoeff (MvPolynomial.C z : B) ∈ p
          simp [p])
        change (algebraMap (MvPolynomial (Fin n) ℤ) A) _ ∈ Q at hh
        simpa [halg] using hh
    · exact Set.singleton_subset_iff.mpr ⟨hm.isPrime, hmlo⟩
  obtain ⟨s, hs, hsq, hsr⟩ := mvPolynomialMaximalSequences n q
  have hsMem : ∀ x ∈ s, x ∈ q := fun x hx ↦ hsq ▸ Ideal.subset_span hx
  let rq := Localization.AtPrime q
  let sb := s.map (algebraMap B rq)
  have hsbr : IsRegular rq sb := hsr.isRegular_of_isLocalization_of_mem rq q hsMem
  have hb : (n : WithBot ℕ∞) + 1 ≤ (q.height : WithBot ℕ∞) := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height q rq,
      ← ringKrullDim_add_length_eq_ringKrullDim_of_isRegular sb hsbr]
    have : Nontrivial (rq ⧸ Ideal.ofList sb) :=
      Ideal.Quotient.nontrivial_iff.mpr (by simpa using hsbr.top_ne_smul.symm)
    have hsb : (sb.length : WithBot ℕ∞) = (n : WithBot ℕ∞) + 1 := by simp [sb, hs, Nat.cast_succ]
    rw [← hsb]
    simp only [ringKrullDim]
    simpa only [zero_add] using add_le_add_left
      (Order.krullDim_nonneg (α := PrimeSpectrum (rq ⧸ Ideal.ofList sb))) (sb.length : WithBot ℕ∞)
  let S := Localization.AtPrime m
  let t := (List.ofFn θ ++ [algebraMap ℤ A z]).map (algebraMap A S)
  have hS : ringKrullDim S = (n : WithBot ℕ∞) + 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m S]
    exact le_antisymm (hdim ▸ Ideal.height_le_ringKrullDim_of_isPrime)
      (hb.trans (WithBot.coe_le_coe.mpr (heightLe_of_unique_prime_over huniq)))
  have htmem : ∀ x ∈ t, x ∈ IsLocalRing.maximalIdeal S := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff S m y).mpr
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      change a (θ i) ∈ p
      rw [hθa]
      exact zero_mem _
    · obtain rfl : y = algebraMap ℤ A z := by simpa using hy
      change a (algebraMap ℤ A z) ∈ p
      have hz' : a (algebraMap ℤ A z) = z := by simp
      rw [hz']
      exact Ideal.mem_span_singleton_self z
  apply parametersWeaklyRegular (M := S) t htmem
  · intro P _ hP
    let Q := P.asIdeal.comap (algebraMap A S)
    have : Q.IsPrime := Ideal.comap_isPrime _ _
    have hmQ : m ≤ Q := by
      apply uniq
      · intro i
        exact hP (Ideal.subset_span (List.mem_map.mpr
          ⟨θ i, List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩), rfl⟩))
      · exact hP (Ideal.subset_span (List.mem_map.mpr
          ⟨algebraMap ℤ A z, List.mem_append_right _ (by simp), rfl⟩))
    have hmax : IsLocalRing.maximalIdeal S ≤ P.asIdeal := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_le_iff_le_comap.mpr hmQ
    exact le_antisymm (IsLocalRing.le_maximalIdeal P.2.ne_top) hmax
  · obtain ⟨l, hl, hlm, hlr⟩ := hCM m
    rw [hS] at hl
    have ht : t.length = n + 1 := by simp [t]
    refine ⟨l, ?_, hlm, hlr⟩
    rw [ht]
    exact_mod_cast hl

private theorem quotientRegular_iff {A : Type*} [CommRing A] (I : Ideal A) (r : A) :
    IsSMulRegular (A ⧸ I) r ↔ ∀ a, r * a ∈ I → a ∈ I := by
  simp only [isSMulRegular_iff_right_eq_zero_of_smul]
  constructor
  · intro h a ha
    exact (Ideal.Quotient.eq_zero_iff_mem).mp
      (h (Ideal.Quotient.mk I a) ((Ideal.Quotient.eq_zero_iff_mem).mpr ha))
  · intro h a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact fun ha ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr
      (h a ((Ideal.Quotient.eq_zero_iff_mem).mp ha))

private theorem homogeneousIdeal_colon_regular {A : Type*} [CommRing A]
    (G : ℕ → Submodule ℤ A) [GradedAlgebra G] {I : Ideal A} (hI : I.IsHomogeneous G)
    {d : ℕ} {r : A} (hr : r ∈ G d)
    (h : ∀ (k : ℕ) (x : A), x ∈ G k → r * x ∈ I → x ∈ I) :
    IsSMulRegular (A ⧸ I) r := by
  rw [quotientRegular_iff]
  intro x hx
  apply hI.mem_iff.mpr
  intro k
  apply h k _ (DirectSum.decompose G x k).2
  simpa only [DirectSum.coe_decompose_mul_add_of_left_mem G (j := k) hr] using
    hI.mem_iff.mp hx (d + k)

private theorem localMembership_scalar {A : Type*} [CommRing A] (G : ℕ → Submodule ℤ A)
    [GradedAlgebra G] (hinj : Function.Injective (algebraMap ℤ A))
    (hzero : Set.range (algebraMap ℤ A) = (G 0 : Set A))
    {p : Ideal ℤ} [p.IsPrime] {I : Ideal A} (hI : I.IsHomogeneous G)
    {k : ℕ} {x : A} (hx : x ∈ G k)
    (h : let m := p.comap (augmentation G hinj hzero)
         algebraMap A (Localization.AtPrime m) x ∈
           I.map (algebraMap A (Localization.AtPrime m))) :
    ∃ a : ℤ, a ∉ p ∧ a • x ∈ I := by
  let m := p.comap (augmentation G hinj hzero)
  obtain ⟨s, hs, hsx⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl
      (Localization.AtPrime m) I x).mp h
  exact ⟨augmentation G hinj hzero s, hs, by
    rw [← augmentation_smul G hx s hinj hzero]
    exact hI.mem_iff.mp hsx k⟩

private theorem ofList_homogeneous {A : Type*} [CommRing A] (G : ℕ → Submodule ℤ A)
    [GradedAlgebra G] (t : List A) (ht : ∀ x ∈ t, SetLike.IsHomogeneousElem G x) :
    (Ideal.ofList t).IsHomogeneous G := Ideal.homogeneous_span G _ ht

private theorem quotientRegularAtVertex {A : Type*} [CommRing A]
    (G : ℕ → Submodule ℤ A) [GradedAlgebra G]
    (hinj : Function.Injective (algebraMap ℤ A))
    (hzero : Set.range (algebraMap ℤ A) = (G 0 : Set A))
    {I : Ideal A} (hI : I.IsHomogeneous G) {p : Ideal ℤ} [p.IsMaximal]
    {k : ℕ} {x r : A} (hx : x ∈ G k) (hrx : r * x ∈ I)
    (hreg : let S := Localization.AtPrime (p.comap (augmentation G hinj hzero))
      let f := algebraMap A S
      IsSMulRegular (S ⧸ I.map f) (f r)) :
    ∃ a : ℤ, a ∉ p ∧ a • x ∈ I := by
  let S := Localization.AtPrime (p.comap (augmentation G hinj hzero))
  let f := algebraMap A S
  apply localMembership_scalar G hinj hzero hI hx
  change f x ∈ I.map f
  apply (quotientRegular_iff (I.map f) (f r)).mp hreg
  rw [← map_mul]
  exact Ideal.mem_map_of_mem f hrx

private theorem global_regular_and_torsion_free {A : Type*} [CommRing A] [IsNoetherianRing A]
    {n : ℕ} (θ : Fin n → A) (G : ℕ → Submodule ℤ A) [GradedAlgebra G]
    [Algebra (MvPolynomial (Fin n) ℤ) A] [Module.Finite (MvPolynomial (Fin n) ℤ) A]
    [FaithfulSMul (MvPolynomial (Fin n) ℤ) A]
    (halg : algebraMap (MvPolynomial (Fin n) ℤ) A = (MvPolynomial.aeval θ).toRingHom)
    (hinj : Function.Injective (algebraMap ℤ A))
    (hzero : Set.range (algebraMap ℤ A) = (G 0 : Set A))
    (hθ : ∀ i, ∃ d : ℕ, 0 < d ∧ θ i ∈ G d)
    (hdim : ringKrullDim A = (n : WithBot ℕ∞) + 1) (hCM : IsCohenMacaulay A) :
    IsWeaklyRegular A (List.ofFn θ) ∧
      Module.IsTorsionFree ℤ (A ⧸ Ideal.span (Set.range θ)) := by
  let a := augmentation G hinj hzero
  let t := List.ofFn θ
  have hom : ∀ x ∈ t, SetLike.IsHomogeneousElem G x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨d, _, hd⟩ := hθ i
    exact ⟨d, hd⟩
  have hti : Ideal.ofList t = Ideal.span (Set.range θ) := by
    exact congrArg Ideal.span (Set.ext fun x ↦ List.mem_ofFn (f := θ) (a := x))
  have regularAt' (z : ℤ) (hz : Prime z) (p : Ideal ℤ) (hp : p.IsPrime)
      (he : p = Ideal.span {z}) :
      let S := Localization.AtPrime (p.comap a)
      IsWeaklyRegular S (t.map (algebraMap A S)) := by
    subst p
    let S := Localization.AtPrime ((Ideal.span {z}).comap a)
    let f := algebraMap A S
    have h := vertex_regular θ G halg hinj hzero hθ hdim hCM z hz
    change IsWeaklyRegular S ((t ++ [algebraMap ℤ A z]).map f) at h
    rw [List.map_append, isWeaklyRegular_append_iff] at h
    exact h.1
  have regularAt (p : Ideal ℤ) [p.IsMaximal] :
      let S := Localization.AtPrime (p.comap a)
      IsWeaklyRegular S (t.map (algebraMap A S)) := by
    let z := Submodule.IsPrincipal.generator p
    have hz := Submodule.IsPrincipal.prime_generator_of_isPrime p
      (Ideal.bot_lt_of_maximal p Int.not_isField).ne.symm
    exact regularAt' z hz p inferInstance (Ideal.span_singleton_generator p).symm
  have hθr : IsWeaklyRegular A t := by
    apply (isWeaklyRegular_iff_Fin A t).mpr
    intro i
    let I := Ideal.ofList (t.take i)
    change IsSMulRegular (A ⧸ I • ⊤) t[i]
    rw [show I • (⊤ : Ideal A) = I by simp]
    have hI : I.IsHomogeneous G := ofList_homogeneous G _ (fun x hx ↦ hom x (List.mem_of_mem_take hx))
    obtain ⟨d, hd⟩ := hom _ (List.getElem_mem _)
    apply homogeneousIdeal_colon_regular G hI hd
    intro k x hx hrx
    let ann : Ideal ℤ := ((I : Submodule A A).restrictScalars ℤ).colon {x}
    by_contra hxI
    have hproper : ann ≠ ⊤ := by
      intro heq
      have h : (1 : ℤ) ∈ ann := by rw [heq]; exact Submodule.mem_top
      exact hxI (by simpa [ann, Submodule.mem_colon_singleton] using h)
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal ann hproper
    let S := Localization.AtPrime (p.comap a)
    let f := algebraMap A S
    have hi : (i : ℕ) < (t.map f).length := by simp [i.2]
    have hS := (regularAt p).regular_mod_prev i hi
    rw [← List.map_take, ← Ideal.map_ofList, List.getElem_map,
      show Ideal.map f I • (⊤ : Ideal S) = Ideal.map f I by simp] at hS
    obtain ⟨u, hu, huI⟩ :=
      quotientRegularAtVertex G hinj hzero hI hx hrx hS
    exact hu (hle (by simpa [ann, Submodule.mem_colon_singleton] using huI))
  have hprime (z : ℤ) (hz : Prime z) :
      IsSMulRegular (A ⧸ Ideal.ofList t) (algebraMap ℤ A z) := by
    let p := Ideal.span {z}
    have hp : p.IsMaximal := ((Ideal.span_singleton_prime hz.ne_zero).mpr hz).isMaximal_of_ne_bot
      (Ideal.span_singleton_eq_bot.not.mpr hz.ne_zero)
    let S := Localization.AtPrime (p.comap a)
    let f := algebraMap A S
    have h := vertex_regular θ G halg hinj hzero hθ hdim hCM z hz
    change IsWeaklyRegular S ((t ++ [algebraMap ℤ A z]).map f) at h
    rw [List.map_append, isWeaklyRegular_append_iff] at h
    have hS := (isWeaklyRegular_singleton_iff _ _).mp (by simpa only [List.map_singleton] using h.2)
    rw [← Ideal.map_ofList, show Ideal.map f (Ideal.ofList t) • (⊤ : Ideal S) =
      Ideal.map f (Ideal.ofList t) by simp] at hS
    have hzG : algebraMap ℤ A z ∈ G 0 := by
      change algebraMap ℤ A z ∈ (G 0 : Set A)
      rw [← hzero]
      exact Set.mem_range_self z
    apply homogeneousIdeal_colon_regular G (ofList_homogeneous G t hom) hzG
    intro k x hx hrx
    obtain ⟨u, hu, huI⟩ :=
      quotientRegularAtVertex G hinj hzero (ofList_homogeneous G t hom) hx hrx hS
    let ann : Ideal ℤ := ((Ideal.ofList t : Submodule A A).restrictScalars ℤ).colon {x}
    have hP : p ≤ ann := (Ideal.span_singleton_le_iff_mem _).mpr (by
      simpa [ann, Submodule.mem_colon_singleton, Algebra.smul_def] using hrx)
    have htop : ann = ⊤ :=
      hp.1.2 _ (lt_of_le_of_ne hP (fun h ↦ hu (by
        rw [h]
        simpa [ann, Submodule.mem_colon_singleton] using huI)))
    have he : (1 : ℤ) ∈ ann := by rw [htop]; exact Submodule.mem_top
    simpa [ann, Submodule.mem_colon_singleton] using he
  refine ⟨hθr, ?_⟩
  rw [← hti]
  have regular (z : ℤ) : z ≠ 0 → IsSMulRegular (A ⧸ Ideal.ofList t) z := by
    induction z using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ z hz =>
      intro _
      exact fun y y' hy ↦ hz.smul_left_cancel.mp hy
    | h₃ z p hz hp ih =>
      intro _
      have hp' : IsSMulRegular (A ⧸ Ideal.ofList t) p :=
        isSMulRegular_iff_right_eq_zero_of_smul.mpr fun y hy ↦
          (hprime p hp).right_eq_zero_of_smul (by simpa only [algebraMap_smul] using hy)
      exact hp'.mul (ih hz)
  exact ⟨fun z hz ↦ regular z hz.ne_zero⟩

end OMA.S_mo_261840

end

/-! ## Lifting a homogeneous basis -/

section

open Ideal RingTheory.Sequence
open scoped Pointwise DirectSum

namespace OMA.S_mo_261840

private theorem homogeneous_lifts_of_basis {A : Type u} [CommRing A]
    (G : ℕ → Submodule ℤ A) [GradedAlgebra G] {I : Ideal A} (hI : I.IsHomogeneous G)
    [Module.Finite ℤ (A ⧸ I)] [Module.IsTorsionFree ℤ (A ⧸ I)] :
    ∃ (ι : Type u) (b : Module.Basis ι ℤ (A ⧸ I)) (d : ι → ℕ) (x : ι → A),
      (∀ i, x i ∈ G (d i)) ∧ (∀ i, Ideal.Quotient.mk I (x i) = b i) := by
  classical
  let J := (I : Submodule A A).restrictScalars ℤ
  let π := J.mkQ
  let U (i : ℕ) := (G i).map π
  let P (i : ℕ) : (A ⧸ J) →ₗ[ℤ] A ⧸ J :=
    J.liftQ (π.comp (GradedAlgebra.proj G i)) (fun x hx ↦
      (Submodule.Quotient.mk_eq_zero J).mpr (hI.mem_iff.mp hx i))
  have hproj {i j : ℕ} (x : U j) :
      P i x = if i = j then x.val else 0 := by
    obtain ⟨y, hy, hxy⟩ := x.2
    change π y = x.val at hxy
    rw [← hxy]
    change π (GradedAlgebra.proj G i y) = _
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same G hy]
    · rw [if_neg h, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne G hy (Ne.symm h), map_zero]
  let e := DirectSum.coeLinearMap U
  have hcomp (i : ℕ) : (P i).comp e = (U i).subtype.comp (DirectSum.component ℤ ℕ (fun i ↦ U i) i) := by
    apply DirectSum.linearMap_ext
    intro j
    ext x
    simp only [LinearMap.comp_apply]
    have he : e (DirectSum.lof ℤ ℕ (fun j ↦ U j) j x) = x := by
      simp only [DirectSum.lof_eq_of, e, DirectSum.coeLinearMap_of]
    rw [he, hproj, DirectSum.component.of]
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  have hint : DirectSum.IsInternal U := by
    change Function.Bijective e
    refine ⟨?_, ?_⟩
    · intro x y hxy
      ext i
      exact congrArg (fun f : (⨁ j, U j) →ₗ[ℤ] A ⧸ J ↦ f x) (hcomp i) |>.symm.trans
        ((congrArg (P i) hxy).trans
          (congrArg (fun f : (⨁ j, U j) →ₗ[ℤ] A ⧸ J ↦ f y) (hcomp i)))
    · apply LinearMap.range_eq_top.mp
      change LinearMap.range (DirectSum.coeLinearMap U) = ⊤
      rw [DirectSum.range_coeLinearMap, ← top_le_iff]
      intro y _
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective J y
      rw [← DirectSum.sum_support_decompose G x, map_sum]
      exact Submodule.sum_mem _ (fun i _ ↦
        (le_iSup U i) (Submodule.mem_map_of_mem (DirectSum.decompose G x i).prop))
  have hQfin : Module.Finite ℤ (A ⧸ J) := ‹Module.Finite ℤ (A ⧸ I)›
  have hQt : Module.IsTorsionFree ℤ (A ⧸ J) := ‹Module.IsTorsionFree ℤ (A ⧸ I)›
  have hfin (i : ℕ) : Module.Finite ℤ (U i) := by
    have := isNoetherian_of_submodule_of_noetherian ℤ (A ⧸ J) (U i) inferInstance
    infer_instance
  have hfree (i : ℕ) : Module.Free ℤ (U i) := by
    have : Module.Finite ℤ (U i) := hfin i
    infer_instance
  let v (i : ℕ) := let _ := hfree i; Module.Free.chooseBasis ℤ (U i)
  let b := hint.collectedBasis v
  have hm (i) : ∃ x ∈ G i.1, π x = b i := hint.collectedBasis_mem v i
  choose x hx he using hm
  exact ⟨_, b, Sigma.fst, x, hx, he⟩

private theorem span_of_homogeneous_lifts {A : Type*} [CommRing A] {n : ℕ}
    (θ : Fin n → A) (G : ℕ → Submodule ℤ A) [GradedAlgebra G]
    [Algebra (MvPolynomial (Fin n) ℤ) A]
    (halg : algebraMap (MvPolynomial (Fin n) ℤ) A = (MvPolynomial.aeval θ).toRingHom)
    (hθ : ∀ i, ∃ d : ℕ, 0 < d ∧ θ i ∈ G d)
    {ι : Type*} (b : Module.Basis ι ℤ (A ⧸ Ideal.span (Set.range θ)))
    [Fintype ι] (deg : ι → ℕ) (x : ι → A)
    (hx : ∀ i, x i ∈ G (deg i))
    (he : ∀ i, Ideal.Quotient.mk (Ideal.span (Set.range θ)) (x i) = b i) :
    Submodule.span (MvPolynomial (Fin n) ℤ) (Set.range x) = ⊤ := by
  classical
  let B := MvPolynomial (Fin n) ℤ
  let L := Submodule.span B (Set.range x)
  let I := Ideal.span (Set.range θ)
  let π := Ideal.Quotient.mk I
  have hZ (z : ℤ) {a : A} (ha : a ∈ L) : z • a ∈ L := by
    have h := L.smul_mem (MvPolynomial.C z) ha
    change z • a ∈ L
    rwa [Algebra.smul_def, halg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_C, ← Algebra.smul_def] at h
  have hX (i : Fin n) {a : A} (ha : a ∈ L) : θ i * a ∈ L := by
    have h := L.smul_mem (MvPolynomial.X i) ha
    rwa [Algebra.smul_def, halg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_X] at h
  have hdeg (k : ℕ) (a : A) (ha : a ∈ G k) : a ∈ L := by
    induction k using Nat.strong_induction_on generalizing a with
    | h k ih =>
      let y := ∑ i, b.repr (π a) i • x i
      have hy : a - y ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change π (a - y) = 0
        rw [map_sub, sub_eq_zero]
        change π a = π (∑ i, b.repr (π a) i • x i)
        calc
          π a = ∑ i, b.repr (π a) i • b i := (b.sum_repr _).symm
          _ = _ := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, he i]
      obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy
      have hPY : GradedAlgebra.proj G k y ∈ L := by
        rw [show y = ∑ i, b.repr (π a) i • x i by rfl, map_sum]
        apply Submodule.sum_mem
        intro i hi
        rw [LinearMap.map_smul]
        apply hZ
        by_cases hd : deg i = k
        · rw [GradedAlgebra.proj_apply, ← hd, DirectSum.decompose_of_mem_same G (hx i)]
          exact Submodule.subset_span (Set.mem_range_self i)
        · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne G (hx i) hd]
          exact zero_mem _
      have hPV : GradedAlgebra.proj G k (a - y) ∈ L := by
        rw [← hv, map_sum]
        apply Submodule.sum_mem
        intro i hi
        obtain ⟨j, hj, hji⟩ := hθ i
        rw [mul_comm]
        by_cases hjk : j ≤ k
        · have heq : j + (k - j) = k := by omega
          rw [GradedAlgebra.proj_apply, ← heq,
            DirectSum.coe_decompose_mul_add_of_left_mem G hji]
          exact hX i (ih _ (by omega) _ (DirectSum.decompose G (v i) (k - j)).prop)
        · rw [GradedAlgebra.proj_apply, DirectSum.coe_decompose_mul_of_left_mem_of_not_le G hji hjk]
          exact zero_mem _
      have hl := L.add_mem hPV hPY
      rwa [← map_add, sub_add_cancel, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same G ha] at hl
  apply top_unique
  suffices h : ∀ a : A, a ∈ L by exact fun a _ ↦ h a
  intro a
  induction a using DirectSum.Decomposition.inductionOn G with
  | zero => exact zero_mem _
  | homogeneous a => exact hdeg _ a a.prop
  | add a b ha hb => exact L.add_mem ha hb

private theorem kernel_le_ideal_smul {P F M : Type*} [CommRing P]
    [AddCommGroup F] [Module P F] [AddCommGroup M] [Module P M]
    (g : F →ₗ[P] M) (hg : Function.Surjective g)
    (s : List P) (hr : IsWeaklyRegular M s)
    (hpre : ∀ v, g v ∈ Ideal.ofList s • (⊤ : Submodule P M) →
      v ∈ Ideal.ofList s • (⊤ : Submodule P F)) :
    (⊤ : Submodule P (LinearMap.ker g)) ≤ Ideal.ofList s • ⊤ := by
  let K := LinearMap.ker g
  let f := K.subtype
  have h12 : Function.Exact (0 : K →ₗ[P] K) f := by
    rw [LinearMap.exact_iff]
    simp [f]
  have h23 : Function.Exact f g := LinearMap.exact_subtype_ker_map g
  have he := map_first_exact_on_four_term_right_exact_of_isSMulRegular_last h12 h23 hg hr
  intro k _
  have hk : (Submodule.Quotient.mk k :
      K ⧸ (Ideal.ofList s • (⊤ : Submodule P K))) = 0 := by
    have hm := hpre k (by simp)
    have ha : (Submodule.mapQ _ _ _ (Submodule.smul_top_le_comap_smul_top (Ideal.ofList s) f))
        (Submodule.Quotient.mk k) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hm
    obtain ⟨w, hw⟩ := (he _).mp ha
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
    simpa using hw.symm
  exact (Submodule.Quotient.mk_eq_zero _).mp hk

set_option maxHeartbeats 700000 in
private theorem CM_implies_free {A : Type u} [CommRing A] [IsNoetherianRing A]
    {n : ℕ} (θ : Fin n → A) (G : ℕ → Submodule ℤ A) [GradedAlgebra G]
    [Algebra (MvPolynomial (Fin n) ℤ) A] [Module.Finite (MvPolynomial (Fin n) ℤ) A]
    [FaithfulSMul (MvPolynomial (Fin n) ℤ) A]
    (halg : algebraMap (MvPolynomial (Fin n) ℤ) A = (MvPolynomial.aeval θ).toRingHom)
    (hinj : Function.Injective (algebraMap ℤ A))
    (hzero : Set.range (algebraMap ℤ A) = (G 0 : Set A))
    (hθ : ∀ i, ∃ d : ℕ, 0 < d ∧ θ i ∈ G d)
    (hdim : ringKrullDim A = (n : WithBot ℕ∞) + 1) (hCM : IsCohenMacaulay A) :
    Module.Free (MvPolynomial (Fin n) ℤ) A := by
  classical
  let B := MvPolynomial (Fin n) ℤ
  let t : List B := List.ofFn MvPolynomial.X
  let J := Ideal.ofList t
  let I := Ideal.span (Set.range θ)
  let π := Ideal.Quotient.mkₐ ℤ I
  let Q := A ⧸ I
  have hhom : I.IsHomogeneous G := Ideal.homogeneous_span G _ (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, _, hj⟩ := hθ i
    exact ⟨j, hj⟩)
  obtain ⟨hθr, htors⟩ := global_regular_and_torsion_free θ G halg hinj hzero hθ hdim hCM
  have hfinite : Module.Finite ℤ Q := by
    obtain ⟨s, hs⟩ := quotient_has_finite_span θ halg
    refine ⟨⟨s.image π, top_unique fun y _ ↦ ?_⟩⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z, hz, hzy⟩ := hs y
    rw [Finset.coe_image]
    change _ ∈ Submodule.span ℤ (π.toLinearMap '' (s : Set A))
    rw [← Submodule.map_span]
    refine ⟨z, hz, ?_⟩
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hzy
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  obtain ⟨ι, b, d, x, hx, hπ⟩ := homogeneous_lifts_of_basis G hhom
  have : Finite ι := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite ι
  let F := ι →₀ B
  let g : F →ₗ[B] A := Finsupp.linearCombination B x
  have hsurj : Function.Surjective g := by
    apply LinearMap.range_eq_top.mp
    rw [Finsupp.range_linearCombination]
    exact span_of_homogeneous_lifts θ G halg hθ b d x hx hπ
  have hJ : J = Ideal.span (Set.range (MvPolynomial.X : Fin n → B)) := by
    exact congrArg Ideal.span (Set.ext fun v ↦ List.mem_ofFn (f := MvPolynomial.X) (a := v))
  have hmap : t.map (algebraMap B A) = List.ofFn θ := by
    rw [List.map_ofFn]
    congr 1
    funext i
    change algebraMap (MvPolynomial (Fin n) ℤ) A (MvPolynomial.X i) = θ i
    rw [halg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
  have hI' : J.map (algebraMap B A) = I := by
    rw [Ideal.map_ofList, hmap]
    exact congrArg Ideal.span (Set.ext fun a ↦ List.mem_ofFn (f := θ) (a := a))
  have hJI : J • (⊤ : Submodule B A) = I.restrictScalars B := by
    rw [← Submodule.restrictScalars_top B A A, ← Ideal.smul_restrictScalars, hI']
    simp
  have hpre : ∀ v, g v ∈ J • (⊤ : Submodule B A) → v ∈ J • (⊤ : Submodule B F) := by
    intro v hv
    rw [hJI] at hv
    have heq (p : B) : π (algebraMap B A p) =
        algebraMap ℤ Q (MvPolynomial.constantCoeff p) := by
      have hm := Ideal.mem_map_of_mem (algebraMap B A) (polynomial_sub_C_mem p)
      rw [← hJ, hI', map_sub] at hm
      have h := Ideal.Quotient.eq_zero_iff_mem.mpr hm
      rw [map_sub, sub_eq_zero] at h
      have hC : algebraMap B A (MvPolynomial.C (MvPolynomial.constantCoeff p)) =
          algebraMap ℤ A (MvPolynomial.constantCoeff p) := by
        rw [halg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      change π (algebraMap B A p) = π (algebraMap B A (MvPolynomial.C (MvPolynomial.constantCoeff p))) at h
      rw [hC] at h
      exact h.trans (π.commutes _)
    have hzero' : (∑ i, (MvPolynomial.constantCoeff (v i)) • b i : Q) = 0 := by
      have h := Ideal.Quotient.eq_zero_iff_mem.mpr (show g v ∈ I from hv)
      change π (g v) = 0 at h
      rw [show g v = ∑ i, v i • x i by
        change Finsupp.linearCombination B x v = _
        simpa only [Finsupp.linearEquivFunOnFinite_apply, LinearEquiv.symm_apply_apply,
          Fintype.linearCombination_apply] using
          Finsupp.linearCombination_eq_fintype_linearCombination_apply B x
            (Finsupp.linearEquivFunOnFinite B B ι v)] at h
      have hπ' (i) : π (x i) = b i := hπ i
      simpa only [map_sum, Algebra.smul_def, map_mul, heq, hπ'] using h
    have hcoeff : ∀ i, MvPolynomial.constantCoeff (v i) = 0 :=
      fun i ↦ ((linearIndependent_iff'.mp b.linearIndependent) Finset.univ
        (fun i ↦ MvPolynomial.constantCoeff (v i)) hzero') i (Finset.mem_univ i)
    have ht : (⊤ : Submodule B F) = Finsupp.submodule (fun _ : ι ↦ (⊤ : Submodule B B)) :=
      Finsupp.submodule_top.symm
    rw [ht, ← Finsupp.submodule_smul, Finsupp.mem_submodule_iff]
    intro i
    change v i ∈ J • (⊤ : Ideal B)
    simpa [hJ, variableIdeal_eq_ker] using hcoeff i
  have hr : IsWeaklyRegular A t := by
    apply (isWeaklyRegular_map_algebraMap_iff A A t).mp
    rw [hmap]
    exact hθr
  have hK := kernel_le_ideal_smul g hsurj t hr hpre
  let K := LinearMap.ker g
  have hKtop : (⊤ : Submodule B K) = J • ⊤ := (top_unique hK).symm
  have HK (m : ℕ) : LinearMap.range K.subtype ≤ J ^ m • (⊤ : Submodule B F) := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [pow_succ', Submodule.mul_smul]
      calc
        LinearMap.range K.subtype = Submodule.map K.subtype (⊤ : Submodule B K) := (Submodule.map_top _).symm
        _ = J • LinearMap.range K.subtype := by
          conv_lhs => rw [hKtop]
          rw [Submodule.map_smul'', Submodule.map_top]
        _ ≤ _ := smul_mono_right _ hm
  have hJproper : J ≠ ⊤ := by
    rw [hJ, variableIdeal_eq_ker]
    exact RingHom.ker_ne_top _
  have hKbot := le_iInf HK
  rw [Ideal.iInf_pow_smul_eq_bot_of_isTorsionFree _ hJproper,
    Submodule.range_subtype] at hKbot
  exact Module.Free.of_equiv (LinearEquiv.ofBijective g
    ⟨LinearMap.ker_eq_bot.mp (bot_unique hKbot), hsurj⟩)

end OMA.S_mo_261840

open OMA.S_mo_261840 in
set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @OMA.S_mo_261840.main := by
  intro A _ _ _ G _ hinj hzero n hdim θ hθ hfin
  let P := MvPolynomial (Fin n) ℤ
  let f : P →ₐ[ℤ] A := MvPolynomial.aeval θ
  let B := f.range
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  have hf : Function.Injective f := aevalInjective θ hdim hfin
  have hB : B = Algebra.adjoin ℤ (Set.range θ) := MvPolynomial.aeval_range θ
  let _ : Algebra P A := f.toRingHom.toAlgebra
  have halg : algebraMap P A = f.toRingHom := rfl
  let : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hf
  let e : P ≃+* B := RingEquiv.ofBijective f.rangeRestrict.toRingHom
    ⟨fun _ _ he ↦ hf (congrArg Subtype.val he), f.rangeRestrict_surjective⟩
  let _ := RingHomInvPair.of_ringEquiv e
  let _ := RingHomInvPair.symm (e : P →+* B) (e.symm : B →+* P)
  let E : A ≃ₛₗ[(e : P →+* B)] A :=
    { AddEquiv.refl A with
      map_smul' := fun r x ↦ rfl }
  have hFinB : Module.Finite B A := hB.symm ▸ hfin
  have hFinP : Module.Finite P A := Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective
  rw [← hB, ← Module.Free.iff_of_equiv E]
  exact ⟨CM_implies_free θ G halg hinj hzero hθ hdim, fun h ↦ freeImpliesCM hdim⟩

end

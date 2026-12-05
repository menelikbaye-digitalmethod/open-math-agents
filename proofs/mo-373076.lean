import OMAStatements.S_mo_373076
import Mathlib

open OMA.S_mo_373076

private lemma small (n : ℕ∞) (h : n < 2) (h' : 0 < n) : n = 1 := by
  enat_to_nat <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_373076.main := by
  intro h
  let g : PrimeSpectrum ℤ := ⟨⊥, inferInstance⟩
  have hg : stalkLength g = 1 := by
    change Module.length (Localization.AtPrime (⊥ : Ideal ℤ)) _ = 1
    let K := Localization.AtPrime (⊥ : Ideal ℤ)
    haveI : IsFractionRing ℤ K := by
      change IsLocalization (nonZeroDivisors ℤ) K
      rw [← Ideal.primeCompl_bot]
      infer_instance
    letI : Field K := IsFractionRing.toField ℤ
    apply Module.length_eq_one_iff.mpr
    infer_instance
  have hopen := h.isOpen_preimage 2
  have hm : g ∈ stalkLength ⁻¹' Set.Iio 2 := by change stalkLength g < 2; rw [hg]; decide
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp (hopen.mem_nhds hm)
  have hr0 : r ≠ 0 := hr
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (r.natAbs + 1)
  have hpz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  haveI : I.IsPrime := (Ideal.span_singleton_prime hpz.ne_zero).mpr hpz
  let q : PrimeSpectrum ℤ := ⟨I, inferInstance⟩
  have hq : q ∈ PrimeSpectrum.basicOpen r := by
    change r ∉ Ideal.span {(p : ℤ)}
    rw [Ideal.mem_span_singleton]
    intro hd
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hr0) (Int.natAbs_dvd_natAbs.mpr hd)
    simp at this
    omega
  have hlt : stalkLength q < 2 := hsub hq
  let S := Localization.AtPrime I
  change Module.length S S < 2 at hlt
  have he := small _ hlt Module.length_pos
  haveI := Module.length_eq_one_iff.mp he
  haveI : IsSimpleOrder (Submodule S S) := (isSimpleModule_iff S S).mp inferInstance
  let a := algebraMap ℤ S (p : ℤ)
  rcases IsSimpleOrder.eq_bot_or_eq_top (Ideal.span {a}) with h0 | h1
  · have ha : a = 0 := (Ideal.span_singleton_eq_bot.mp h0)
    have hinj := IsLocalization.injective S (M := I.primeCompl) I.primeCompl_le_nonZeroDivisors
    exact hpz.ne_zero (hinj (ha.trans (map_zero _).symm))
  · have hu := Ideal.span_singleton_eq_top.mp h1
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff S I _).mp hu) (Ideal.subset_span (Set.mem_singleton _))

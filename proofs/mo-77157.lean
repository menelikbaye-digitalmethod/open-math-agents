import OMAStatements.S_mo_77157
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77157.main) := by
  intro h
  let U : (Spec (.of ℤ)).Opens := PrimeSpectrum.basicOpen (2 : ℤ)
  have hcompact : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp (PrimeSpectrum.isCompact_basicOpen (2 : ℤ))
  have hp : IsProper U.ι := h _ _ hcompact inferInstance inferInstance inferInstance inferInstance inferInstance
  have hc := U.ι.isClosedMap _ isClosed_univ
  rw [Set.image_univ, U.range_ι] at hc
  let η : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  let q : PrimeSpectrum ℤ := ⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).2 Int.prime_two⟩
  have hm : η ∈ U := by
    change (2 : ℤ) ∉ (⊥ : Ideal ℤ)
    simp
  have hsub : closure ({η} : Set (PrimeSpectrum ℤ)) ⊆ U.carrier := closure_minimal (Set.singleton_subset_iff.mpr hm) hc
  rw [PrimeSpectrum.closure_singleton] at hsub
  change PrimeSpectrum.zeroLocus ((⊥ : Ideal ℤ) : Set ℤ) ⊆ U.carrier at hsub
  rw [PrimeSpectrum.zeroLocus_bot] at hsub
  have hq := hsub (Set.mem_univ q)
  exact hq (Ideal.mem_span_singleton_self (2 : ℤ))

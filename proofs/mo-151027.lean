import OMAStatements.S_mo_151027
import Mathlib
open OMA.S_mo_151027

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151027.main) := by
  intro hyp
  have hc := hyp ℤ 2 2 1 1 (by norm_num)
  let x : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  let q : PrimeSpectrum (ZMod 2) := ⟨⊥, Ideal.isPrime_bot⟩
  let y : PrimeSpectrum ℤ := PrimeSpectrum.comap (Int.castRingHom (ZMod 2)) q
  have hne : algebraMap ℤ x.asIdeal.ResidueField 2 ≠ 0 := by
    intro h
    have hm : (2 : ℤ) ∈ x.asIdeal :=
      (Ideal.algebraMap_residueField_eq_zero).mp h
    change (2 : ℤ) ∈ (⊥ : Ideal ℤ) at hm
    simp at hm
  have hx : x ∈ zeroLocus (2:ℤ) 2 1 1 := by
    refine ⟨(algebraMap ℤ x.asIdeal.ResidueField 2)⁻¹, ?_, ?_⟩
    · simpa using (inv_mul_cancel₀ hne).symm
    · simpa using (mul_inv_cancel₀ hne).symm
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus
    (zeroLocus (2:ℤ) 2 1 1)).mp hc
  rw [hs] at hx
  have hsx : s ⊆ x.asIdeal := (PrimeSpectrum.mem_zeroLocus x s).mp hx
  have hs0 : s ⊆ (⊥ : Ideal ℤ) := by simpa [x] using hsx
  have hy : y ∈ PrimeSpectrum.zeroLocus s := by
    apply (PrimeSpectrum.mem_zeroLocus y s).2
    intro z hz
    have hz0 : z = 0 := by simpa using hs0 hz
    subst z
    exact y.asIdeal.zero_mem
  have hm : (2 : ℤ) ∈ y.asIdeal := by
    change (2 : ZMod 2) = 0
    decide
  have hz : algebraMap ℤ y.asIdeal.ResidueField 2 = 0 :=
    (Ideal.algebraMap_residueField_eq_zero).2 hm
  have hy' : y ∈ zeroLocus (2:ℤ) 2 1 1 := by
    rw [hs]
    exact hy
  rcases hy' with ⟨t, ht, _⟩
  rw [hz, mul_zero, map_one] at ht
  exact one_ne_zero ht

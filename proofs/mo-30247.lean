import OMAStatements.S_mo_30247
import Mathlib

open OMA.S_mo_30247

private theorem discr : curve.Δ = -368 := by decide

private theorem bad3 : ¬ (3 : ℤ) ∣ curve.Δ := by rw [discr]; decide
private theorem bad5 : ¬ (5 : ℤ) ∣ curve.Δ := by rw [discr]; decide

private theorem factors {d : ℕ} (hd : Squarefree d)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → (p : ℤ) ∣ curve.Δ) : d ∣ 46 := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  refine Finset.prod_primes_dvd 46 (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hq := h p hp' (Nat.dvd_of_mem_primeFactors hp)
  rw [discr] at hq
  have hn : p ∣ 368 := by simpa using Int.natAbs_dvd_natAbs.mpr hq
  rcases hp'.dvd_mul.mp (show p ∣ 8 * 46 from hn) with hh | hh
  · exact dvd_trans (hp'.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hh)) (by decide : 2 ∣ 46)
  · exact hh

theorem OMA.solution : type_of% @OMA.S_mo_30247.main := by
  constructor
  · rw [discr]; decide
  rintro ⟨d, hd, hs, hr, hi⟩
  have hf := factors hs hr
  have hb := Nat.le_of_dvd (by decide : 0 < 46) hf
  have cases : d = 1 ∨ d = 2 ∨ d = 23 ∨ d = 46 := by interval_cases d <;> norm_num at *
  rcases cases with rfl | rfl | rfl | rfl
  · exact (by decide : affineCount 3 ≠ 3) (hi 3 (by decide) (by decide) bad3 (by decide) (by decide))
  · exact (by decide : affineCount 5 ≠ 5) (hi 5 (by decide) (by decide) bad5 (by decide) (by decide))
  · exact (by decide : affineCount 5 ≠ 5) (hi 5 (by decide) (by decide) bad5 (by decide) (by decide))
  · exact (by decide : affineCount 3 ≠ 3) (hi 3 (by decide) (by decide) bad3 (by decide) (by decide))

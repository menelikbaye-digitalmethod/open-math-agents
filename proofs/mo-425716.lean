import OMAStatements.S_mo_425716
import Mathlib

open OMA.S_mo_425716

theorem OMA.solution : type_of% @OMA.S_mo_425716.main := by
  intro p hp
  unfold relTot
  have h : (Finset.Icc 1 p).filter (fun m => Nat.Coprime (primorial p) m) = {1} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, hmp⟩, hc⟩
      by_contra hne
      have hm2 : 2 ≤ m := by omega
      have hq := Nat.minFac_prime (by omega : m ≠ 1)
      have hqm : m.minFac ≤ m := Nat.minFac_le (by omega)
      have hdvd : m.minFac ∣ primorial p := by
        unfold primorial
        exact Finset.dvd_prod_of_mem (fun q => q)
          (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hq⟩)
      have h2 : m.minFac ∣ Nat.gcd (primorial p) m := Nat.dvd_gcd hdvd (Nat.minFac_dvd m)
      have h3 : Nat.gcd (primorial p) m = 1 := hc
      rw [h3] at h2
      exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
    · rintro rfl
      exact ⟨⟨le_refl 1, hp.one_lt.le⟩, Nat.coprime_one_right _⟩
  rw [h]
  rfl

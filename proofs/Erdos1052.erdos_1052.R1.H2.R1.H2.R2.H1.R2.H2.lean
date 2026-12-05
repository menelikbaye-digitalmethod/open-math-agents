import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2.H2 := by
  intro n hn S hS hS128 h3n
  have hpos : 0 < n := hn.2
  have hf3 : n.factorization 3 = 1 := by
    have h3pos : 1 ≤ n.factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd hpos.ne' h3n
    have hnot2 : ¬ 2 ≤ n.factorization 3 := by
      intro h2
      have h3sq : 3 ^ 2 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization hpos.ne').mpr h2
      have h3S : 3 ∈ S := (hS 3).mpr ⟨Nat.prime_three, by omega, h3sq⟩
      have := hS128 3 h3S
      omega
    omega
  have hf4 : (4 : ℕ).factorization 2 = 2 := by
    have hge2 : 2 ≤ (4 : ℕ).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega)
    have hlt3 : ¬ 3 ≤ (4 : ℕ).factorization 2 :=
      fun h3 => (by omega : ¬ 2 ^ 3 ∣ 4)
        ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h3)
    omega
  have h3notS : 3 ∉ S := fun h => by have := hS128 3 h; omega
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hpos.ne'⟩
  have h3erase : 3 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by omega, h3pf⟩
  have h3sdiff : 3 ∈ (n.primeFactors.erase 2) \ S := Finset.mem_sdiff.mpr ⟨h3erase, h3notS⟩
  refine ⟨hf3, Finset.mem_filter.mpr ⟨h3sdiff, ?_⟩, ?_⟩
  · show 4 = 2 ^ (4 : ℕ).factorization 2
    rw [hf4]
    rfl
  · rw [hf3, pow_one]
    exact hf4

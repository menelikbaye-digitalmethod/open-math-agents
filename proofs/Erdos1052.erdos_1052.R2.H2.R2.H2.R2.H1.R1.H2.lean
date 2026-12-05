import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H1.R1.H2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R1.H2 := by
  intro c0 _ _ a S
  dsimp only
  intro ha _ _ hS t ht q hq
  have h2b : 2 ∣ 2 ^ a * c0 := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c0
  have hodd : ∀ p ∈ S, p.Prime ∧ Odd p := fun p hp =>
    ⟨(hS p hp).1, (hS p hp).1.odd_of_ne_two (fun h => (hS p hp).2 (h ▸ h2b))⟩
  induction hq with
  | refl => exact ⟨ht, le_rfl, Or.inl rfl⟩
  | @tail b d _ hbc ih =>
    obtain ⟨hbS, hbt, _⟩ := ih
    obtain ⟨⟨hdS, hdb⟩, _⟩ := hbc
    obtain ⟨_, hbo⟩ := hodd b hbS
    obtain ⟨_, hdo⟩ := hodd d hdS
    obtain ⟨m, hm⟩ := hdb
    have h2m : 2 ∣ d * m := by
      rw [← hm]
      obtain ⟨k, hk⟩ := hbo
      exact ⟨k + 1, by omega⟩
    have hcop : Nat.Coprime 2 d :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hdo.not_two_dvd_nat
    obtain ⟨j, rfl⟩ := hcop.dvd_of_dvd_mul_left h2m
    have hj : j ≠ 0 := by
      rintro rfl
      simp at hm
    have hle : d * 2 ≤ d * (2 * j) := Nat.mul_le_mul_left d (by omega)
    exact ⟨hdS, by omega, Or.inr (by omega)⟩

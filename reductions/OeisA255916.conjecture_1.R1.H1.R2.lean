import OMAReductions.R_OeisA255916_conjecture_1_R1
import Mathlib

-- Reduction OeisA255916.conjecture_1.R1.H1.R2 of step OeisA255916.conjecture_1.R1.H1
-- Credit: @Alewawa

namespace OMA.R_OeisA255916_conjecture_1_R1_H1_R2

private def Represents (m : ℕ) : Prop :=
  ∃ u v w : ℤ,
    21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 4 * (m : ℤ) ∧ u % 2 = 1

/-- Nontrivial squarefree parts of positive integers congruent to one modulo 210. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → d ≠ 1 →
    (∃ k : ℕ, k ^ 2 * d ≡ 1 [MOD 210]) → Represents d

/-- Prime squares that can divide an integer congruent to one modulo 210. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p.Coprime 210 → Represents (p ^ 2)

private theorem scale {d k m : ℕ} (he : k ^ 2 * d = m)
    (hm : m % 2 = 1) (hd : Represents d) : Represents m := by
  have hkm : k ∣ m := ⟨k * d, by rw [← he]; ring⟩
  have hk : k % 2 = 1 := by
    by_contra h
    have h₂k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    have h₂m := h₂k.trans hkm
    omega
  have hk' : (k : ℤ) % 2 = 1 := by exact_mod_cast hk
  obtain ⟨u, v, w, h, hu⟩ := hd
  refine ⟨(k : ℤ) * u, (k : ℤ) * v, (k : ℤ) * w, ?_, ?_⟩
  · have he' : (k : ℤ) ^ 2 * (d : ℤ) = (m : ℤ) := by exact_mod_cast he
    calc
      _ = (k : ℤ) ^ 2 * (21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2) := by ring
      _ = 4 * (m : ℤ) := by rw [h, ← he']; ring
  · rw [Int.mul_emod, hk', hu]
    decide

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_1_R1.H1 := by
  intro h1 h2 n
  let m : ℕ := 210 * n + 211
  have hm : m ≡ 1 [MOD 210] := by
    unfold Nat.ModEq
    dsimp [m]
    omega
  have hmOdd : m % 2 = 1 := by
    dsimp [m]
    omega
  have hrep : Represents m := by
    obtain ⟨d, k, hdk, hd⟩ := Nat.sq_mul_squarefree m
    by_cases hd1 : d = 1
    · have hsq : k ^ 2 = m := by simpa [hd1] using hdk
      have hk1 : k ≠ 1 := by
        intro hk
        simp [hk, m] at hsq
      have hkc : k.Coprime 210 := by
        apply Nat.coprime_of_mul_modEq_one k
        rwa [← pow_two, hsq]
      obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd hk1
      have hpc : p.Coprime 210 := hkc.of_dvd_left ⟨t, ht⟩
      have htp : t ^ 2 * p ^ 2 = m := by
        calc
          _ = (p * t) ^ 2 := by ring
          _ = m := by rw [← ht, hsq]
      exact scale htp hmOdd (h2 p hp hpc)
    · exact scale hdk hmOdd (h1 d hd hd1 ⟨k, by rwa [hdk]⟩)
  obtain ⟨u, v, w, h, hu⟩ := hrep
  refine ⟨u, v, w, ?_, hu⟩
  dsimp [m] at h
  linarith only [h]

end OMA.R_OeisA255916_conjecture_1_R1_H1_R2

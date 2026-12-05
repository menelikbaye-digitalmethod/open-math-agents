import OMAStatements.S_mo_321766
import Mathlib

open OMA.S_mo_321766

theorem OMA.solution : type_of% @OMA.S_mo_321766.main := by
  refine ⟨?_, ⟨2, 0, 3, 4, 1, by decide⟩, ?_⟩
  · rintro N ⟨m, a, b, c, d, hm, h₁, h₂, hd⟩
    refine ⟨?_, fun hp => ?_⟩
    · by_contra! hN
      have hb0 : b = 0 := by
        by_contra hb
        have h1 : 1 ≤ b := by omega
        nlinarith [Nat.mul_le_mul h1 h1]
      have hd0 : d = 0 := by
        by_contra hd'
        have h1 : 1 ≤ d := by omega
        nlinarith [Nat.mul_le_mul h1 h1]
      simp [hb0, hd0] at h₁ h₂ hd
      have ha1 : a ≤ 1 := by by_contra! ha; nlinarith [Nat.mul_le_mul ha ha]
      have hc1 : c ≤ 1 := by by_contra! hc; nlinarith [Nat.mul_le_mul hc hc]
      interval_cases a <;> interval_cases c <;> omega
    · have ha : (a : ℤ) ^ 2 + m * (b : ℤ) ^ 2 = N := by exact_mod_cast h₁
      have hc : (c : ℤ) ^ 2 + m * (d : ℤ) ^ 2 = N := by exact_mod_cast h₂
      have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
      have hp' : (2 : ℤ) ≤ N := by exact_mod_cast hp.two_le
      have hN2 : ((a : ℤ) ^ 2 + m * (b : ℤ) ^ 2) * ((c : ℤ) ^ 2 + m * (d : ℤ) ^ 2) =
          (N : ℤ) ^ 2 := by rw [ha, hc]; ring
      have hdvd : (N : ℤ) ∣ ((a : ℤ) * d + (b : ℤ) * c) * ((a : ℤ) * d - (b : ℤ) * c) :=
        ⟨(d : ℤ) ^ 2 - (b : ℤ) ^ 2, by linear_combination (d : ℤ) ^ 2 * ha - (b : ℤ) ^ 2 * hc⟩
      have hsq : ∀ u v : ℤ, m * u ^ 2 + v ^ 2 = (N : ℤ) ^ 2 → (N : ℤ) ∣ u → u = 0 := by
        rintro u v huv ⟨k, rfl⟩
        rcases lt_trichotomy k 0 with hk | rfl | hk
        · have : k ≤ -1 := by omega
          nlinarith [sq_nonneg (k + 1)]
        · simp
        · have : 1 ≤ k := by omega
          nlinarith [sq_nonneg (k - 1)]
      have ht0 : (a : ℤ) * d - (b : ℤ) * c = 0 := by
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h | h
        · have := hsq _ ((a : ℤ) * c - m * b * d) (by linear_combination hN2) h
          have : 0 ≤ (a : ℤ) * d := by positivity
          have : 0 ≤ (b : ℤ) * c := by positivity
          omega
        · exact hsq _ ((a : ℤ) * c + m * b * d) (by linear_combination hN2) h
      have hv2 : ((a : ℤ) * c + m * b * d) ^ 2 = (N : ℤ) ^ 2 := by
        linear_combination hN2 - (m : ℤ) * ((a : ℤ) * d - b * c) * ht0
      have hv0 : 0 ≤ (a : ℤ) * c + m * b * d := by positivity
      have hv : (a : ℤ) * c + m * b * d = N := by nlinarith
      have hz : ((a : ℤ) - c) ^ 2 + m * ((b : ℤ) - d) ^ 2 = 0 := by
        linear_combination ha + hc - 2 * hv
      have : (a : ℤ) = c ∧ (b : ℤ) = d := ⟨by nlinarith, by nlinarith⟩
      omega
  · rintro ⟨a, b, c, d, h₁, h₂, hd⟩
    have sq18 : ∀ x y : Fin 19, x.1 ^ 2 + y.1 ^ 2 = 18 → x.1 = 3 ∧ y.1 = 3 := by decide
    obtain ⟨rfl, rfl⟩ := sq18 ⟨a, by nlinarith⟩ ⟨b, by nlinarith⟩ h₁
    obtain ⟨rfl, rfl⟩ := sq18 ⟨c, by nlinarith⟩ ⟨d, by nlinarith⟩ h₂
    exact hd (Or.inl ⟨rfl, rfl⟩)

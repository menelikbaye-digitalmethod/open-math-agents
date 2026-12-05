import OMAStatements.S_oeis_a242223

-- Reduction oeis-a242223.R1 of A242223: least primitive prime divisor of the harmonic numbers.
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main proves: no primitive prime for n = 1 (H(1) = 1) and n = 7 (H(7) = 363/140, 363 = 3 * 11^2,
-- 3 | num H(2), 11 | num H(3)), and exhibits a primitive prime for every other n <= 25.
-- H1, H2: existence of a primitive prime for n > 25, split by whether n + 1 is prime
-- (when n + 1 = p is prime, p divides num H(p-1) by Wolstenholme, the natural candidate).

namespace OMA.R_oeis_a242223_R1

open OMA.S_oeis_a242223

def H1 : Prop := ∀ n : ℕ, 25 < n → (n + 1).Prime → ∃ p : ℕ, IsPrimitivePrime n p

def H2 : Prop := ∀ n : ℕ, 25 < n → ¬ (n + 1).Prime → ∃ p : ℕ, IsPrimitivePrime n p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242223.main := by
  intro hH1 hH2 n hn
  constructor
  · rintro ⟨p, hp, hd, hprim⟩
    refine ⟨?_, ?_⟩
    · rintro rfl
      have h1 : (harmonic 1).num = 1 := by decide +kernel
      unfold RatModZero at hd
      rw [h1] at hd
      have : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hd
      have := hp.two_le
      omega
    · rintro rfl
      have h7 : (harmonic 7).num = 363 := by decide +kernel
      unfold RatModZero at hd
      rw [h7] at hd
      have hd' : p ∣ 363 := by exact_mod_cast hd
      have hmem : p ∈ Nat.divisors 363 := Nat.mem_divisors.2 ⟨hd', by norm_num⟩
      rw [show Nat.divisors 363 = {1, 3, 11, 33, 121, 363} by decide] at hmem
      have h2 := hprim 2 (by norm_num) (by norm_num)
      have h3 := hprim 3 (by norm_num) (by norm_num)
      unfold RatModZero at h2 h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hp (by norm_num)
      · exact h2 (by decide +kernel)
      · exact h3 (by decide +kernel)
      · exact absurd hp (by norm_num)
      · exact absurd hp (by norm_num)
      · exact absurd hp (by norm_num)
  · rintro ⟨h1n, h7n⟩
    by_cases hle : n ≤ 25
    · rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (h1n rfl).elim
      · exact ⟨3, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨11, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨5, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨137, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨7, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact (h7n rfl).elim
      · exact ⟨761, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨7129, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨61, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨97, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨13, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨29, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨1049, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨41233, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨17, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨37, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨19, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨7440427, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨11167027, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨18858053, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨23, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨583859, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨577, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
      · exact ⟨109, by norm_num, by unfold RatModZero; decide +kernel,
          fun k hk hkn h => by unfold RatModZero at h; interval_cases k <;> revert h <;> decide +kernel⟩
    · by_cases hq : (n + 1).Prime
      · exact hH1 n (by omega) hq
      · exact hH2 n (by omega) hq

end OMA.R_oeis_a242223_R1

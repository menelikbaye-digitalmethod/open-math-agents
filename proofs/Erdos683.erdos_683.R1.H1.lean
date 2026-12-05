import OMAReductions.R_Erdos683_erdos_683_R1

-- Credit: @Oceanswave
/-! Pure-`ℕ` power-lifting, `k = 1` base case, and `Finset.sup` bridge (`Erdos683.erdos_683.R1.H1`). -/

open scoped Classical

private lemma prime_le_P {n k p : ℕ} (hkn : k ≤ n) (hp : p.Prime) (hdvd : p ∣ n.choose k) :
    p ≤ Erdos683.P n k := by
  unfold Erdos683.P
  have hpos : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  have hmem : p ∈ (n.choose k).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hpos⟩
  exact Finset.le_sup (f := id) hmem

theorem OMA.solution : OMA.R_Erdos683_erdos_683_R1.H1 := by
  rintro ⟨m, hm, h2⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨(1 : ℝ) / (m : ℝ), by positivity, ?_⟩
  rintro n k ⟨hk_pos, hk_half⟩
  have h2k_le : 2 * k ≤ n := by omega
  have hkn : k ≤ n := by omega
  by_cases hk1 : k = 1
  · subst hk1
    have hn2 : 2 ≤ n := by omega
    have hch : n.choose 1 = n := Nat.choose_one_right n
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : n.minFac ∣ n.choose 1 := by
      rw [hch]
      exact Nat.minFac_dvd n
    have hleP : n.minFac ≤ Erdos683.P n 1 := prime_le_P hkn hp hdvd
    have h2leP : 2 ≤ Erdos683.P n 1 := hp.two_le.trans hleP
    have h1 : min ((n - 1 + 1 : ℕ) : ℝ) (((1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (m : ℝ))) ≤ (1 : ℝ) := by
      calc min ((n - 1 + 1 : ℕ) : ℝ) (((1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (m : ℝ)))
          ≤ (((1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (m : ℝ))) := min_le_right _ _
        _ = 1 := by simp
    have h2P : (1 : ℝ) ≤ (Erdos683.P n 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ Erdos683.P n 1)
    exact h1.trans h2P
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨p, hp, hpdvd, hcase⟩ := h2 n k hk2 h2k_le
    have hleP : (p : ℝ) ≤ (Erdos683.P n k : ℝ) := by exact_mod_cast prime_le_P hkn hp hpdvd
    rcases hcase with hlin | hpow
    · have hlin_r : ((n - k + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlin
      exact (min_le_left _ _).trans (hlin_r.trans hleP)
    · have hpow_r : ((k : ℝ) ^ (m + 1 : ℕ)) ≤ ((p : ℝ) ^ (m : ℕ)) := by exact_mod_cast hpow
      have hpow_rpow :
          ((k : ℝ) ^ (m + 1 : ℕ)) ^ ((1 : ℝ) / (m : ℝ)) ≤
          ((p : ℝ) ^ (m : ℕ)) ^ ((1 : ℝ) / (m : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpow_r (by positivity)
      have hlhs : ((k : ℝ) ^ (m + 1 : ℕ)) ^ ((1 : ℝ) / (m : ℝ)) =
          (k : ℝ) ^ (1 + (1 : ℝ) / (m : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
        congr 1
        push_cast
        field_simp
      have hrhs : ((p : ℝ) ^ (m : ℕ)) ^ ((1 : ℝ) / (m : ℝ)) = (p : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
        have : (m : ℝ) * ((1 : ℝ) / (m : ℝ)) = 1 := by field_simp
        rw [this, Real.rpow_one]
      rw [hlhs, hrhs] at hpow_rpow
      exact (min_le_right _ _).trans (hpow_rpow.trans hleP)

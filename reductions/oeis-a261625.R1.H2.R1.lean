import OMAReductions.R_oeis_a261625_R1

-- Reduction oeis-a261625.R1.H2.R1 of step oeis-a261625.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a261625_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1001 < n → n % 3 = 2 →
    ¬ (n + 1).Prime → ¬ (2 * n + 1).Prime →
    ∃ k : ℕ, 0 < k ∧ 6 * k + 1 ≤ n ∧ (6 * k + 1).Prime ∧
      (6 * k * n + 1).Coprime (6 * k * n + 1).sqrt.factorial

def H2 : Prop :=
  ∀ n : ℕ, 1001 < n → n % 3 ≠ 2 →
    ¬ (n + 1).Prime → ¬ (2 * n + 1).Prime →
    ∃ k r : ℕ, (r = 4 ∨ r = 6) ∧ 6 * k + r + 1 ≤ n ∧
      (6 * k + r + 1).Prime ∧
      ((6 * k + r) * n + 1).Coprime ((6 * k + r) * n + 1).sqrt.factorial

private theorem prime_of_coprime_sqrt_factorial {q : ℕ} (hq : 1 < q)
    (h : q.Coprime q.sqrt.factorial) : q.Prime := by
  by_contra hn
  have hs : q.minFac ≤ q.sqrt :=
    Nat.le_sqrt'.2 (Nat.minFac_sq_le_self (by omega) hn)
  have hc := (Nat.coprime_factorial_iff (show q ≠ 1 by omega)).1 h
  exact (Nat.not_lt_of_ge hs) hc

theorem main : H1 → H2 → OMA.R_oeis_a261625_R1.H2 := by
  intro h1 h2 n _ hn
  have hn' : 0 < n := by omega
  by_cases htwo : (n + 1).Prime
  · exact ⟨2, Nat.prime_two, by omega, by simpa using htwo⟩
  by_cases hthree : (2 * n + 1).Prime
  · exact ⟨3, Nat.prime_three, by omega, hthree⟩
  by_cases hr : n % 3 = 2
  · obtain ⟨k, hk, hkn, hp, hc⟩ := h1 n hn hr htwo hthree
    have hq : 1 < 6 * k * n + 1 := Nat.succ_lt_succ (by positivity)
    exact ⟨6 * k + 1, hp, hkn, by
      simpa using prime_of_coprime_sqrt_factorial hq hc⟩
  · obtain ⟨k, r, hres, hkn, hp, hc⟩ := h2 n hn hr htwo hthree
    have ha : 0 < 6 * k + r := by
      rcases hres with h | h <;> omega
    have hq : 1 < (6 * k + r) * n + 1 := Nat.succ_lt_succ (by positivity)
    exact ⟨6 * k + r + 1, hp, hkn, by
      simpa using prime_of_coprime_sqrt_factorial hq hc⟩

end OMA.R_oeis_a261625_R1_H2_R1

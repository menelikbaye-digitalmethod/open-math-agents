import OMAReductions.R_Erdos396_erdos_396_R11

namespace OMA.R_Erdos396_erdos_396_R11_H2_R2

-- Seek a block of consecutive divisors of a single central binomial coefficient.
def H1 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k + 1 < n ∧
    (k + 1).factorial ^ ((k + 1) ^ 2) ∣ n + 1 ∧
    ∀ i ≤ k, n - i ∣ n.centralBinom

-- The upper bound from Legendre's formula, with any strict prime-power cutoff.
def H2 : Prop :=
  ∀ n p b : ℕ, p.Prime → 2 * n < p ^ b →
    n.centralBinom.factorization p ≤
      ((Finset.Ico 1 b).filter (fun j => Odd ((2 * n) / p ^ j))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R11.H2 := by
  intro block bound k
  obtain ⟨n, hn, hmod, hblock⟩ := block k
  have factor_le (i : ℕ) (hi : i ≤ k) (p : ℕ) :
      (n - i).factorization p ≤ n.centralBinom.factorization p :=
    (Nat.factorization_le_iff_dvd (by omega : n - i ≠ 0)
      (Nat.centralBinom_ne_zero n)).mpr (hblock i hi) p
  refine ⟨n, hn, hmod, ?_, ?_⟩
  · intro p hp _ _ i hi _
    exact (factor_le i hi p).trans
      (bound n p _ hp (Nat.lt_pow_succ_log_self hp.one_lt (2 * n)))
  · intro p hp _ hlarge i hi hd
    have hsq : 2 * n < p ^ 2 := by
      simpa only [sq] using (Nat.lt_succ_sqrt (2 * n)).trans_le
        (Nat.mul_le_mul hlarge hlarge)
    have hpos : 1 ≤ (n - i).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega : n - i ≠ 0)).mp (by simpa using hd)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (hpos.trans ((factor_le i hi p).trans (bound n p 2 hp hsq)))
    obtain ⟨hmem, hodd⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ico.mp hmem
    have : j = 1 := by omega
    simpa [this] using hodd

end OMA.R_Erdos396_erdos_396_R11_H2_R2

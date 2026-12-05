import OMAReductions.R_oeis_a386703_R1_H3_R1

-- Reduction oeis-a386703.R1.H3.R1.H2.R2 of step oeis-a386703.R1.H3.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a386703_R1_H3_R1_H2_R2

open OMA.S_oeis_a386703

/-- A squarefree odd cofactor can be tested using its prime divisors. -/
def H1 : Prop :=
  ∀ n a m : ℕ, 4096 < n → 2 ≤ a → ¬ 2 ∣ m → q n = 2 ^ a * m →
    2 ^ a ∣ p n - 1 → Squarefree m →
    ∃ l : ℕ, l.Prime ∧ l ∣ m ∧ ¬ l ∣ p n - 1

/-- If every odd prime divisor passes, test the higher prime powers. -/
def H2 : Prop :=
  ∀ n a m : ℕ, 4096 < n → 2 ≤ a → ¬ 2 ∣ m → q n = 2 ^ a * m →
    2 ^ a ∣ p n - 1 → ¬ Squarefree m →
    (∀ l : ℕ, l.Prime → l ∣ m → l ∣ p n - 1) →
    ∃ l k : ℕ, l.Prime ∧ 2 ≤ k ∧ l ^ k ∣ m ∧ ¬ l ^ k ∣ p n - 1

private theorem q_ne_zero {n : ℕ} (hn : n ≠ 0) : q n ≠ 0 := by
  classical
  unfold q
  apply Nat.ne_of_gt
  apply Finset.card_pos.mpr
  refine ⟨Nat.Partition.indiscrete n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp [Nat.Partition.indiscrete_parts hn]

theorem main : H1 → H2 → OMA.R_oeis_a386703_R1_H3_R1.H2 := by
  intro squarefree repeated n hn _ hp hq hdvd
  obtain ⟨j, hj⟩ := hdvd
  have hfull : q n ∣ p n - 1 := ⟨j, by
    calc
      p n - 1 = 4 * ((p n - 1) / 4) := by omega
      _ = (4 * (q n / 4)) * j := by rw [hj, Nat.mul_assoc]
      _ = q n * j := by rw [Nat.mul_div_cancel' hq]⟩
  obtain ⟨a, m, hm, hfactor⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (q_ne_zero (n := n) (by omega)) 2 (by decide)
  have ha : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> norm_num at hfactor <;> omega
  have htwo : 2 ^ a ∣ p n - 1 :=
    (hfactor ▸ Nat.dvd_mul_right (2 ^ a) m).trans hfull
  have hodd : m ∣ p n - 1 :=
    (hfactor ▸ Nat.dvd_mul_left m (2 ^ a)).trans hfull
  by_cases hsf : Squarefree m
  · obtain ⟨l, _, hl, hfail⟩ := squarefree n a m hn ha hm hfactor htwo hsf
    exact hfail (hl.trans hodd)
  · have hprimes : ∀ l : ℕ, l.Prime → l ∣ m → l ∣ p n - 1 :=
      fun l _ hl => hl.trans hodd
    obtain ⟨l, k, _, _, hl, hfail⟩ :=
      repeated n a m hn ha hm hfactor htwo hsf hprimes
    exact hfail (hl.trans hodd)

end OMA.R_oeis_a386703_R1_H3_R1_H2_R2

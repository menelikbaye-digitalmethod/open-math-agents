import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H1_R2

/-- In the four-singleton case, large two-adic valuation forces every
odd prime power of odd exponent at least three to be bounded. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    B < n.factorization 2 → ∀ q ∈ n.primeFactors, q ≠ 2 →
    3 ≤ n.factorization q → Odd (n.factorization q) → q ^ n.factorization q ≤ B

/-- Each odd prime power contributes an even factor in the unitary divisor sum. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ n.factorization 2 + 2

/-- Fixed-length factorizations give finitely many solutions to the
unitary abundancy product equation. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ k → n ≤ N

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2.H1 := by
  rintro ⟨B, hB⟩ hcard hfinite
  obtain ⟨N, hN⟩ := hfinite (B + 2)
  refine ⟨max N (B + 1), ?_⟩
  intro n hn hs q hq hne
  dsimp only
  intro he ho r hr _ hd
  by_cases h : B < n.factorization 2
  · have hb := hB n hn hs h q hq hne he ho
    have hp : 0 < (q ^ n.factorization q + 1) / (q + 1) := by
      apply Nat.div_pos _ (by omega)
      have hpos := (Nat.prime_of_mem_primeFactors hq).pos
      have hpow : q ^ 1 ≤ q ^ n.factorization q := Nat.pow_le_pow_right hpos (by omega)
      simp only [pow_one] at hpow
      omega
    exact (Nat.le_of_dvd hp hd).trans ((Nat.div_le_self _ _).trans
      ((Nat.succ_le_succ hb).trans (le_max_right _ _)))
  · have hc := hcard n hn
    exact (Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hr)).trans
      ((hN n hn (by omega)).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H1_R2

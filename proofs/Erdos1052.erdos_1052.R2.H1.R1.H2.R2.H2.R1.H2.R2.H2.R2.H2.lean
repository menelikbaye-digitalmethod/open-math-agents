import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R2_H2_R2

/-! A uniform exponent bound in the bounded 2-adic window. -/

open scoped BigOperators

private theorem bounded_low :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≤ 19 → n ≤ B := by
  obtain ⟨T, hT⟩ := OMA.UnitaryCoreAudit.bounded_of_external (2 ^ 19 + 1)
  refine ⟨2 ^ 19 * T, ?_⟩
  intro n hn ha
  obtain ⟨Q, hQ, _, hself, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.odd_component_data hn
  let a := n.factorization 2
  let m := if a = 0 then 1 else 1 + 2 ^ a
  have hpow : 2 ^ a ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) ha
  have hm : 0 < m := by dsimp [m]; split <;> positivity
  have hmD : m ≤ 2 ^ 19 + 1 := by dsimp [m]; split <;> omega
  change m * (∏ q ∈ Q, (1 + q)) = 2 * n at hsum
  have hd : (∏ q ∈ Q, q) ∣ m * ∏ q ∈ Q, (q + 1) := by
    rw [show (∏ q ∈ Q, (q + 1)) = ∏ q ∈ Q, (1 + q) by simp only [Nat.add_comm _ 1],
      hsum, hself]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  rw [hself]
  exact Nat.mul_le_mul hpow (hT Q id m hQ hm hmD hd)

-- Step H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H2.R2.H2.R2 (reductions/Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H2.R2.H2.R2.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R2_H2_R2.H2 := by
  obtain ⟨B, hB⟩ := bounded_low
  refine ⟨B, fun n hn => ?_⟩
  dsimp only
  intro _ ha _ q hq _ _ hd _ _
  have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hdiv := hd.trans (Nat.gcd_dvd_left _ _)
  let e := min (n.factorization q)
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (p + 1).factorization q)
  change e ≤ B
  calc
    e ≤ 2 ^ e := Nat.lt_two_pow_self.le
    _ ≤ q ^ e := Nat.pow_le_pow_left hprime.two_le e
    _ ≤ n := Nat.le_of_dvd hn.2 hdiv
    _ ≤ B := hB n hn ha


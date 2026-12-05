import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1

/-! The unitary divisor product transfers smoothness of a prime-power contribution to a bound on its base. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R1

/-- Uniform bound on odd primes of n supplied by a repeated odd-exponent block. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n q p : ℕ, Erdos1052.IsUnitaryPerfect n →
    q.Prime → q ≠ 2 → 3 ≤ n.factorization q → Odd (n.factorization q) →
    p.Prime → p ≠ 2 → p ∣ n → p ∣ 1 + q ^ n.factorization q → p ≤ B

/-- Smooth values of one plus an odd power of degree at least three have bounded base. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ q e : ℕ, q.Prime → 3 ≤ e → Odd e →
    (∀ p : ℕ, p.Prime → p ∣ 1 + q ^ e → p ≤ B) → q ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1.H2 := by
  rintro ⟨B, hB⟩ hs
  obtain ⟨M, hM⟩ := hs (max B 2)
  refine ⟨M + 1, ?_⟩
  intro n q hn hq hne hc hd
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  have hthree := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp hc
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq, (dvd_pow_self q (by decide : 3 ≠ 0)).trans hc, hn.2.ne'⟩
  have hblock : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hmem
  have hsmall := hM q _ hq hthree ho (by
    intro p hp hpd
    rcases hp.dvd_mul.mp (hpd.trans hblock) with htwo | hpn
    · exact (Nat.le_of_dvd (by decide) htwo).trans (le_max_right _ _)
    · by_cases h : p = 2
      · simp [h]
      · exact (hB n q p hn hq hne hthree ho hp h hpn hpd).trans (le_max_left _ _))
  have hle := Nat.le_of_dvd (by omega : 0 < 1 + q) hd
  have hlt : M + 1 + 1 < 2 ^ (M + 1 + 1) := Nat.lt_two_pow_self
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R1

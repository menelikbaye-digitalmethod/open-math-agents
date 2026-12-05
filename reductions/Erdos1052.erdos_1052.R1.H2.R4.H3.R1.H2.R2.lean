import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R4.H3.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R4.H3.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R2

/-- An odd exponent at least three supplies a prime divisor of the component
sum which does not already divide the linear factor. -/
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → Odd e → 3 ≤ e →
    ∃ p : ℕ, p.Prime ∧ p ∣ q ^ e + 1 ∧ ¬ p ∣ q + 1

/-- Odd prime divisors of a component sum are themselves divisors of the
unitary perfect number. -/
def H2 : Prop :=
  ∀ n q p : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → q ∣ n →
    p.Prime → p ≠ 2 → p ∣ q ^ (n.factorization q) + 1 → p ∣ n

/-- Bound the residue depth at the source of a prime-divisor relation whose
target divides the full component sum but misses its linear factor.
The congruence modulo four singles out sums from odd exponents. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n q p : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → p.Prime → p ∣ n →
    p ∣ q ^ (n.factorization q) + 1 → ¬ p ∣ q + 1 →
    4 ∣ q ^ (n.factorization q) + 1 → (q + 1).factorization 2 ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1.H2 := by
  rintro h hclosure ⟨B, hb⟩
  refine ⟨B + 1, ?_⟩
  intro n q hn hq hne hc hd
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  obtain ⟨p, hp, hps, hpl⟩ := h q _ hq hne ho
    ((hq.pow_dvd_iff_le_factorization hn.2.ne').mp hc)
  rw [Nat.add_comm 1 q] at hd
  have hfour : 4 ∣ q + 1 :=
    dvd_trans (show 2 ^ 2 ∣ 2 ^ (B + 1 + 1) from pow_dvd_pow 2 (by omega)) hd
  have hsum : q + 1 ∣ q ^ (n.factorization q) + 1 := by
    simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow q 1
  have hpne : p ≠ 2 := by
    rintro rfl
    exact hpl (dvd_trans (by decide : 2 ∣ 4) hfour)
  have hqn : q ∣ n := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) hc
  have hpn := hclosure n q p hn hq hqn hp hpne hps
  have hu := hb n q p hn hq hp hpn hps hpl (hfour.trans hsum)
  have hl := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : q + 1 ≠ 0)).mp hd
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R2

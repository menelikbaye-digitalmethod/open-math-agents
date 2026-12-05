import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1

-- For a window of length L, use L! times the product of primes in (L/2,L]
-- instead of the squared factorial alignment of PR #40765.
-- The large-prime certificate is tested only at the chosen endpoint.
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2

open scoped BigOperators

/-- Seek an aligned endpoint with certificates only for the large primes of the
window, and only at the endpoint. The extra prime factors in the alignment
are those above half the window length. -/
def H1 : Prop := ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    ∃ n : ℕ, k+2 ≤ n ∧ ((k+2).factorial *
        ∏ p ∈ (Finset.Ioc ((k+2)/2) (k+2)).filter Nat.Prime, p) ∣ n+1 ∧
      ∀ p : ℕ, p.Prime → k+2 < p →
        (n.descFactorial (k+2)).factorization p ≤ n.centralBinom.factorization p

/-- The smaller alignment still makes the quotient by the window factorial
coprime to that factorial. This depends on the finite window alone. -/
def H2 : Prop := ∀ n L : ℕ, L ≤ n →
    (L.factorial * ∏ p ∈ (Finset.Ioc (L/2) L).filter Nat.Prime, p) ∣ n+1 →
    Nat.Coprime (n.choose L) L.factorial

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1.H3 := by
  intro h1 h2 k hk hw
  obtain ⟨n, hn, ha, hl⟩ := h1 k hk hw
  have hc := h2 n (k+2) hn ha
  have hf : (k+2).factorial ∣ n.centralBinom := (dvd_trans
    (dvd_mul_right _ _) ha).trans (Nat.succ_dvd_centralBinom n)
  refine ⟨n, (Nat.factorization_prime_le_iff_dvd
    (Nat.descFactorial_pos.mpr hn).ne' (Nat.centralBinom_ne_zero n)).mp ?_⟩
  intro p hp
  by_cases hs : p ≤ k+2
  · have hunit : ¬ p ∣ n.choose (k+2) := fun hd =>
      Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd (Nat.dvd_factorial hp.pos hs) hc
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorization_mul
      (Nat.factorial_ne_zero _) (Nat.choose_pos hn).ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hunit, Nat.add_zero]
    exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
      (Nat.centralBinom_ne_zero n)).mpr hf p
  · exact hl p hp (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2

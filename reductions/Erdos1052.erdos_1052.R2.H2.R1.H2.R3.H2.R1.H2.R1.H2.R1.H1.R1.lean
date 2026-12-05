import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators

/-! Compress a prime-set witness into its excess squarefree multiplier.
Every excess prime must ascend along shifted prime divisibility until it
reaches a prime of the original cofactor. -/

def H1 : Prop :=
  ∀ (d c A : ℕ) (T : Finset ℕ), d.Prime → d ≠ 2 → d ∉ T → 0 < c →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2) → c ∣ ∏ p ∈ T, p →
    c * (1 + d) * (∏ p ∈ T, (1 + p)) = A * ∏ p ∈ T, p →
    ∃ u : ℕ, Squarefree u ∧ Nat.Coprime u (d * c) ∧
      (∀ p ∈ u.primeFactors, ∃ r ∈ (d * c).primeFactors, p < r) ∧
      c * u = ∏ p ∈ T, p ∧
      (1 + d) * (∏ p ∈ c.primeFactors, (1 + p)) *
        (∏ p ∈ u.primeFactors, (1 + p)) = A * u

def H2 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    {m' : ℕ | 3 ≤ m' ∧ Odd m' ∧ ¬ q ∣ m' ∧ Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) ∧
      let a := a₀ * m'
      k₀ ≤ a ∧ 5 ≤ a ∧ (2 ^ a + 1).factorization q = v₀ ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ d c u : ℕ, d.Prime ∧ d ≠ 2 ∧ d ≠ q ∧
        2 * q ^ j' ∣ 1 + d ∧ ordCompl[q] (2 ^ a + 1) = d * c ∧
        Squarefree u ∧ Nat.Coprime u (d * c) ∧
        (∀ p ∈ u.primeFactors, ∃ r ∈ (d * c).primeFactors, p < r) ∧
        (∀ p ∈ (c * u).primeFactors, p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        (1 + d) * (∏ p ∈ c.primeFactors, (1 + p)) *
          (∏ p ∈ u.primeFactors, (1 + p)) = (2 ^ (a + 1 - k₀) * q ^ j') * u}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro compress finite q k v j b hq hn hk hv hj hw hb hd hf
  apply (finite q k v j b hq hn hk hv hj hw hb hd hf).subset
  rintro m ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, T, hp, hn2, hneq,
    hnot, hshift, _, hall, c, hC, hdiv, he⟩
  have hc : 0 < c := by
    by_contra! hz
    have : c = 0 := by omega
    rw [this, Nat.mul_zero] at hC
    rw [hC] at hgt
    omega
  obtain ⟨u, hu, hcu, hbound, hprod, heq⟩ :=
    compress d c _ T hp hn2 hnot hc (fun p h => ⟨(hall p h).1, (hall p h).2.1⟩) hdiv he
  refine ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, c, u, hp, hn2, hneq,
    hshift, hC, hu, hcu, hbound, ?_, heq⟩
  intro p h
  obtain ⟨hpp, hpdiv, _⟩ := Nat.mem_primeFactors.mp h
  rw [hprod] at hpdiv
  obtain ⟨r, hr, hpr⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hpdiv
  have hsame := (Nat.dvd_prime (hall r hr).1).mp hpr
  rcases hsame with h | h
  · exact (hpp.ne_one h).elim
  · subst p
    exact (hall r hr).2

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

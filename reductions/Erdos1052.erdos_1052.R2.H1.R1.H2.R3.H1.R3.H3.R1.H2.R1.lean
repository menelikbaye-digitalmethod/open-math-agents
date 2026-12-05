import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R3.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R3.H3.R1.H2
-- Credit: @jannces

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1_H2_R1

/-- Uniform q-adic bound on 1 + p for the smaller of the two new primes of the
unitary perfect number m * p * r. -/
def H1 : Prop := ∀ q : ℕ, ∃ L : ℕ, ∀ m p r : ℕ, 0 < m →
  2 ≤ (m.primeFactors.filter (fun s => s ≠ 2 ∧ m.factorization s = 1)).card →
  p.Prime → r.Prime → p ≠ 2 → r ≠ 2 → p < r → ¬p ∣ m → ¬r ∣ m →
  (∏ s ∈ m.primeFactors, (1 + s ^ m.factorization s)) * (1 + p) * (1 + r) = 2 * m * p * r →
  q ∈ m.primeFactors → q ≠ 2 → 2 ≤ m.factorization q → (1 + p).factorization q ≤ L

/-- Uniform q-adic bound on 1 + r for the larger of the two new primes of the
unitary perfect number m * p * r. -/
def H2 : Prop := ∀ q : ℕ, ∃ L : ℕ, ∀ m p r : ℕ, 0 < m →
  2 ≤ (m.primeFactors.filter (fun s => s ≠ 2 ∧ m.factorization s = 1)).card →
  p.Prime → r.Prime → p ≠ 2 → r ≠ 2 → p < r → ¬p ∣ m → ¬r ∣ m →
  (∏ s ∈ m.primeFactors, (1 + s ^ m.factorization s)) * (1 + p) * (1 + r) = 2 * m * p * r →
  q ∈ m.primeFactors → q ≠ 2 → 2 ≤ m.factorization q → (1 + r).factorization q ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1.H2 := by
  intro h1 h2 q
  obtain ⟨L1, hL1⟩ := h1 q
  obtain ⟨L2, hL2⟩ := h2 q
  refine ⟨L1 + L2, ?_⟩
  intro m hm hcard U D hex hq hq2 he
  obtain ⟨t, ht, p, r, hp, hr, hp2, hr2, hpr, hpm, hrm, h1e, h2e⟩ := hex
  have hD : D = 2 * m - U := rfl
  have hU : 0 < U := Finset.prod_pos (fun s _ => by positivity)
  have htd : t ∣ 2 * m * U := Nat.dvd_of_mem_divisors ht
  have hts : t * (2 * m * U / t) = 2 * m * U := Nat.mul_div_cancel' htd
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · rw [h] at h1e; omega
    · exact h
  have hUlt : U < 2 * m := by omega
  have key : U * (1 + p) * (1 + r) = 2 * m * p * r := by
    have hDz : (D : ℤ) = 2 * m - U := by rw [hD]; push_cast [hUlt.le]; ring
    have e1 : (D : ℤ) * p = U + t := by exact_mod_cast h1e
    have e2 : (D : ℤ) * r = U + ((2 * m * U / t : ℕ) : ℤ) := by exact_mod_cast h2e
    have e3 : (t : ℤ) * ((2 * m * U / t : ℕ) : ℤ) = 2 * m * U := by exact_mod_cast hts
    have h0 : (D : ℤ) * ((D : ℤ) * p * r - U * (p + r + 1)) = 0 := by
      linear_combination ((D : ℤ) * r - U) * e1 + (t : ℤ) * e2 + e3 - (U : ℤ) * hDz
    have hD0 : (D : ℤ) ≠ 0 := by exact_mod_cast hDpos.ne'
    have h0' : (D : ℤ) * p * r - U * (p + r + 1) = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hD0
      · exact h
    have : (U : ℤ) * (1 + p) * (1 + r) = 2 * m * p * r := by
      linear_combination (-1 : ℤ) * h0' + (p : ℤ) * r * hDz
    exact_mod_cast this
  have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqp' : p ≠ q := fun h => hpm (h ▸ hqm)
  have hqr' : r ≠ q := fun h => hrm (h ▸ hqm)
  have hval : m.factorization q = U.factorization q + (1 + p).factorization q
      + (1 + r).factorization q := by
    have : (U * (1 + p) * (1 + r)).factorization q = (2 * m * p * r).factorization q := by
      rw [key]
    have n1 : U * (1 + p) ≠ 0 := Nat.mul_ne_zero hU.ne' (by omega)
    have n2 : 2 * m ≠ 0 := by omega
    have n3 : 2 * m * p ≠ 0 := Nat.mul_ne_zero n2 hp.ne_zero
    rw [Nat.factorization_mul n1 (by omega),
      Nat.factorization_mul hU.ne' (by omega),
      Nat.factorization_mul n3 hr.ne_zero,
      Nat.factorization_mul n2 hp.ne_zero,
      Nat.factorization_mul (by norm_num) hm.ne'] at this
    simp only [Finsupp.add_apply, hp.factorization, hr.factorization,
      Nat.prime_two.factorization, Finsupp.single_apply, hqp', hqr',
      Ne.symm hq2, if_false] at this
    omega
  rcases lt_or_gt_of_ne hpr with hlt | hlt
  · have a1 := hL1 m p r hm hcard hp hr hp2 hr2 hlt hpm hrm key hq hq2 he
    have a2 := hL2 m p r hm hcard hp hr hp2 hr2 hlt hpm hrm key hq hq2 he
    omega
  · have key' : U * (1 + r) * (1 + p) = 2 * m * r * p := by
      rw [show U * (1 + r) * (1 + p) = U * (1 + p) * (1 + r) by ring, key]; ring
    have a1 := hL1 m r p hm hcard hr hp hr2 hp2 hlt hrm hpm key' hq hq2 he
    have a2 := hL2 m r p hm hcard hr hp hr2 hp2 hlt hrm hpm key' hq hq2 he
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1_H2_R1

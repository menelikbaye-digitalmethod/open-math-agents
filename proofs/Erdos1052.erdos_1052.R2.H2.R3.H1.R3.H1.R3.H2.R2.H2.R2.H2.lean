import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R3.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R3.H2.R2.H2.R2
-- Credit: @shtorin
-- H2 := ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →     (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =       (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →     2 * (S.filter (fun p => p % 8 = 7)).card + S.card ≤ a + 1

/-- `v₂` of the second product is the sum of `v₂(1 + p)`, at least `1`, and at least `3` when
`p ≡ 7 (mod 8)`; the equation caps the `v₂` of both products together at `a + 1`. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R2.H2 := by
  intro c a S hc ha hS heq
  have hpodd : ∀ p ∈ S, p % 2 = 1 := by
    intro p hp
    obtain ⟨hpp, hpd⟩ := hS p hp
    refine Nat.odd_iff.mp (hpp.odd_of_ne_two ?_)
    rintro rfl
    exact hpd (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c)
  have hX : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hY : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hodd : Odd (c * ∏ p ∈ S, p) :=
    hc.mul (Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun p hp =>
      Nat.odd_iff.mpr (hpodd p hp))
  have hR : 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
  have htot : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)).factorization 2 +
      (∏ p ∈ S, (1 + p)).factorization 2 = a + 1 := by
    rw [← Finsupp.add_apply, ← Nat.factorization_mul hX hY, heq, hR,
      Nat.factorization_mul (by positivity) (by exact hodd.pos.ne'),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hodd.not_two_dvd_nat]
    simp
  have hlow : ∀ p ∈ S, 1 + 2 * (if p % 8 = 7 then 1 else 0) ≤ (1 + p).factorization 2 := by
    intro p hp
    have h1 := hpodd p hp
    split_ifs with h7
    · have h8 : 2 ^ 3 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by omega)
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h8
    · have h2 : 2 ^ 1 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by omega)
      simpa using (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h2
  have hsum : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finset_sum_apply]
  have hcount : 2 * (S.filter (fun p => p % 8 = 7)).card + S.card =
      ∑ p ∈ S, (1 + 2 * (if p % 8 = 7 then 1 else 0)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.cast_id]
    ring
  rw [hcount]
  calc ∑ p ∈ S, (1 + 2 * (if p % 8 = 7 then 1 else 0))
      ≤ ∑ p ∈ S, (1 + p).factorization 2 := Finset.sum_le_sum hlow
    _ = (∏ p ∈ S, (1 + p)).factorization 2 := hsum.symm
    _ ≤ a + 1 := by omega

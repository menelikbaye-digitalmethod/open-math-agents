import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R2

/-! Count the shifts divisible by three using the balance equation. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R2.H2 := by
  intro a P hp balance
  let T := P.filter fun q => 3 ∣ q + 1
  have shifts : 3 ^ T.card ∣ ∏ q ∈ P, (q + 1) := by
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun q (h : q ∈ T) =>
      (Finset.mem_filter.mp h).2)).trans
      (Finset.prod_dvd_prod_of_subset T P (fun q => q + 1) (Finset.filter_subset _ _))
  have divides := shifts.mul_left ((2^a+1)*2^21)
  rw [balance] at divides
  have free : ¬ 3 ∣ ∏ q ∈ P, q := by
    intro h
    obtain ⟨q, hq, d⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun q => q)).mp h
    exact (hp q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q hq).1).mp d).symm
  have nz := Finset.prod_ne_zero_iff.mpr (fun q (h : q ∈ P) => (hp q h).1.ne_zero)
  have bound := (Nat.prime_three.pow_dvd_iff_le_factorization
    (mul_ne_zero (mul_ne_zero (Nat.two_pow_pos _).ne' (by decide : (1565001 : ℕ) ≠ 0)) nz)).mp divides
  rw [Nat.factorization_mul (mul_ne_zero (Nat.two_pow_pos _).ne' (by decide)) nz,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd free, add_zero,
    Nat.factorization_mul (Nat.two_pow_pos _).ne' (by decide), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => (by decide : ¬ 3 ∣ 2)
      (Nat.prime_three.dvd_of_dvd_pow h)), zero_add] at bound
  by_contra! tooMany
  have five : 5 ≤ T.card := tooMany
  have impossible := (Nat.prime_three.pow_dvd_iff_le_factorization
    (by decide : (1565001 : ℕ) ≠ 0)).mpr (five.trans bound)
  exact (by decide : ¬ 3^5 ∣ 1565001) impossible

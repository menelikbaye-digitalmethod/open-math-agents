import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1_H2_R1

/-! The binary seed 354689 dividing 2^68+1 also occurs in @CataP97's
reduction of the 3-free branch. Here its residue, together with the
exceptional-prime condition, rules out every witness in H1. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ _ ha _ _ _ _ _ residues _ h17
  let a := padicValNat 2 n
  change a % 8 = 4 at ha
  change 17 ∣ a at h17
  have h68 : 68 ∣ a :=
    (by decide : (4 : ℕ).Coprime 17).mul_dvd_of_dvd_of_dvd ⟨a / 4, by omega⟩ h17
  obtain ⟨m, hm⟩ := h68
  have odd : Odd m := Nat.odd_iff.mpr (by omega)
  have lift : 2^68+1 ∣ 2^a+1 := by
    rw [hm, pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((2:ℕ)^68) 1
  have prime : Nat.Prime 354689 := by norm_num
  have binary : 354689 ∣ 2^a+1 := (by decide +kernel : 354689 ∣ (2:ℕ)^68+1).trans lift
  have mem : 2 ∈ n.primeFactors := by
    by_contra absent
    have zero : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp absent
    rw [Nat.factorization_def n Nat.prime_two] at zero
    change a = 0 at zero
    omega
  have component : 1 + 2^n.factorization 2 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ mem
  rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] at component
  have factor := (prime.dvd_mul.mp (binary.trans component)).resolve_left (by decide)
  have bad := (residues 354689 prime factor (by decide)).1
  exact False.elim ((by decide : ¬ ((354689:ℕ)%3=1)) bad)

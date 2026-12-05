import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R3
-- Credit: @shtorin
-- H2 :=   ∀ n p i : ℕ, Erdos1052.IsUnitaryPerfect n →     ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →     p ∈ S → n.factorization p = 2 → 31 ≤ p → p % 15 = 1 →     (∀ j ≤ i, let q := 2 ^ (j + 1) * (p - 1) + 1; q ∈ n.primeFactors ∧ q ∉ S) →     (1 + p ^ 2).factorization 2 = 1 ∧ (1 + p ^ 2) % 3 = 2 ∧ (1 + p ^ 2) % 5 = 2 ∧     i + 1 ≤ (n.primeFactors.erase 2).card ∧     (∀ j ≤ i, n.factorization (2 ^ (j + 1) * (p - 1) + 1) = 1) It lives in module OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R3 (the merged file reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R3.lean, https://github.com/lefttosolve2/open-math-agents/pull/109136).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R3.H2 := by
  intro n p i hn S hS hpS _hfp hp31 hp15 hchain
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨hp, hp2, _⟩ := (hS p).mp hpS
  have hpodd : p % 2 = 1 := (Nat.Prime.eq_one_or_self_of_dvd hp 2 |> fun h => by
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : 2 ∣ p := ⟨k, by omega⟩
      rcases h this with h | h <;> omega
    · omega)
  have hsq4 : p ^ 2 % 4 = 1 := by
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> rw [Nat.pow_mod, h]
  have hsq3 : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, (by omega : p % 3 = 1)]
  have hsq5 : p ^ 2 % 5 = 1 := by rw [Nat.pow_mod, (by omega : p % 5 = 1)]
  -- Each chain element is a prime factor of `n` other than 2, met exactly once.
  have hq : ∀ j ≤ i, 2 ^ (j + 1) * (p - 1) + 1 ∈ n.primeFactors.erase 2 ∧
      n.factorization (2 ^ (j + 1) * (p - 1) + 1) = 1 := by
    intro j hj
    have hc := hchain j hj
    dsimp only at hc
    obtain ⟨hmem, hnS⟩ := hc
    have hqp := Nat.prime_of_mem_primeFactors hmem
    have hge : p - 1 ≤ 2 ^ (j + 1) * (p - 1) := Nat.le_mul_of_pos_left _ (by positivity)
    have hq2 : 2 ^ (j + 1) * (p - 1) + 1 ≠ 2 := by omega
    refine ⟨Finset.mem_erase.mpr ⟨hq2, hmem⟩, ?_⟩
    have hnsq : ¬ (2 ^ (j + 1) * (p - 1) + 1) ^ 2 ∣ n := fun h => hnS ((hS _).mpr ⟨hqp, hq2, h⟩)
    rw [Nat.Prime.pow_dvd_iff_le_factorization hqp hn0] at hnsq
    have h1 : 1 ≤ n.factorization (2 ^ (j + 1) * (p - 1) + 1) :=
      (Nat.Prime.dvd_iff_one_le_factorization hqp hn0).mp (Nat.dvd_of_mem_primeFactors hmem)
    omega
  refine ⟨?_, by omega, by omega, ?_, fun j hj => (hq j hj).2⟩
  · -- `1 + p ^ 2 = 2 * m` with `m` odd.
    have hm : 1 + p ^ 2 = 2 * ((1 + p ^ 2) / 2) := by omega
    have hmodd : ¬ 2 ∣ (1 + p ^ 2) / 2 := by omega
    rw [hm, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hmodd]
  · have hinj : Set.InjOn (fun j => 2 ^ (j + 1) * (p - 1) + 1) (Finset.range (i + 1) : Set ℕ) := by
      intro a _ b _ hab
      simp only at hab
      have h1 : 2 ^ (a + 1) = 2 ^ (b + 1) :=
        Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) (by omega)
      have := Nat.pow_right_injective (le_refl 2) h1
      omega
    have := Finset.card_le_card_of_injOn (fun j => 2 ^ (j + 1) * (p - 1) + 1)
      (fun j hj => (hq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1) hinj
    simpa using this

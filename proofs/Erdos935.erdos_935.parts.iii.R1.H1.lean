import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1

-- Credit: @Oceanswave
/-! Primorial reduction of Erdős Problem 935(iii) to `ℓ = 2` (`Erdos935.erdos_935.parts.iii.R1.H1`). -/

open Filter
open scoped Classical

private lemma B_two_ne_zero (m : ℕ) : Erdos367.B 2 m ≠ 0 := by
  unfold Erdos367.B
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hp_mem : p ∈ m.factorization.support := (Finset.mem_filter.mp hp).1
  have hp_prime : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp_mem)
  exact pow_ne_zero _ hp_prime.ne_zero

private lemma B_two_factorization (m p : ℕ) :
    (Erdos367.B 2 m).factorization p =
      if 2 ≤ m.factorization p then m.factorization p else 0 := by
  unfold Erdos367.B
  rw [Nat.factorization_prod]
  · simp only [Finsupp.finset_sum_apply]
    have hterm : ∀ q ∈ m.factorization.support.filter (fun i => 2 ≤ m.factorization i),
        (q ^ m.factorization q).factorization p =
          if q = p then m.factorization p else 0 := by
      intro q hq
      have hq_supp : q ∈ m.factorization.support := (Finset.mem_filter.mp hq).1
      have hq_prime : Nat.Prime q :=
        Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq_supp)
      rw [hq_prime.factorization_pow, Finsupp.single_apply]
      split_ifs with hqp
      · subst hqp; rfl
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem h2 h2
    · rfl
    · exact False.elim (h2 (Finset.mem_filter.mp hmem).2)
    · exfalso; apply hmem
      refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), h2⟩
    · rfl
  · intro q hq
    have hq_supp : q ∈ m.factorization.support := (Finset.mem_filter.mp hq).1
    have hq_prime : Nat.Prime q :=
      Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq_supp)
    exact pow_ne_zero _ hq_prime.ne_zero

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R1.H1 := by
  intro h2 ℓ hℓ
  let P : ℕ := ∏ p ∈ (Finset.Icc 1 ℓ).filter Nat.Prime, p
  have hP_pos : 0 < P := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hP_fac : ∀ p : ℕ, Nat.Prime p → p ≤ ℓ → P.factorization p = 1 := by
    intro p hp hpℓ
    dsimp only [P]
    rw [Nat.factorization_prod]
    · simp only [Finsupp.finset_sum_apply]
      have hterm : ∀ q ∈ (Finset.Icc 1 ℓ).filter Nat.Prime,
          q.factorization p = if q = p then 1 else 0 := by
        intro q hq
        rw [(Finset.mem_filter.mp hq).2.factorization, Finsupp.single_apply]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpℓ⟩, hp⟩)]
    · intro q hq; exact (Finset.mem_filter.mp hq).2.ne_zero
  let C : ℝ := (P : ℝ) * (2 : ℝ) ^ (ℓ - 2)
  have hupper : Tendsto
      (fun n : ℕ => C * (((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ) / (n : ℝ) ^ 3))
      atTop (nhds 0) := by
    simpa [mul_zero] using h2.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hupper
  filter_upwards [eventually_ge_atTop (max ℓ 1)] with n hn
  have hnℓ : ℓ ≤ n := le_trans (le_max_left ℓ 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right ℓ 1) hn
  let A : ℕ := ∏ m ∈ Finset.Icc n (n + 2), m
  let B : ℕ := ∏ m ∈ Finset.Icc (n + 3) (n + ℓ), m
  have hA_pos : 0 < A := Finset.prod_pos fun m hm => by have := (Finset.mem_Icc.mp hm).1; omega
  have hB_pos : 0 < B := Finset.prod_pos fun m hm => by have := (Finset.mem_Icc.mp hm).1; omega
  have hsplit : (∏ m ∈ Finset.Icc n (n + ℓ), m) = A * B := by
    have hunion : Finset.Icc n (n + ℓ) = Finset.Icc n (n + 2) ∪ Finset.Icc (n + 3) (n + ℓ) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc n (n + 2)) (Finset.Icc (n + 3) (n + ℓ)) := by
      refine Finset.disjoint_left.mpr fun m hm1 hm2 => ?_
      have := (Finset.mem_Icc.mp hm1).2
      have := (Finset.mem_Icc.mp hm2).1
      omega
    rw [hunion, Finset.prod_union hdisj]
  have hdvd : Erdos367.B 2 (A * B) ∣ P * Erdos367.B 2 A * B := by
    have hrhs_ne : P * Erdos367.B 2 A * B ≠ 0 :=
      mul_ne_zero (mul_ne_zero hP_pos.ne' (B_two_ne_zero A)) hB_pos.ne'
    rw [← Nat.factorization_le_iff_dvd (B_two_ne_zero _) hrhs_ne]
    intro p
    have hAB_fac : (A * B).factorization p = A.factorization p + B.factorization p := by
      rw [Nat.factorization_mul hA_pos.ne' hB_pos.ne', Finsupp.add_apply]
    have hRHS_fac : (P * Erdos367.B 2 A * B).factorization p =
        P.factorization p + (Erdos367.B 2 A).factorization p + B.factorization p := by
      rw [Nat.factorization_mul (mul_ne_zero hP_pos.ne' (B_two_ne_zero A)) hB_pos.ne',
        Nat.factorization_mul hP_pos.ne' (B_two_ne_zero A),
        Finsupp.add_apply, Finsupp.add_apply]
    rw [B_two_factorization, hAB_fac, hRHS_fac, B_two_factorization]
    by_cases hp : Nat.Prime p
    · split_ifs with h2ab hA2
      · omega
      · by_cases hA0 : A.factorization p = 0
        · omega
        · have hA1 : A.factorization p = 1 := by omega
          have hB1 : 1 ≤ B.factorization p := by omega
          have hpA : p ∣ A := Nat.dvd_of_factorization_pos (by omega)
          have hpB : p ∣ B := Nat.dvd_of_factorization_pos (by omega)
          obtain ⟨a, ha, hpa⟩ := hp.prime.exists_mem_finset_dvd hpA
          obtain ⟨b, hb, hpb⟩ := hp.prime.exists_mem_finset_dvd hpB
          have haI := Finset.mem_Icc.mp ha
          have hbI := Finset.mem_Icc.mp hb
          have hpℓ : p ≤ ℓ := by
            have hsub : p ∣ b - a := Nat.dvd_sub hpb hpa
            have hle := Nat.le_of_dvd (by omega) hsub
            omega
          rw [hP_fac p hp hpℓ]
          omega
      · omega
      · omega
    · rw [Nat.factorization_eq_zero_of_not_prime A hp, Nat.factorization_eq_zero_of_not_prime B hp]
      simp
  have hB_le : B ≤ (2 * n) ^ (ℓ - 2) := by
    calc B = ∏ m ∈ Finset.Icc (n + 3) (n + ℓ), m := rfl
      _ ≤ ∏ _m ∈ Finset.Icc (n + 3) (n + ℓ), (2 * n) := by
          refine Finset.prod_le_prod' fun m hm => ?_
          have := (Finset.mem_Icc.mp hm).2
          omega
      _ = (2 * n) ^ (Finset.Icc (n + 3) (n + ℓ)).card := Finset.prod_const _
      _ = (2 * n) ^ (ℓ - 2) := by
          rw [Nat.card_Icc]
          congr 1; omega
  have hnat_le : Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) ≤
      P * Erdos367.B 2 A * (2 * n) ^ (ℓ - 2) := by
    rw [hsplit]
    have h1 := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hP_pos (Nat.pos_of_ne_zero (B_two_ne_zero A))) hB_pos) hdvd
    exact h1.trans (Nat.mul_le_mul_left _ hB_le)
  have hreal_le : ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) ≤
      C * ((Erdos367.B 2 A : ℕ) : ℝ) * (n : ℝ) ^ (ℓ - 2) := by
    have h1 : ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) ≤
        ((P * Erdos367.B 2 A * (2 * n) ^ (ℓ - 2) : ℕ) : ℝ) := by exact_mod_cast hnat_le
    have h2 : ((P * Erdos367.B 2 A * (2 * n) ^ (ℓ - 2) : ℕ) : ℝ) =
        C * ((Erdos367.B 2 A : ℕ) : ℝ) * (n : ℝ) ^ (ℓ - 2) := by
      dsimp only [C]
      push_cast
      rw [mul_pow]
      ring
    linarith
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow_split : (n : ℝ) ^ (ℓ + 1) = (n : ℝ) ^ 3 * (n : ℝ) ^ (ℓ - 2) := by
    rw [← pow_add]
    congr 1; omega
  rw [div_le_iff₀ (pow_pos hn_posR (ℓ + 1)), hpow_split]
  have hEq : C * (((Erdos367.B 2 A : ℕ) : ℝ) / (n : ℝ) ^ 3) * ((n : ℝ) ^ 3 * (n : ℝ) ^ (ℓ - 2)) =
      C * ((Erdos367.B 2 A : ℕ) : ℝ) * (n : ℝ) ^ (ℓ - 2) := by
    have hne : (n : ℝ) ^ 3 ≠ 0 := (pow_pos hn_posR 3).ne'
    field_simp [hne]
  linarith

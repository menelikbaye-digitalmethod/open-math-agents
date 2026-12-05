import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R3

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3.H3.R3.H1`

Establishes the progression square-sieve bound for prime squares `p ^ 2` (`p > B`)
dividing `(M * (t + 1) - 1) - i` (`i ≤ m`, `t < T`, `M = B! ^ (m + 1)`):
1. Every such prime satisfies `p ≤ Nat.sqrt (M * T)` and `Nat.Coprime (p ^ 2) M`.
2. For fixed `(i, p)`, the congruence `M * (t + 1) ≡ i + 1 [MOD p ^ 2]` has at most
   `T / p ^ 2 + 1` solutions `t < T`.
3. Summing over `p ∈ (B, Nat.sqrt (M * T)]` gives `∑ T / p ^ 2 ≤ T / B` by telescoping
   `1 / (k + 1) ^ 2 ≤ 1 / k - 1 / (k + 1)`, and at most `Nat.sqrt (M * T)` primes.
-/

open scoped Classical BigOperators

private lemma sum_inv_sq_le (B d : ℕ) (hB : 0 < B) :
    ∑ j ∈ Finset.range d, ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) ≤ (1 : ℚ) / (B : ℚ) := by
  have htel : ∀ k : ℕ,
      ∑ j ∈ Finset.range k,
        ((1 : ℚ) / ((B + j : ℕ) : ℚ) - (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ)) =
        (1 : ℚ) / (B : ℚ) - (1 : ℚ) / ((B + k : ℕ) : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : ((B + (k + 1) : ℕ) : ℚ) = ((B + k + 1 : ℕ) : ℚ) := by
        push_cast; ring
      rw [hcast]
      ring
  have hstep : ∀ j ∈ Finset.range d,
      (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2 ≤
        (1 : ℚ) / ((B + j : ℕ) : ℚ) - (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) := by
    intro j _
    have ha : (0 : ℚ) < ((B + j : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < B + j)
    have hb : (0 : ℚ) < ((B + j + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < B + j + 1)
    have hdiff : ((B + j + 1 : ℕ) : ℚ) - ((B + j : ℕ) : ℚ) = 1 := by push_cast; ring
    have hle : ((B + j : ℕ) : ℚ) ≤ ((B + j + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : B + j ≤ B + j + 1)
    rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one, hdiff]
    exact one_div_le_one_div_of_le (mul_pos ha hb) (by nlinarith)
  calc ∑ j ∈ Finset.range d, ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2)
      ≤ ∑ j ∈ Finset.range d,
          ((1 : ℚ) / ((B + j : ℕ) : ℚ) - (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ)) :=
        Finset.sum_le_sum hstep
    _ = (1 : ℚ) / (B : ℚ) - (1 : ℚ) / ((B + d : ℕ) : ℚ) := htel d
    _ ≤ (1 : ℚ) / (B : ℚ) := by
        have hpos : (0 : ℚ) ≤ (1 : ℚ) / ((B + d : ℕ) : ℚ) := by positivity
        linarith

private lemma sum_div_sq_le (T B S : ℕ) (hB : 0 < B) :
    ∑ k ∈ Finset.Ioc B S, T / k ^ 2 ≤ T / B := by
  by_cases hBS : S ≤ B
  · have hE : Finset.Ioc B S = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hE, Finset.sum_empty]
    exact Nat.zero_le _
  · have hBS' : B < S := by omega
    let d := S - B
    have hbij : ∑ k ∈ Finset.Ioc B S, T / k ^ 2 =
        ∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2 := by
      refine Finset.sum_nbij (fun k => k - B - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ioc] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_coe, Finset.mem_Ioc] at hk₁ hk₂
        dsimp only at heq
        omega
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_range] at hj
        refine ⟨B + j + 1, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_Ioc]; omega
        · dsimp only; omega
      · intro k hk
        rw [Finset.mem_Ioc] at hk
        congr 1
        have : B + (k - B - 1) + 1 = k := by omega
        rw [this]
    have hq_le : ((∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2 : ℕ) : ℚ) ≤
        (T : ℚ) / (B : ℚ) := by
      calc ((∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2 : ℕ) : ℚ)
          = ∑ j ∈ Finset.range d, ((T / (B + j + 1) ^ 2 : ℕ) : ℚ) := by push_cast; rfl
        _ ≤ ∑ j ∈ Finset.range d, (T : ℚ) * ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [mul_one_div]
            have hden : (0 : ℚ) < ((B + j + 1 : ℕ) : ℚ) ^ 2 := by
              have : (0 : ℚ) < ((B + j + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < B + j + 1)
              positivity
            rw [le_div_iff₀ hden]
            have hnat : (T / (B + j + 1) ^ 2) * (B + j + 1) ^ 2 ≤ T :=
              Nat.div_mul_le_self T ((B + j + 1) ^ 2)
            exact_mod_cast hnat
        _ = (T : ℚ) * ∑ j ∈ Finset.range d, ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (T : ℚ) * ((1 : ℚ) / (B : ℚ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le B d hB) (Nat.cast_nonneg T)
        _ = (T : ℚ) / (B : ℚ) := by ring
    have hB_pos_q : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
    have hmul_q : (((∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2) * B : ℕ) : ℚ) ≤ (T : ℚ) := by
      rw [Nat.cast_mul]
      exact (le_div_iff₀ hB_pos_q).mp hq_le
    have hmul_nat : (∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2) * B ≤ T := by
      exact_mod_cast hmul_q
    rw [hbij]
    exact (Nat.le_div_iff_mul_le hB).mpr hmul_nat

private lemma card_sq_dvd_le {M T q i : ℕ} (hcop : q.Coprime M) (hi : i + 1 ≤ M) :
    ((Finset.range T).filter (fun t => q ∣ (M * (t + 1) - 1) - i)).card ≤ T / q + 1 := by
  rw [← Finset.card_range (T / q + 1)]
  refine Finset.card_le_card_of_injOn (fun t => t / q) ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt ht.1))
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
    have hle1 : i + 1 ≤ M * (t₁ + 1) := hi.trans (Nat.le_mul_of_pos_right M (Nat.succ_pos t₁))
    have hle2 : i + 1 ≤ M * (t₂ + 1) := hi.trans (Nat.le_mul_of_pos_right M (Nat.succ_pos t₂))
    have hd1 : q ∣ M * (t₁ + 1) - (i + 1) := by
      have : (M * (t₁ + 1) - 1) - i = M * (t₁ + 1) - (i + 1) := by omega
      exact this ▸ ht₁.2
    have hd2 : q ∣ M * (t₂ + 1) - (i + 1) := by
      have : (M * (t₂ + 1) - 1) - i = M * (t₂ + 1) - (i + 1) := by omega
      exact this ▸ ht₂.2
    have hm1 : M * (t₁ + 1) ≡ i + 1 [MOD q] :=
      ((Nat.modEq_iff_dvd' hle1).mpr hd1).symm
    have hm2 : M * (t₂ + 1) ≡ i + 1 [MOD q] :=
      ((Nat.modEq_iff_dvd' hle2).mpr hd2).symm
    have hmt : M * (t₁ + 1) ≡ M * (t₂ + 1) [MOD q] := hm1.trans hm2.symm
    have hadd : t₁ + 1 ≡ t₂ + 1 [MOD q] := hmt.cancel_left_of_coprime hcop
    have hmod : t₁ % q = t₂ % q := Nat.ModEq.add_right_cancel' 1 hadd
    dsimp only at heq
    rw [← Nat.div_add_mod t₁ q, ← Nat.div_add_mod t₂ q, heq, hmod]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R3.H1 := by
  intro m B T hB
  dsimp only
  set M := B.factorial ^ (m + 1)
  by_cases hT0 : T = 0
  · subst hT0; simp
  have hBpos : 0 < B := by omega
  have hB_le_fac : B ≤ B.factorial := Nat.self_le_factorial B
  have hB_le_M : B ≤ M := by
    calc B ≤ B.factorial := hB_le_fac
      _ = B.factorial ^ 1 := (pow_one _).symm
      _ ≤ B.factorial ^ (m + 1) := Nat.pow_le_pow_right (Nat.factorial_pos B) (Nat.succ_pos m)
  let S := Nat.sqrt (M * T)
  let P := (Finset.Ioc B S).filter Nat.Prime
  let LHS := (Finset.range T).filter (fun t =>
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ m, p ^ 2 ∣ (M * (t + 1) - 1) - i)
  have hsub : LHS ⊆ (Finset.range (m + 1)).biUnion fun i =>
      P.biUnion fun p => (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i) := by
    intro t ht
    simp only [LHS, Finset.mem_filter, Finset.mem_range] at ht
    rcases ht with ⟨htT, p, hp, hBp, i, him, hdvd⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    have hval_pos : 0 < (M * (t + 1) - 1) - i := by
      have h1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      omega
    have hval_le : (M * (t + 1) - 1) - i ≤ M * T := by
      have h1 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
      omega
    have hp2_le : p ^ 2 ≤ M * T := (Nat.le_of_dvd hval_pos hdvd).trans hval_le
    have hp_le_S : p ≤ S := Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)
    have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBp, hp_le_S⟩, hp⟩
    refine Finset.mem_biUnion.mpr ⟨p, hpP, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htT, hdvd⟩
  have hinner : ∀ i ∈ Finset.range (m + 1),
      (P.biUnion fun p =>
        (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤
        T / B + S + 1 := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hiM : i + 1 ≤ M := by omega
    calc (P.biUnion fun p =>
            (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card
        ≤ ∑ p ∈ P, ((Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P, (T / p ^ 2 + 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := Finset.mem_filter.mp hp
          have hIoc := Finset.mem_Ioc.mp hp'.1
          have hprime : p.Prime := hp'.2
          have hnotdvd_fac : ¬ p ∣ B.factorial := fun hd => by
            have := hprime.dvd_factorial.mp hd
            omega
          have hnotdvd_M : ¬ p ∣ M := fun hd =>
            hnotdvd_fac (hprime.dvd_of_dvd_pow hd)
          have hcop : (p ^ 2).Coprime M :=
            Nat.Coprime.pow_left 2 (hprime.coprime_iff_not_dvd.mpr hnotdvd_M)
          exact card_sq_dvd_le hcop hiM
      _ = (∑ p ∈ P, T / p ^ 2) + P.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ (∑ k ∈ Finset.Ioc B S, T / k ^ 2) + (Finset.Ioc B S).card := by
          refine Nat.add_le_add ?_ (Finset.card_filter_le _ _)
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ T / B + S := by
          have h1 := sum_div_sq_le T B S hBpos
          have h2 : (Finset.Ioc B S).card ≤ S := by rw [Nat.card_Ioc]; omega
          omega
      _ ≤ T / B + S + 1 := Nat.le_succ _
  have hres : LHS.card ≤ (m + 1) * (T / B + S + 1) := by
    calc LHS.card
        ≤ ((Finset.range (m + 1)).biUnion fun i =>
            P.biUnion fun p =>
              (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ Finset.range (m + 1),
            (P.biUnion fun p =>
              (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (m + 1), (T / B + S + 1) := Finset.sum_le_sum hinner
      _ = (m + 1) * (T / B + S + 1) := by simp
  convert hres

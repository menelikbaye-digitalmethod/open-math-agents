import OMAStatements.S_mo_481790

open OMA.S_mo_481790
open scoped BigOperators Matrix

private lemma degree_pos (n : ℕ) (i : Fin n) : 0 < degree n i := by
  unfold degree
  split_ifs <;> norm_num

private lemma degree_le_two (n : ℕ) (i : Fin n) : degree n i ≤ 2 := by
  unfold degree
  split_ifs <;> norm_num

private lemma degree_ge_one (n : ℕ) (i : Fin n) : 1 ≤ degree n i := by
  unfold degree
  split_ifs <;> norm_num

private lemma stationary_nonneg (n : ℕ) (i : Fin n) : 0 ≤ stationary n i := by
  unfold stationary
  exact div_nonneg (degree_pos n i).le (by positivity)

private lemma transition_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ transition n i j := by
  unfold transition
  split_ifs
  · exact inv_nonneg.mpr (degree_pos n i).le
  · exact le_rfl

private lemma transition_le_inv_degree (n : ℕ) (i j : Fin n) :
    transition n i j ≤ (degree n i)⁻¹ := by
  unfold transition
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr (degree_pos n i).le

private lemma transition_row_sum (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ∑ j : Fin n, transition n i j = 1 := by
  by_cases hi0 : i.val = 0
  · rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp [transition, degree, hi0]
    · intro j _ hj
      have hne : j.val ≠ 1 := fun h => hj (Fin.ext h)
      have hnot : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
      simp [transition, hnot]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · by_cases hin : i.val + 1 = n
    · rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
      · have h1 : (n - 2) + 1 = i.val := by omega
        simp [transition, degree, hin, h1]
      · intro j _ hj
        have hne : j.val ≠ n - 2 := fun h => hj (Fin.ext h)
        have hnot : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
        simp [transition, hnot]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · let j1 : Fin n := ⟨i.val - 1, by omega⟩
      let j2 : Fin n := ⟨i.val + 1, by omega⟩
      have hj12 : j1 ≠ j2 := by
        intro h
        have := congrArg Fin.val h
        dsimp [j1, j2] at this
        omega
      rw [← Finset.sum_subset (Finset.subset_univ ({j1, j2} : Finset (Fin n)))]
      · rw [Finset.sum_pair hj12]
        have hd : degree n i = 2 := by simp [degree, hi0, hin]
        have h1 : transition n i j1 = (2 : ℝ)⁻¹ := by
          have : j1.val + 1 = i.val := by simp [j1]; omega
          simp [transition, hd, this]
        have h2 : transition n i j2 = (2 : ℝ)⁻¹ := by
          have : i.val + 1 = j2.val := by simp [j2]
          simp [transition, hd, this]
        rw [h1, h2]
        norm_num
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hne1 : j.val ≠ i.val - 1 := fun h => hj.1 (Fin.ext h)
        have hne2 : j.val ≠ i.val + 1 := fun h => hj.2 (Fin.ext h)
        have hnot : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
        simp [transition, hnot]

private lemma pow_nonneg_entry (n : ℕ) (t : ℕ) (i j : Fin n) :
    0 ≤ ((transition n) ^ t) i j := by
  induction t generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (transition_nonneg n k j)

private lemma pow_row_sum (n : ℕ) (hn : 2 ≤ n) (t : ℕ) (i : Fin n) :
    ∑ j : Fin n, ((transition n) ^ t) i j = 1 := by
  induction t generalizing i with
  | zero =>
    simp [Matrix.one_apply]
  | succ t ih =>
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, transition_row_sum n hn, mul_one]
    exact ih i

private lemma pow_parity (n : ℕ) (t : ℕ) (i j : Fin n)
    (h : (i.val + j.val) % 2 ≠ t % 2) :
    ((transition n) ^ t) i j = 0 := by
  induction t generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      omega
    · rfl
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val + 1 = j.val ∨ j.val + 1 = k.val
    · rw [ih i k (by omega), zero_mul]
    · simp [transition, hk]

private lemma sum_degree_parity (n : ℕ) (hn : 2 ≤ n) (b : ℕ) (hb : b < 2) :
    ∑ j : Fin n, (if j.val % 2 = b then degree n j else 0) = (n - 1 : ℕ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases hb' with rfl | rfl <;> simp [Fin.sum_univ_two, degree]
  | succ n hn ih =>
    rw [Fin.sum_univ_castSucc]
    let prev : Fin n := ⟨n - 1, by omega⟩
    have hlast : degree (n + 1) (Fin.last n) = 1 := by
      simp [degree]
    have hcast : ∀ j : Fin n,
        degree (n + 1) j.castSucc =
          degree n j + if j = prev then 1 else 0 := by
      intro j
      by_cases hj : j = prev
      · rw [hj]
        have h1 : n - 1 ≠ 0 := by omega
        have h2 : (n - 1) + 1 = n := by omega
        simp [degree, prev, h1, h2]
        norm_num
      · have hjlt : j.val < n := j.isLt
        have hjval : j.val + 1 ≠ n := by
          intro h
          exact hj (Fin.ext (by dsimp [prev]; omega))
        have hjn : j.val ≠ n := Nat.ne_of_lt hjlt
        simp [degree, hj, hjval, hjn]
    have hsum1 :
        ∑ j : Fin n, (if j.castSucc.val % 2 = b then degree (n + 1) j.castSucc else 0) =
          (∑ j : Fin n, if j.val % 2 = b then degree n j else 0) +
          (if (n - 1) % 2 = b then (1 : ℝ) else 0) := by
      have hterm : ∀ j : Fin n,
          (if j.castSucc.val % 2 = b then degree (n + 1) j.castSucc else 0) =
            (if j.val % 2 = b then degree n j else 0) +
            (if j = prev then (if (n - 1) % 2 = b then (1 : ℝ) else 0) else 0) := by
        intro j
        rw [Fin.val_castSucc, hcast j]
        by_cases h1 : j.val % 2 = b <;> by_cases h2 : j = prev
        · rw [if_pos h1, if_pos h1, if_pos h2, if_pos h2]
          have h1' : (n - 1) % 2 = b := by rw [h2] at h1; exact h1
          rw [if_pos h1']
        · rw [if_pos h1, if_pos h1, if_neg h2, if_neg h2, add_zero]
        · rw [if_neg h1, if_neg h1, if_pos h2]
          have h1' : (n - 1) % 2 ≠ b := by rw [h2] at h1; exact h1
          rw [if_neg h1', add_zero]
        · rw [if_neg h1, if_neg h1, if_neg h2, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single prev]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, ih, hlast, Fin.val_last]
    have hpar : (if (n - 1) % 2 = b then (1 : ℝ) else 0) + (if n % 2 = b then 1 else 0) = 1 := by
      by_cases h1 : (n - 1) % 2 = b
      · have h2 : n % 2 ≠ b := by omega
        simp [h1, h2]
      · have h2 : n % 2 = b := by omega
        simp [h1, h2]
    have hnat : ((n - 1 : ℕ) : ℝ) + 1 = ((n + 1 - 1 : ℕ) : ℝ) := by
      have : n - 1 + 1 = n + 1 - 1 := by omega
      exact_mod_cast this
    linarith

private lemma sum_stationary_parity (n : ℕ) (hn : 2 ≤ n) (b : ℕ) (hb : b < 2) :
    ∑ j : Fin n, (if j.val % 2 = b then stationary n j else 0) = 1 / 2 := by
  have hterm : ∀ j : Fin n,
      (if j.val % 2 = b then stationary n j else 0) =
        (if j.val % 2 = b then degree n j else 0) / (2 * (n - 1 : ℕ)) := by
    intro j
    split_ifs <;> simp [stationary]
  simp_rw [hterm, ← Finset.sum_div, sum_degree_parity n hn b hb]
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn1]

private lemma sum_stationary (n : ℕ) (hn : 2 ≤ n) :
    ∑ j : Fin n, stationary n j = 1 := by
  have hsplit : ∀ j : Fin n,
      stationary n j =
        (if j.val % 2 = 0 then stationary n j else 0) +
        (if j.val % 2 = 1 then stationary n j else 0) := by
    intro j
    by_cases h0 : j.val % 2 = 0
    · simp [h0]
    · have h1 : j.val % 2 = 1 := by omega
      simp [h1]
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
  rw [sum_stationary_parity n hn 0 (by omega), sum_stationary_parity n hn 1 (by omega)]
  norm_num

private lemma transition_sq_le (n : ℕ) (hn : 4 ≤ n) (i j : Fin n) :
    ((transition n) ^ 2) i j ≤ 3 / 4 := by
  rw [pow_two, Matrix.mul_apply]
  by_cases hi0 : i.val = 0
  · rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · have ht1 : transition n i ⟨1, by omega⟩ = 1 := by
        simp [transition, degree, hi0]
      have hd1 : degree n ⟨1, by omega⟩ = 2 := by
        have h1 : (1 : ℕ) + 1 ≠ n := by omega
        simp [degree, h1]
      rw [ht1, one_mul]
      calc transition n ⟨1, by omega⟩ j
          ≤ (degree n ⟨1, by omega⟩)⁻¹ := transition_le_inv_degree n _ j
        _ = 1 / 2 := by rw [hd1]; norm_num
        _ ≤ 3 / 4 := by norm_num
    · intro k _ hk
      have hne : k.val ≠ 1 := fun h => hk (Fin.ext h)
      have hnot : ¬ (i.val + 1 = k.val ∨ k.val + 1 = i.val) := by omega
      have h0 : transition n i k = 0 := by simp [transition, hnot]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hin : i.val + 1 = n
    · rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
      · have h1 : (n - 2) + 1 = i.val := by omega
        have ht1 : transition n i ⟨n - 2, by omega⟩ = 1 := by
          simp [transition, degree, hin, h1]
        have hd1 : degree n ⟨n - 2, by omega⟩ = 2 := by
          have ha : n - 2 ≠ 0 := by omega
          have hb : (n - 2) + 1 ≠ n := by omega
          simp [degree, ha, hb]
        rw [ht1, one_mul]
        calc transition n ⟨n - 2, by omega⟩ j
            ≤ (degree n ⟨n - 2, by omega⟩)⁻¹ := transition_le_inv_degree n _ j
          _ = 1 / 2 := by rw [hd1]; norm_num
          _ ≤ 3 / 4 := by norm_num
      · intro k _ hk
        have hne : k.val ≠ n - 2 := fun h => hk (Fin.ext h)
        have hnot : ¬ (i.val + 1 = k.val ∨ k.val + 1 = i.val) := by omega
        have h0 : transition n i k = 0 := by simp [transition, hnot]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · let k1 : Fin n := ⟨i.val - 1, by omega⟩
      let k2 : Fin n := ⟨i.val + 1, by omega⟩
      have hk12 : k1 ≠ k2 := by
        intro h
        have := congrArg Fin.val h
        dsimp [k1, k2] at this
        omega
      rw [← Finset.sum_subset (Finset.subset_univ ({k1, k2} : Finset (Fin n)))]
      · rw [Finset.sum_pair hk12]
        have hdi : degree n i = 2 := by simp [degree, hi0, hin]
        have ht1 : transition n i k1 = 1 / 2 := by
          have : k1.val + 1 = i.val := by simp [k1]; omega
          simp [transition, hdi, this]
        have ht2 : transition n i k2 = 1 / 2 := by
          have : i.val + 1 = k2.val := by simp [k2]
          simp [transition, hdi, this]
        rw [ht1, ht2]
        have hle1 : transition n k1 j ≤ (degree n k1)⁻¹ := transition_le_inv_degree n k1 j
        have hle2 : transition n k2 j ≤ (degree n k2)⁻¹ := transition_le_inv_degree n k2 j
        have hinv1 : (degree n k1)⁻¹ ≤ 1 := by
          simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1) (degree_ge_one n k1)
        have hinv2 : (degree n k2)⁻¹ ≤ 1 := by
          simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1) (degree_ge_one n k2)
        by_cases hi1 : i.val = 1
        · have hd2 : degree n k2 = 2 := by
            have ha : k2.val ≠ 0 := by simp [k2]
            have hb : k2.val + 1 ≠ n := by simp [k2]; omega
            simp [degree, ha, hb]
          rw [hd2] at hle2
          linarith
        · have hd1 : degree n k1 = 2 := by
            have ha : k1.val ≠ 0 := by simp [k1]; omega
            have hb : k1.val + 1 ≠ n := by simp [k1]; omega
            simp [degree, ha, hb]
          rw [hd1] at hle1
          linarith
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hne1 : k.val ≠ i.val - 1 := fun h => hk.1 (Fin.ext h)
        have hne2 : k.val ≠ i.val + 1 := fun h => hk.2 (Fin.ext h)
        have hnot : ¬ (i.val + 1 = k.val ∨ k.val + 1 = i.val) := by omega
        have h0 : transition n i k = 0 := by simp [transition, hnot]
        rw [h0, zero_mul]

theorem OMA.solution : type_of% @OMA.S_mo_481790.main := by
  constructor
  · intro n hn t
    let b := t % 2
    let b' := 1 - t % 2
    have hpt : ∀ j : Fin n,
        (if j.val % 2 = b then ((transition n) ^ t) ⟨0, by omega⟩ j - stationary n j else 0) +
        (if j.val % 2 = b' then stationary n j else 0) ≤
        |((transition n) ^ t) ⟨0, by omega⟩ j - stationary n j| := by
      intro j
      by_cases hj : j.val % 2 = b
      · have hj' : j.val % 2 ≠ b' := by omega
        rw [if_pos hj, if_neg hj', add_zero]
        exact le_abs_self _
      · have hj' : j.val % 2 = b' := by omega
        have hzero : ((transition n) ^ t) ⟨0, by omega⟩ j = 0 := by
          apply pow_parity
          simpa [b] using hj
        rw [if_neg hj, if_pos hj', hzero, zero_add, zero_sub, abs_neg,
          abs_of_nonneg (stationary_nonneg n j)]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
    rw [Finset.sum_add_distrib] at hsum
    have hfirst :
        ∑ j : Fin n,
          (if j.val % 2 = b then ((transition n) ^ t) ⟨0, by omega⟩ j - stationary n j else 0) =
          1 / 2 := by
      have hterm : ∀ j : Fin n,
          (if j.val % 2 = b then ((transition n) ^ t) ⟨0, by omega⟩ j - stationary n j else 0) =
            ((transition n) ^ t) ⟨0, by omega⟩ j -
            (if j.val % 2 = b then stationary n j else 0) := by
        intro j
        by_cases hj : j.val % 2 = b
        · simp [hj]
        · have hzero : ((transition n) ^ t) ⟨0, by omega⟩ j = 0 := by
            apply pow_parity
            simpa [b] using hj
          simp [hj, hzero]
      simp_rw [hterm, Finset.sum_sub_distrib]
      rw [pow_row_sum n hn t ⟨0, by omega⟩, sum_stationary_parity n hn b (by omega)]
      norm_num
    have hsecond :
        ∑ j : Fin n, (if j.val % 2 = b' then stationary n j else 0) = 1 / 2 :=
      sum_stationary_parity n hn b' (by omega)
    linarith
  · intro n hn μ hμ
    let ν : Fin n → ℝ := μ ᵥ* (transition n) ^ 2
    have hν_eq : ∀ j : Fin n, ν j = ∑ i : Fin n, μ i * ((transition n) ^ 2) i j := fun j => rfl
    have hν_nonneg : ∀ j : Fin n, 0 ≤ ν j := by
      intro j
      rw [hν_eq]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ.1 i) (pow_nonneg_entry n 2 i j)
    have hν_le : ∀ j : Fin n, ν j ≤ 3 / 4 := by
      intro j
      rw [hν_eq]
      calc ∑ i : Fin n, μ i * ((transition n) ^ 2) i j
          ≤ ∑ i : Fin n, μ i * (3 / 4) := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_left (transition_sq_le n (by omega) i j) (hμ.1 i)
        _ = (∑ i : Fin n, μ i) * (3 / 4) := (Finset.sum_mul _ _ _).symm
        _ = 3 / 4 := by rw [hμ.2, one_mul]
    have hν_sum : ∑ j : Fin n, ν j = 1 := by
      simp_rw [hν_eq]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, pow_row_sum n (by omega) 2, mul_one]
      exact hμ.2
    have hν_sq : ∑ j : Fin n, (ν j) ^ 2 ≤ 3 / 4 := by
      calc ∑ j : Fin n, (ν j) ^ 2
          ≤ ∑ j : Fin n, (3 / 4) * ν j := by
            apply Finset.sum_le_sum
            intro j _
            rw [sq]
            nlinarith [hν_nonneg j, hν_le j]
        _ = (3 / 4) * ∑ j : Fin n, ν j := (Finset.mul_sum _ _ _).symm
        _ = 3 / 4 := by rw [hν_sum, mul_one]
    have hstat_le : ∀ j : Fin n, stationary n j ≤ 1 / 20 := by
      intro j
      unfold stationary
      have hdeg : degree n j ≤ 2 := degree_le_two n j
      have hn20 : (20 : ℝ) ≤ (n - 1 : ℕ) := by
        exact_mod_cast (by omega : 20 ≤ n - 1)
      have hpos : (0 : ℝ) < 2 * (n - 1 : ℕ) := by linarith
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 20)]
      nlinarith
    have hstat_sq : ∑ j : Fin n, (stationary n j) ^ 2 ≤ 1 / 20 := by
      calc ∑ j : Fin n, (stationary n j) ^ 2
          ≤ ∑ j : Fin n, (1 / 20 : ℝ) * stationary n j := by
            apply Finset.sum_le_sum
            intro j _
            rw [sq]
            nlinarith [stationary_nonneg n j, hstat_le j]
        _ = (1 / 20 : ℝ) * ∑ j : Fin n, stationary n j := (Finset.mul_sum _ _ _).symm
        _ = 1 / 20 := by rw [sum_stationary n (by omega), mul_one]
    have hdiff : ∑ j : Fin n, (ν j - stationary n j) ^ 2 ≤
        (∑ j : Fin n, (ν j) ^ 2) + (∑ j : Fin n, (stationary n j) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      have hprod : 0 ≤ ν j * stationary n j := mul_nonneg (hν_nonneg j) (stationary_nonneg n j)
      nlinarith
    linarith

import OMAStatements.S_mse_3683851

-- Reduction mse-3683851.R1 of Grimm's Weak Conjecture
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Proved here: the whole range (k - 1) ^ (k - 1) < n, for any k consecutive integers above 1
-- (compositeness not needed), by the classical argument: drop, for each prime, one term of
-- maximal valuation; a surviving term has every prime-power part dividing a difference < k.
-- Left open: runs of k consecutive composites with n at most (k - 1) ^ (k - 1),
-- split at n = k ^ 2.

namespace OMA.R_mse_3683851_R1

/-- Very long composite runs: k consecutive composites starting at n with n at most k ^ 2. -/
def H1 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → n ≤ k ^ 2 →
    k ≤ (∏ i ∈ Finset.range k, (n + i)).primeFactors.card

/-- Middle range: k ^ 2 < n and n at most (k - 1) ^ (k - 1). -/
def H2 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n → n ≤ (k - 1) ^ (k - 1) →
    k ≤ (∏ i ∈ Finset.range k, (n + i)).primeFactors.card

/-- A prime power part of `n + i` that also divides `n + j` (with `i ≠ j`, both `< k`) is
at most `k - 1`. -/
lemma pow_le_of_dvd_two {n i j k q : ℕ} (hi : i < k) (hj : j < k) (hij : i ≠ j)
    (h1 : q ∣ n + i) (h2 : q ∣ n + j) : q ≤ k - 1 := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have hd : q ∣ (n + j) - (n + i) := Nat.dvd_sub h2 h1
    have he : (n + j) - (n + i) = j - i := by omega
    rw [he] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hd : q ∣ (n + i) - (n + j) := Nat.dvd_sub h1 h2
    have he : (n + i) - (n + j) = i - j := by omega
    rw [he] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega

/-- The proved family: if `(k - 1) ^ (k - 1) < n`, the product of `n, …, n + k - 1` has at
least `k` distinct prime factors. -/
lemma large_n (n k : ℕ) (hpos : ∀ i < k, 1 < n + i) (hn : (k - 1) ^ (k - 1) < n) :
    k ≤ (∏ i ∈ Finset.range k, (n + i)).primeFactors.card := by
  classical
  set P := ∏ i ∈ Finset.range k, (n + i) with hP
  set S := P.primeFactors with hS
  by_contra hlt'
  have hlt : S.card < k := Nat.lt_of_not_le hlt'
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hlt
    · exact h
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  have hmax : ∀ p : ℕ, ∃ j ∈ Finset.range k,
      ∀ j' ∈ Finset.range k, (n + j').factorization p ≤ (n + j).factorization p := by
    intro p
    exact Finset.exists_max_image (Finset.range k) (fun j => (n + j).factorization p) hne
  choose J hJmem hJmax using hmax
  have hcard : (S.image J).card < (Finset.range k).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le hlt
  obtain ⟨i, hi, hiJ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hik : i < k := Finset.mem_range.mp hi
  set m := n + i with hm
  have hm1 : 1 < m := hpos i hik
  have hm0 : m ≠ 0 := by omega
  have hmP : m ∣ P := Finset.dvd_prod_of_mem _ hi
  have hP0 : P ≠ 0 := by
    rw [hP, Finset.prod_ne_zero_iff]
    intro a ha
    have := hpos a (Finset.mem_range.mp ha)
    omega
  have hsub : m.primeFactors ⊆ S := Nat.primeFactors_mono hmP hP0
  -- every prime-power part of m is at most k - 1
  have hbound : ∀ p ∈ m.primeFactors, p ^ m.factorization p ≤ k - 1 := by
    intro p hp
    have hpS : p ∈ S := hsub hp
    have hJi : J p ≠ i := by
      intro h
      exact hiJ (Finset.mem_image.mpr ⟨p, hpS, h⟩)
    have hJk : J p < k := Finset.mem_range.mp (hJmem p)
    have hle : m.factorization p ≤ (n + J p).factorization p := hJmax p i hi
    have hd1 : p ^ m.factorization p ∣ n + i := Nat.ordProj_dvd m p
    have hd2 : p ^ m.factorization p ∣ n + J p :=
      (Nat.pow_dvd_pow p hle).trans (Nat.ordProj_dvd (n + J p) p)
    exact pow_le_of_dvd_two hik hJk (Ne.symm hJi) hd1 hd2
  have hprod : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rfl
  have hle1 : m ≤ (k - 1) ^ m.primeFactors.card := by
    calc m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := hprod
      _ ≤ ∏ _p ∈ m.primeFactors, (k - 1) := Finset.prod_le_prod' hbound
      _ = (k - 1) ^ m.primeFactors.card := Finset.prod_const _
  have hc : m.primeFactors.card ≤ k - 1 := by
    have := Finset.card_le_card hsub
    omega
  have hle2 : (k - 1) ^ m.primeFactors.card ≤ (k - 1) ^ (k - 1) := by
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | h0
    · rw [h0]
      have hc1 : 0 < m.primeFactors.card := by
        rw [Finset.card_pos]
        exact Nat.nonempty_primeFactors.mpr hm1
      rw [zero_pow (by omega)]
      exact Nat.zero_le _
    · exact Nat.pow_le_pow_right h0 hc
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mse_3683851.main := by
  intro h1 h2 n k h
  by_cases hbig : (k - 1) ^ (k - 1) < n
  · exact large_n n k (fun i hi => (h i hi).1) hbig
  · by_cases hsq : n ≤ k ^ 2
    · exact h1 n k h hsq
    · exact h2 n k h (Nat.lt_of_not_le hsq) (Nat.le_of_not_lt hbig)

end OMA.R_mse_3683851_R1

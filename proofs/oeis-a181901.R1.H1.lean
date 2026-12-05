import OMAReductions.R_oeis_a181901_R1

open OMA.S_oeis_a181901

private lemma p_prime {j : ℕ} (hj : 1 ≤ j) : (p j).Prime := by
  unfold p
  exact Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (j - 1)

private lemma p_strictMono : ∀ {i j : ℕ}, 1 ≤ i → i < j → p i < p j := by
  intro i j hi hij
  unfold p
  exact Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)

private lemma p_one : p 1 = 2 := by
  unfold p
  simp [Nat.nth_prime_zero_eq_two]

private lemma p_two : p 2 = 3 := by
  unfold p
  simp [Nat.nth_prime_one_eq_three]

private lemma p_odd {j : ℕ} (hj : 2 ≤ j) : Odd (p j) := by
  have hp := p_prime (by omega : 1 ≤ j)
  have hgt2 : 2 < p j := by
    rw [← p_one]
    exact p_strictMono (by omega) (by omega)
  exact hp.odd_of_ne_two (by omega)

private lemma s_one : s 1 = 2 := by
  unfold s
  simp [p_one]

private lemma s_two : s 2 = 1 := by
  unfold s
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp [p_one, p_two]

private lemma s_succ (k : ℕ) : s (k + 1) + s k = (p (k + 1) : ℤ) := by
  unfold s
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp only [Nat.sub_self, pow_zero, one_mul]
  have hsum : ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - j) * (p j : ℤ) =
      -(∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - j) * (p j : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
    ring
  rw [hsum]
  ring

private lemma s_step_two {k : ℕ} (hk : 1 ≤ k) : s k < s (k + 2) := by
  have h1 := s_succ (k + 1)
  have h2 := s_succ k
  have hp : p (k + 1) < p (k + 2) := p_strictMono (by omega) (by omega)
  linarith

private lemma s_mono_same_parity : ∀ {i k : ℕ}, 1 ≤ i → i < k → i % 2 = k % 2 → s i < s k := by
  intro i k hi hik hpar
  obtain ⟨d, rfl⟩ : ∃ d, k = i + 2 * d := ⟨(k - i) / 2, by omega⟩
  have hd : 1 ≤ d := by omega
  clear hik hpar
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => exact s_step_two hi
    | succ d' =>
      have h1 := ih (by omega)
      have h2 := s_step_two (show 1 ≤ i + 2 * (d' + 1) by omega)
      rw [show i + 2 * (d' + 1 + 1) = i + 2 * (d' + 1) + 2 by omega]
      exact h1.trans h2

private lemma s_pos : ∀ {k : ℕ}, 1 ≤ k → 0 < s k := by
  intro k hk
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hgt
    · rw [s_two]; omega
    · have := s_mono_same_parity (by omega : 1 ≤ 2) hgt (by omega)
      rw [s_two] at this; omega
  · rcases eq_or_lt_of_le hk with rfl | hgt
    · rw [s_one]; omega
    · have := s_mono_same_parity (by omega : 1 ≤ 1) hgt (by omega)
      rw [s_one] at this; omega

private lemma s_lt_p_next {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : s k < (p (n + 1) : ℤ) := by
  have hpk_lt : (p k : ℤ) < (p (n + 1) : ℤ) := by
    exact_mod_cast p_strictMono hk1 (by omega)
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · rw [s_one]; rw [p_one] at hpk_lt; exact hpk_lt
  · have hsum := s_succ (k - 1)
    rw [show k - 1 + 1 = k by omega] at hsum
    have hpos := s_pos (show 1 ≤ k - 1 by omega)
    linarith

private lemma s_mod_two : ∀ k : ℕ, 1 ≤ k → s k % 2 = ((k + 1) % 2 : ℕ) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rw [s_one]; decide
    | succ m' =>
      have hih := ih (by omega)
      have hsum := s_succ (m' + 1)
      have hodd := p_odd (show 2 ≤ m' + 2 by omega)
      rcases hodd with ⟨t, ht⟩
      have htZ : (p (m' + 2) : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      rw [htZ] at hsum
      omega

theorem OMA.solution : OMA.R_oeis_a181901_R1.H1 := by
  intro n hn
  unfold a
  apply Nat.sInf_le
  refine ⟨(p_prime (by omega : 1 ≤ n + 1)).pos, ?_⟩
  intro i k hi hik hkn hcong
  set q := p (n + 1)
  have hq_prime : q.Prime := p_prime (by omega)
  have hq_odd : Odd q := p_odd (by omega)
  have hq_ne2 : q ≠ 2 := by
    rcases hq_odd with ⟨t, ht⟩; omega
  have hdvd : (q : ℤ) ∣ 2 * (s k - s i) * (s k + s i) := by
    have h1 : (q : ℤ) ∣ 2 * s k ^ 2 - 2 * s i ^ 2 := Int.modEq_iff_dvd.mp hcong
    have h2 : 2 * s k ^ 2 - 2 * s i ^ 2 = 2 * (s k - s i) * (s k + s i) := by ring
    rwa [h2] at h1
  have hqZ_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
  have hnot2 : ¬ ((q : ℤ) ∣ 2) := by
    intro h2
    have h2n : q ∣ 2 := Int.natCast_dvd_natCast.mp h2
    have hle : q ≤ 2 := Nat.le_of_dvd (by omega) h2n
    have := hq_prime.two_le
    omega
  have hdvd_prod : (q : ℤ) ∣ (s k - s i) * (s k + s i) := by
    have h1 : (q : ℤ) ∣ 2 * ((s k - s i) * (s k + s i)) := by
      simpa [mul_assoc] using hdvd
    exact (hqZ_prime.dvd_or_dvd h1).resolve_left hnot2
  have hsi_pos : 0 < s i := s_pos hi
  have hsk_pos : 0 < s k := s_pos (by omega)
  have hsi_lt : s i < (q : ℤ) := s_lt_p_next hi (by omega)
  have hsk_lt : s k < (q : ℤ) := s_lt_p_next (by omega) hkn
  rcases hqZ_prime.dvd_or_dvd hdvd_prod with hdiff | hsum
  · -- q ∣ s k - s i, and |s k - s i| < q, so s k = s i
    have hzero : s k - s i = 0 := by
      rcases hdiff with ⟨m, hm⟩
      have hm0 : m = 0 := by
        by_contra hne
        have : (1 : ℤ) ≤ |m| := Int.one_le_abs hne
        have h1 : (q : ℤ) ≤ |(q : ℤ) * m| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (q : ℤ))]
          nlinarith
        rw [← hm] at h1
        have : |s k - s i| < (q : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
        omega
      rw [hm0, mul_zero] at hm
      exact hm
    have heq : s i = s k := by omega
    by_cases hpar : i % 2 = k % 2
    · exact absurd heq (ne_of_lt (s_mono_same_parity hi hik hpar))
    · have hm1 := s_mod_two i hi
      have hm2 := s_mod_two k (by omega)
      rw [heq] at hm1
      omega
  · -- q ∣ s k + s i, and 0 < s k + s i < 2 * q, so s k + s i = q
    have hsum_eq : s k + s i = (q : ℤ) := by
      rcases hsum with ⟨m, hm⟩
      have hm1 : m = 1 := by
        by_contra hne
        have : m ≤ 0 ∨ 2 ≤ m := by omega
        rcases this with h0 | h2 <;> nlinarith
      rw [hm1, mul_one] at hm
      exact hm
    by_cases hpar : i % 2 = k % 2
    · -- Same parity: s k + s i is even, while q is odd!
      have hm1 := s_mod_two i hi
      have hm2 := s_mod_two k (by omega)
      rcases hq_odd with ⟨t, ht⟩
      have hqZ : (q : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      omega
    · -- Opposite parity: i ≤ k - 1 with same parity as k - 1, so s i ≤ s (k - 1),
      -- hence s k + s i ≤ s k + s (k - 1) = p k < q!
      have hik1 : i ≤ k - 1 := by omega
      have hle : s i ≤ s (k - 1) := by
        rcases eq_or_lt_of_le hik1 with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (s_mono_same_parity hi hlt (by omega))
      have hsucc := s_succ (k - 1)
      rw [show k - 1 + 1 = k by omega] at hsucc
      have hpk_lt : (p k : ℤ) < (q : ℤ) := by
        exact_mod_cast p_strictMono (by omega) (by omega)
      linarith

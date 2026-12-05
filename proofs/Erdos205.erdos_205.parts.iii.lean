import FormalConjectures.ErdosProblems.«205»

open Real Finset
open scoped ArithmeticFunction.Omega

lemma E205.core (L : ℕ) (hL : 200 ≤ L) :
    ∃ n ≥ 2 ^ L, ∀ k m, n = 2 ^ k + m → 2 ^ L ≤ m ∧ L ≤ Ω m ∧ |log (log m)| < L := by
  choose p hp using fun i => Nat.exists_prime_lt_and_le_two_mul (2 ^ i) (by positivity)
  have hp0 : p 0 = 2 := by obtain ⟨-, h1, h2⟩ := hp 0; simp at h1 h2; omega
  have hne i j (h : i < j) : p i ≠ p j := fun e => by
    have := (hp i).2.2; have := (hp j).2.1; have := Nat.pow_le_pow_right two_pos h; rw [pow_succ] at this; omega
  let s i := p i ^ L
  let a i := if 0 < i ∧ i ≤ L then 2 ^ (i - 1) else 0
  have h0 : ∀ i ∈ range (L + 2), s i ≠ 0 := fun i _ => pow_ne_zero _ (hp i).1.ne_zero
  have pp : Set.Pairwise ↑(range (L + 2)) fun i j => (s i).Coprime (s j) := fun i _ j _ h =>
    Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp i).1 (hp j).1).2
      (h.lt_or_gt.elim (hne i j) fun h => (hne j i h).symm))
  let c := Nat.chineseRemainderOfFinset a s (range (L + 2)) h0 pp
  have hc : (c : ℕ) < ∏ i ∈ range (L + 2), s i := Nat.chineseRemainderOfFinset_lt_prod a s h0 pp
  have key i (hi : i ∈ range (L + 2)) : c + ∏ i ∈ range (L + 2), s i ≡ a i + 0 [MOD s i] :=
    (c.2 i hi).add (Nat.modEq_zero_iff_dvd.2 (dvd_prod_of_mem s hi))
  have hs := single_le_prod' (f := s) (fun i _ => Nat.one_le_pow _ _ (hp i).1.pos) (mem_range.2 (by omega : 0 < L + 2))
  simp only [s, hp0] at hs
  refine ⟨c + ∏ i ∈ range (L + 2), s i, hs.trans (Nat.le_add_left _ _), fun k m e => ?_⟩
  have hm : m ≠ 0 := by
    rintro rfl
    have := key (L + 1) (by simp)
    simp only [a, e, add_zero] at this
    have := (hp (L + 1)).1.dvd_of_dvd_pow ((dvd_pow_self _ (by omega : L ≠ 0)).trans
      (Nat.modEq_zero_iff_dvd.1 (by simpa using this)))
    have := Nat.le_of_dvd two_pos this
    have := (hp (L + 1)).2.1
    have := Nat.one_lt_two_pow (by omega : L + 1 ≠ 0)
    omega
  obtain ⟨i, hi, hd⟩ : ∃ i ∈ range (L + 2), s i ∣ m := by
    by_cases hk : k < L
    · refine ⟨k + 1, by simp; omega, Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' (2 ^ k) ?_)⟩
      have := key (k + 1) (by simp; omega)
      simpa [a, show 0 < k + 1 ∧ k + 1 ≤ L by omega, e] using this
    · refine ⟨0, by simp, Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel ?_ (e ▸ key 0 (by simp)))⟩
      simpa [a, s, hp0] using Nat.modEq_zero_iff_dvd.2 (Nat.pow_dvd_pow 2 (by omega : L ≤ k))
  have hpi := hp i
  have hmL : 2 ^ L ≤ m := (Nat.pow_le_pow_left hpi.1.two_le L).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd)
  refine ⟨hmL, ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := hd
    rw [ArithmeticFunction.cardFactors_mul (h0 i hi) (by rintro rfl; simp at hm),
      ArithmeticFunction.cardFactors_apply_prime_pow hpi.1]
    omega
  have hP : ∏ i ∈ range (L + 2), s i ≤ ((2 ^ (L + 2)) ^ L) ^ (L + 2) := by
    exact (prod_le_pow_card (range (L + 2)) s ((2 ^ (L + 2)) ^ L) fun i hi => Nat.pow_le_pow_left ((hp i).2.2.trans (by
      rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos (by simp at hi; omega))) L).trans_eq (by rw [card_range])
  have hmn : m < 2 ^ (2 * L ^ 3) := by
    have : 2 * ((2 ^ (L + 2)) ^ L) ^ (L + 2) ≤ 2 ^ (2 * L ^ 3) := by
      rw [← pow_mul, ← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_right (L ^ 2) hL, Nat.mul_le_mul_right L hL])
    have := Nat.le_add_left m (2 ^ k)
    omega
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by have := Nat.lt_two_pow_self (n := L); omega)
  have hl : 1 ≤ log m := by rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  rw [abs_of_nonneg (log_nonneg hl), log_lt_iff_lt_exp (by linarith)]
  have h1 := log_lt_log (by linarith) (show (m : ℝ) < 2 ^ (2 * L ^ 3) by exact_mod_cast hmn)
  have h2 := pow_div_factorial_le_exp (L : ℝ) (by positivity) 4
  have h3 : (200 : ℝ) ≤ L := by exact_mod_cast hL
  rw [log_pow] at h1
  push_cast at h1
  norm_num [Nat.factorial] at h2
  nlinarith [log_two_lt_d9, mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ L ^ 3),
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (by positivity : (0 : ℝ) ≤ 2 * L ^ 3)]

theorem OMA.solution : type_of% @Erdos205.erdos_205.parts.iii := fun ⟨f, hf, H⟩ => by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 H
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hf.bound one_pos)
  obtain ⟨n, hn, h⟩ := E205.core (N + M + 200) (by omega)
  have := Nat.lt_two_pow_self (n := N + M + 200)
  obtain ⟨k, m, e, hm⟩ := hN n (by omega)
  obtain ⟨h0, h1, h2⟩ := h k m e
  have h3 := hM m (by omega)
  have : ((N + M + 200 : ℕ) : ℝ) ≤ Ω m := by exact_mod_cast h1
  rw [norm_eq_abs, norm_eq_abs] at h3
  linarith [le_abs_self (f m)]

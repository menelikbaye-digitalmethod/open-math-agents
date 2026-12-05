import OMAReductions.R_Erdos200_erdos_200_R1

namespace OMAErdos200H1

open Filter Real

theorem bound (K N : ℕ)
    (hN : ∀ n : ℕ, N ≤ n → ∀ a d k : ℕ, 0 < d →
      (∀ i < k, a + i * d ≤ n ∧ (a + i * d).Prime) → 2 ^ (K * k) ≤ n)
    (n : ℕ) (hn : N ≤ n) (k : ℕ)
    (hk : ∃ s ⊆ Set.Icc 1 n, s.IsAPOfLength (k : ℕ∞) ∧ ∀ m ∈ s, m.Prime) :
    2 ^ (K * k) ≤ n := by
  obtain ⟨s, hs, ⟨a, d, hcard, heq⟩, hp⟩ := hk
  have mem : ∀ i < k, a + i * d ∈ s := by
    intro i hi
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
  have prop : ∀ d' : ℕ, (∀ i < k, a + i * d' ∈ s) →
      ∀ i < k, a + i * d' ≤ n ∧ (a + i * d').Prime :=
    fun d' h i hi => ⟨(hs (h i hi)).2, hp _ (h i hi)⟩
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · refine hN n hn a 1 k one_pos (prop 1 ?_)
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using mem 0 (by omega)
  · have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exfalso
        subst h0
        have hs1 : s = {a} := by
          rw [heq]
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, smul_zero, add_zero]
          constructor
          · rintro ⟨_, _, rfl⟩
            rfl
          · rintro rfl
            exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
        rw [hs1] at hcard
        simp at hcard
        have : (k : ℕ∞) = 1 := hcard.symm
        norm_cast at this
        omega
      · exact h0
    exact hN n hn a d k hd (prop d mem)

theorem main_H1 : OMA.R_Erdos200_erdos_200_R1.H1 := by
  intro hyp
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (c * Real.log 2))
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK1 : 1 ≤ K := by exact_mod_cast hKpos
  obtain ⟨N, hN⟩ := hyp K hK1
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  set L := Erdos200.longestPrimeArithmeticProgressions n with hLdef
  have hLle : L ≤ Nat.log 2 n / K := by
    apply csSup_le'
    rintro k hk
    have h := bound K N hN n hnN k hk
    have h2 : K * k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h
    rw [Nat.le_div_iff_mul_le (by omega)]
    linarith
  have hKL : K * L ≤ Nat.log 2 n := by
    have := Nat.div_mul_le_self (Nat.log 2 n) K
    nlinarith
  have hpow : 2 ^ (K * L) ≤ n :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hKL) (Nat.pow_log_le_self 2 (by omega))
  have hpowR : (2 : ℝ) ^ (K * L) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : ((K * L : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowR
  push_cast at hlog
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1R
  have hcK : 1 < c * K * Real.log 2 := by
    rw [div_lt_iff₀ (by positivity)] at hK
    linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  show ‖(L : ℝ)‖ ≤ c * ‖Real.log n‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL0, abs_of_nonneg hlogn]
  nlinarith

end OMAErdos200H1

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R1.H1 := OMAErdos200H1.main_H1

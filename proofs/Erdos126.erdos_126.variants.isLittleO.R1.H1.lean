import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1

namespace DyadicBridge
open Finset Filter

lemma prod_ne_zero (A : Finset ℕ) : ∏ p ∈ A.offDiag, (p.1 + p.2) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have := (Finset.mem_offDiag.mp hp).2.2
  omega

lemma omega_mono {A B : Finset ℕ} (h : A ⊆ B) :
    (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card ≤
      (∏ p ∈ B.offDiag, (p.1 + p.2)).primeFactors.card := by
  apply Finset.card_le_card
  apply Nat.primeFactors_mono _ (prod_ne_zero B)
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
  exact Finset.mem_offDiag.mpr ⟨h h1, h h2, h3⟩

lemma f_le (f : ℕ → ℕ) (hf : Erdos126.IsMaximalAddFactorsCard f) (n : ℕ) (A : Finset ℕ)
    (hA : A.card = n) : f n ≤ (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card :=
  (hf n).1 A hA

lemma f_mono (f : ℕ → ℕ) (hf : Erdos126.IsMaximalAddFactorsCard f) {m n : ℕ} (hmn : m ≤ n) :
    f m ≤ f n := by
  apply (hf n).2
  intro A hA
  obtain ⟨A', hA'A, hA'⟩ := Finset.exists_subset_card_eq (hA ▸ hmn : m ≤ A.card)
  exact (f_le f hf m A' hA').trans (omega_mono hA'A)

end DyadicBridge

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R1.H1 := by
  intro hdy f hf
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hdy (c / 2) (by positivity))
  filter_upwards [eventually_ge_atTop (2 ^ K + 2)] with n hn
  set k := Nat.log 2 n + 1 with hk
  have hn2 : 2 ≤ n := by have := Nat.one_le_two_pow (n := K); omega
  have hnk : n < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) n
  have hkn : 2 ^ (k - 1) ≤ n := by
    rw [hk, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 (by omega)
  have hKk : K ≤ k := by
    by_contra hlt
    push_neg at hlt
    have : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hlt.le
    omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨A, hAcard, hAω⟩ := hK k hKk
  have hfn : (f n : ℝ) ≤ c / 2 * (2 ^ k : ℝ) / (k : ℝ) := by
    have h1 := DyadicBridge.f_mono f hf hnk.le
    have h2 := DyadicBridge.f_le f hf (2 ^ k) A hAcard
    have h3 : ((f n : ℕ) : ℝ) ≤
        (((∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card : ℕ) : ℝ) := by
      exact_mod_cast h1.trans h2
    exact h3.trans hAω
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hlog : Real.log n ≤ k * Real.log 2 := by
    have : (n : ℝ) ≤ 2 ^ k := by exact_mod_cast hnk.le
    calc Real.log n ≤ Real.log ((2 : ℝ) ^ k) := Real.log_le_log (by linarith) this
      _ = k * Real.log 2 := by rw [Real.log_pow]
  have h2k : (2 ^ k : ℝ) ≤ 2 * n := by
    have : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1
    rw [this]
    have : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
    push_cast at this
    linarith
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (f n : ℝ) ≤ c / 2 * (2 ^ k : ℝ) / (k : ℝ) := hfn
    _ ≤ c / 2 * (2 * n) / k := by gcongr
    _ = c * n / k := by ring
    _ ≤ c * n * Real.log 2 / Real.log n := by
      rw [div_le_div_iff₀ (by positivity) hlogpos]
      have : c * n * Real.log n ≤ c * n * (k * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      linarith
    _ ≤ c * (n / Real.log n) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hlogpos]
      have : c * n * Real.log 2 ≤ c * n * 1 :=
        mul_le_mul_of_nonneg_left hlog2.le (by positivity)
      linarith

import OMAReductions.R_Erdos18_erdos_18b_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos18_erdos_18b_R1_H2_R1.H1 := by
  intro h k hk
  obtain ⟨N0, hN0⟩ := h (2 * k + 2) (by omega)
  refine ⟨N0 + 2 ^ k + 4, fun n hn m hm1 hmF => ?_⟩
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hn4 : 4 ≤ n := by omega
  have hnN0 : N0 ≤ n := by omega
  have h2k : 2 ^ k < n := by omega
  have aux : ∀ c : ℕ, c ^ (2 * k + 2) < n → (c + 1) ^ k < n := by
    intro c hc
    rcases Nat.lt_or_ge c 2 with hc2 | hc2
    · interval_cases c
      · simp only [zero_add, one_pow]; omega
      · simpa using h2k
    · have h1 : c + 1 ≤ c * c := by nlinarith
      have h2 : (c + 1) ^ k ≤ (c * c) ^ k := Nat.pow_le_pow_left h1 k
      have h3 : (c * c) ^ k ≤ c ^ (2 * k + 2) := by
        rw [← pow_two, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have h2F : 2 ∣ n.factorial := Nat.dvd_factorial (by norm_num) (by omega)
  have hFF : n.factorial = 2 * (n.factorial / 2) := (Nat.mul_div_cancel' h2F).symm
  have hFn : 6 * n ≤ n.factorial := by
    have h3 : (3 : ℕ).factorial ≤ (n - 1).factorial := Nat.factorial_le (by omega)
    have h4 : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
    have h6 : (3 : ℕ).factorial = 6 := rfl
    nlinarith
  have hnF : n < n.factorial / 2 := by omega
  have hdF2 : n.factorial / 2 ∣ n.factorial := Nat.div_dvd_of_dvd h2F
  by_cases hmn : m ≤ n
  · refine ⟨{m}, ?_, by simp, ?_⟩
    · intro d hd
      rw [Finset.mem_singleton] at hd
      subst hd
      exact Nat.dvd_factorial (by omega) hmn
    · simp only [Finset.card_singleton, one_pow]; omega
  push_neg at hmn
  by_cases hmF2 : m < n.factorial / 2
  · obtain ⟨B, hBd, hBs, hBc⟩ := hN0 n hnN0 m hmn hmF2
    refine ⟨B, fun d hd => (hBd d hd).1, hBs, ?_⟩
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_succ _) k) (aux _ hBc)
  push_neg at hmF2
  obtain ⟨r, hr⟩ : ∃ r, m = n.factorial / 2 + r := ⟨m - n.factorial / 2, by omega⟩
  have hrle : r ≤ n.factorial / 2 := by omega
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · refine ⟨{n.factorial / 2}, ?_, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_singleton] at hd
      subst hd
      exact hdF2
    · simp only [Finset.sum_singleton]; omega
    · simp only [Finset.card_singleton, one_pow]; omega
  by_cases hrF : r = n.factorial / 2
  · refine ⟨{n.factorial}, ?_, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_singleton] at hd
      subst hd
      exact dvd_refl _
    · simp only [Finset.sum_singleton]; omega
    · simp only [Finset.card_singleton, one_pow]; omega
  by_cases hrn : r ≤ n
  · refine ⟨{n.factorial / 2, r}, ?_, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hdF2
      · exact Nat.dvd_factorial hrpos hrn
    · rw [Finset.sum_pair (by omega)]; omega
    · rw [Finset.card_pair (by omega)]; exact h2k
  push_neg at hrn
  obtain ⟨B, hBd, hBs, hBc⟩ := hN0 n hnN0 r hrn (by omega)
  have hnot : n.factorial / 2 ∉ B := fun hm => lt_irrefl _ (hBd _ hm).2
  refine ⟨insert (n.factorial / 2) B, ?_, ?_, ?_⟩
  · intro d hd
    rw [Finset.mem_insert] at hd
    rcases hd with rfl | hd
    · exact hdF2
    · exact (hBd d hd).1
  · rw [Finset.sum_insert hnot, hBs]; omega
  · rw [Finset.card_insert_of_notMem hnot]; exact aux _ hBc

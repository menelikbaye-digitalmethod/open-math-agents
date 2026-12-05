import OMAStatements.S_oeis_a069941

-- Reduction oeis-a069941.R1 of A069941: Number of primes p such that n! <= p <= n! + n^2.
-- Credit: @hafidh561
-- The finite base n = 2..8 is proved by exhibiting three primes in each window.
-- For 9 <= n <= 20 the log bound follows from the counting bound (log n < 3).
-- What remains is the tail: the counting bound for n >= 9 and the log bound for n >= 21.

namespace OMA.R_oeis_a069941_R1

open OMA.S_oeis_a069941

def H1 : Prop := ∀ n : ℕ, 9 ≤ n → 3 ≤ a n

def H2 : Prop := ∀ n : ℕ, 21 ≤ n → Real.log (n : ℝ) < (a n : ℝ)

lemma exp_three_gt_twenty : (20 : ℝ) < Real.exp 3 := by
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    simpa using Real.exp_nat_mul (x := (1 : ℝ)) 3
  rw [h3]
  have hcube : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by
    exact pow_lt_pow_left₀ (n := 3) Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have hnum : (20 : ℝ) < (2.7182818283 : ℝ) ^ 3 := by norm_num
  linarith

lemma log_twenty_lt_three : Real.log (20 : ℝ) < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 20)]
  exact exp_three_gt_twenty

lemma log_lt_three {n : ℕ} (h2 : 2 ≤ n) (h20 : n ≤ 20) : Real.log (n : ℝ) < 3 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hle : (n : ℝ) ≤ 20 := by exact_mod_cast h20
  have := Real.log_le_log hn hle
  linarith [log_twenty_lt_three]

lemma count_fin {n : ℕ} (h2 : 2 ≤ n) (h8 : n ≤ 8) : 3 ≤ a n := by
  interval_cases n
  · -- n = 2
    have hmem : ∀ p ∈ ({ 2, 3, 5 } : Finset ℕ),
        p ∈ (Finset.Icc (Nat.factorial 2) (Nat.factorial 2 + 2 ^ 2)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl | rfl
      exacts [⟨⟨by decide, by decide⟩, by norm_num⟩, ⟨⟨by decide, by decide⟩, by norm_num⟩, ⟨⟨by decide, by decide⟩, by norm_num⟩]
    have hcard := Finset.card_le_card (fun p hp => hmem p hp)
    simpa [a] using hcard
  · -- n = 3
    have hmem : ∀ p ∈ ({ 7, 11, 13 } : Finset ℕ),
        p ∈ (Finset.Icc (Nat.factorial 3) (Nat.factorial 3 + 3 ^ 2)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl | rfl
      exacts [⟨⟨by decide, by decide⟩, by norm_num⟩, ⟨⟨by decide, by decide⟩, by norm_num⟩, ⟨⟨by decide, by decide⟩, by norm_num⟩]
    have hcard := Finset.card_le_card (fun p hp => hmem p hp)
    simpa [a] using hcard
  · -- n = 4
    have hmem : ∀ p ∈ ({ 29, 31, 37 } : Finset ℕ),
        p ∈ (Finset.Icc (Nat.factorial 4) (Nat.factorial 4 + 4 ^ 2)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl | rfl
      exacts [⟨⟨by decide, by decide⟩, by norm_num⟩, ⟨⟨by decide, by decide⟩, by norm_num⟩, ⟨⟨by decide, by decide⟩, by norm_num⟩]
    have hcard := Finset.card_le_card (fun p hp => hmem p hp)
    simpa [a] using hcard
  · -- n = 5
    have hmem : ∀ p ∈ ({ 127, 131, 137 } : Finset ℕ),
        p ∈ (Finset.Icc (Nat.factorial 5) (Nat.factorial 5 + 5 ^ 2)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl | rfl
      exacts [⟨⟨by decide, by decide⟩, by norm_num⟩, ⟨⟨by decide, by decide⟩, by norm_num⟩, ⟨⟨by decide, by decide⟩, by norm_num⟩]
    have hcard := Finset.card_le_card (fun p hp => hmem p hp)
    simpa [a] using hcard
  · -- n = 6
    have hmem : ∀ p ∈ ({ 727, 733, 739 } : Finset ℕ),
        p ∈ (Finset.Icc (Nat.factorial 6) (Nat.factorial 6 + 6 ^ 2)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl | rfl
      exacts [⟨⟨by decide, by decide⟩, by norm_num⟩, ⟨⟨by decide, by decide⟩, by norm_num⟩, ⟨⟨by decide, by decide⟩, by norm_num⟩]
    have hcard := Finset.card_le_card (fun p hp => hmem p hp)
    simpa [a] using hcard
  · -- n = 7
    have hmem : ∀ p ∈ ({ 5051, 5059, 5077 } : Finset ℕ),
        p ∈ (Finset.Icc (Nat.factorial 7) (Nat.factorial 7 + 7 ^ 2)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl | rfl
      exacts [⟨⟨by decide, by decide⟩, by norm_num⟩, ⟨⟨by decide, by decide⟩, by norm_num⟩, ⟨⟨by decide, by decide⟩, by norm_num⟩]
    have hcard := Finset.card_le_card (fun p hp => hmem p hp)
    simpa [a] using hcard
  · -- n = 8
    have hmem : ∀ p ∈ ({ 40343, 40351, 40357 } : Finset ℕ),
        p ∈ (Finset.Icc (Nat.factorial 8) (Nat.factorial 8 + 8 ^ 2)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl | rfl
      exacts [⟨⟨by decide, by decide⟩, by norm_num⟩, ⟨⟨by decide, by decide⟩, by norm_num⟩, ⟨⟨by decide, by decide⟩, by norm_num⟩]
    have hcard := Finset.card_le_card (fun p hp => hmem p hp)
    simpa [a] using hcard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069941.main := by
  intro h1 h2 n hn
  by_cases h8 : n ≤ 8
  · refine ⟨count_fin hn h8, ?_⟩
    have h3 : (3 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast count_fin hn h8
    have := log_lt_three hn (by omega)
    linarith
  · have h9 : 9 ≤ n := by omega
    by_cases h20 : n ≤ 20
    · refine ⟨h1 n h9, ?_⟩
      have h3 : (3 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast h1 n h9
      have := log_lt_three (by omega) h20
      linarith
    · have h21 : 21 ≤ n := by omega
      exact ⟨h1 n h9, h2 n h21⟩

end OMA.R_oeis_a069941_R1

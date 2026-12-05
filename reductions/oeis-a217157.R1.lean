import OMAStatements.S_oeis_a217157

/-!
# Reduction of oeis-a217157 to 102 residue classes mod 1000

The statement says every `n > 1` has a power `n ^ k` with `k ≤ 16` that has two equal
adjacent decimal digits, and every `n > 2` has one with `k ≤ 15`.

The last three decimal digits of `n ^ k` only depend on `r = n % 1000`.
For 898 of the 1000 residues `r` there is a `k ≤ 15` such that two adjacent digits among
the last three digits of `r ^ k` agree, and `n ^ k` is long enough for both digits
to be real digits (we use `n ^ k ≥ r ^ k`, and `n ≥ 1000` when `r ≤ 1`).
That settles every `n > 2` in those classes. The case `n = 2` is `2 ^ 16 = 65536`.

What is left is the second part for `n > 2` in the 102 remaining residue classes
(about 10.2 percent of all integers), split into the four hypotheses `H1` to `H4`.
-/

namespace OMA.R_oeis_a217157_R1

open OMA.S_oeis_a217157

/-- Residues group 1 (mod 1000) left open by the finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n % 1000 ∈ ([2, 5, 7, 13, 25, 29, 45, 68, 75, 95, 105, 124, 125, 126, 145, 175, 182, 195, 196, 202, 203, 205, 209, 245, 246, 275] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

/-- Residues group 2 (mod 1000) left open by the finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 1000 ∈ ([295, 305, 318, 323, 325, 345, 369, 374, 375, 376, 381, 389, 395, 403, 405, 423, 425, 427, 432, 452, 475, 487, 495, 496, 505, 513] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

/-- Residues group 3 (mod 1000) left open by the finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n → n % 1000 ∈ ([525, 541, 545, 547, 568, 575, 581, 589, 595, 605, 624, 625, 626, 645, 675, 681, 682, 695, 696, 702, 705, 709, 725, 745, 746, 795] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

/-- Residues group 4 (mod 1000) left open by the finite check. -/
def H4 : Prop :=
  ∀ n : ℕ, 2 < n → n % 1000 ∈ ([805, 818, 825, 841, 845, 861, 869, 874, 875, 876, 895, 905, 909, 923, 925, 927, 932, 945, 946, 947, 952, 963, 975, 987] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

theorem table : ∀ r, r < 1000 → r ∉ ((([2, 5, 7, 13, 25, 29, 45, 68, 75, 95, 105, 124, 125, 126, 145, 175, 182, 195, 196, 202, 203, 205, 209, 245, 246, 275] : List ℕ) ++ ([295, 305, 318, 323, 325, 345, 369, 374, 375, 376, 381, 389, 395, 403, 405, 423, 425, 427, 432, 452, 475, 487, 495, 496, 505, 513] : List ℕ) ++ ([525, 541, 545, 547, 568, 575, 581, 589, 595, 605, 624, 625, 626, 645, 675, 681, 682, 695, 696, 702, 705, 709, 725, 745, 746, 795] : List ℕ) ++ ([805, 818, 825, 841, 845, 861, 869, 874, 875, 876, 895, 905, 909, 923, 925, 927, 932, 945, 946, 947, 952, 963, 975, 987] : List ℕ)) : List ℕ) →
    ∃ k, k < 16 ∧ 1 ≤ k ∧ ∃ i, i < 2 ∧
      (r ^ k % 1000) / 10 ^ i % 10 = (r ^ k % 1000) / 10 ^ (i + 1) % 10 ∧
      (10 ^ (i + 1) ≤ r ^ k ∨ r ≤ 1) := by
  decide +kernel

theorem digit_eq (m i : ℕ) (h : i < (Nat.digits 10 m).length) :
    (Nat.digits 10 m)[i] = m / 10 ^ i % 10 := by
  rw [← List.getD_eq_getElem _ 0 h]
  exact Nat.getD_digits m i (by norm_num)

theorem low_digit (N i : ℕ) (hi : i < 2) :
    N / 10 ^ i % 10 = (N % 1000) / 10 ^ i % 10 ∧
      N / 10 ^ (i + 1) % 10 = (N % 1000) / 10 ^ (i + 1) % 10 := by
  interval_cases i <;> simp <;> omega

theorem good (n : ℕ) (hn : 2 < n) (hr : n % 1000 ∉ ((([2, 5, 7, 13, 25, 29, 45, 68, 75, 95, 105, 124, 125, 126, 145, 175, 182, 195, 196, 202, 203, 205, 209, 245, 246, 275] : List ℕ) ++ ([295, 305, 318, 323, 325, 345, 369, 374, 375, 376, 381, 389, 395, 403, 405, 423, 425, 427, 432, 452, 475, 487, 495, 496, 505, 513] : List ℕ) ++ ([525, 541, 545, 547, 568, 575, 581, 589, 595, 605, 624, 625, 626, 645, 675, 681, 682, 695, 696, 702, 705, 709, 725, 745, 746, 795] : List ℕ) ++ ([805, 818, 825, 841, 845, 861, 869, 874, 875, 876, 895, 905, 909, 923, 925, 927, 932, 945, 946, 947, 952, 963, 975, 987] : List ℕ)) : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k) := by
  obtain ⟨k, hk16, hk1, i, hi, hd, hl⟩ := table (n % 1000) (Nat.mod_lt _ (by norm_num)) hr
  have hlen : i + 1 < (Nat.digits 10 (n ^ k)).length := by
    rw [Nat.lt_digits_length_iff (by norm_num)]
    rcases hl with hl | hl
    · exact le_trans hl (Nat.pow_le_pow_left (Nat.mod_le _ _) _)
    · have h1000 : 1000 ≤ n := by omega
      calc 10 ^ (i + 1) ≤ 1000 := by interval_cases i <;> norm_num
        _ ≤ n := h1000
        _ ≤ n ^ k := Nat.le_self_pow (by omega) _
  refine ⟨k, hk1, by omega, i, hlen, ?_⟩
  · rw [digit_eq _ _ (by omega), digit_eq _ _ hlen]
    obtain ⟨e1, e2⟩ := low_digit (n ^ k) i hi
    rw [e1, e2, Nat.pow_mod]
    exact hd

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a217157.main := by
  intro h1 h2 h3 h4
  show (∀ n : ℕ, 1 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16 ∧ HasRepeatedDigit (n ^ k)) ∧
      (∀ n : ℕ, 2 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k))
  have two : ∀ n : ℕ, 2 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k) := by
    intro n hn
    by_cases hm : n % 1000 ∈ ((([2, 5, 7, 13, 25, 29, 45, 68, 75, 95, 105, 124, 125, 126, 145, 175, 182, 195, 196, 202, 203, 205, 209, 245, 246, 275] : List ℕ) ++ ([295, 305, 318, 323, 325, 345, 369, 374, 375, 376, 381, 389, 395, 403, 405, 423, 425, 427, 432, 452, 475, 487, 495, 496, 505, 513] : List ℕ) ++ ([525, 541, 545, 547, 568, 575, 581, 589, 595, 605, 624, 625, 626, 645, 675, 681, 682, 695, 696, 702, 705, 709, 725, 745, 746, 795] : List ℕ) ++ ([805, 818, 825, 841, 845, 861, 869, 874, 875, 876, 895, 905, 909, 923, 925, 927, 932, 945, 946, 947, 952, 963, 975, 987] : List ℕ)) : List ℕ)
    · simp only [List.mem_append] at hm
      rcases hm with ((hm | hm) | hm) | hm
      · exact h1 n hn hm
      · exact h2 n hn hm
      · exact h3 n hn hm
      · exact h4 n hn hm
    · exact good n hn hm
  refine ⟨?_, two⟩
  intro n hn
  rcases Nat.lt_or_ge 2 n with h | h
  · obtain ⟨k, hk1, hk, hr⟩ := two n h
    exact ⟨k, hk1, by omega, hr⟩
  · obtain rfl : n = 2 := by omega
    refine ⟨16, by norm_num, le_refl _, 2, ?_, ?_⟩ <;> norm_num

end OMA.R_oeis_a217157_R1

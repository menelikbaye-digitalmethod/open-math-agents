import OMAReductions.R_oeis_a303389_R1

namespace OMA.A303389Certificate

private def Claim (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, a * (a + 1) / 2 + b * (b + 1) / 2 + 5 ^ c + 5 ^ d = n

private theorem block2 (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 17) : Claim n := by
  interval_cases n
  · exact ⟨0, 0, 0, 0, by decide +kernel⟩
  · exact ⟨0, 1, 0, 0, by decide +kernel⟩
  · exact ⟨1, 1, 0, 0, by decide +kernel⟩
  · exact ⟨0, 2, 0, 0, by decide +kernel⟩
  · exact ⟨0, 0, 0, 1, by decide +kernel⟩
  · exact ⟨0, 1, 0, 1, by decide +kernel⟩
  · exact ⟨0, 3, 0, 0, by decide +kernel⟩
  · exact ⟨0, 2, 0, 1, by decide +kernel⟩
  · exact ⟨0, 0, 1, 1, by decide +kernel⟩
  · exact ⟨0, 1, 1, 1, by decide +kernel⟩
  · exact ⟨0, 3, 0, 1, by decide +kernel⟩
  · exact ⟨0, 2, 1, 1, by decide +kernel⟩
  · exact ⟨1, 2, 1, 1, by decide +kernel⟩
  · exact ⟨2, 3, 0, 1, by decide +kernel⟩
  · exact ⟨0, 3, 1, 1, by decide +kernel⟩
  · exact ⟨0, 5, 0, 0, by decide +kernel⟩

private theorem block18 (n : ℕ) (hl : 18 ≤ n) (hu : n ≤ 33) : Claim n := by
  interval_cases n
  · exact ⟨1, 5, 0, 0, by decide +kernel⟩
  · exact ⟨2, 3, 1, 1, by decide +kernel⟩
  · exact ⟨0, 4, 1, 1, by decide +kernel⟩
  · exact ⟨0, 5, 0, 1, by decide +kernel⟩
  · exact ⟨1, 5, 0, 1, by decide +kernel⟩
  · exact ⟨0, 6, 0, 0, by decide +kernel⟩
  · exact ⟨1, 6, 0, 0, by decide +kernel⟩
  · exact ⟨0, 5, 1, 1, by decide +kernel⟩
  · exact ⟨0, 0, 0, 2, by decide +kernel⟩
  · exact ⟨0, 1, 0, 2, by decide +kernel⟩
  · exact ⟨1, 1, 0, 2, by decide +kernel⟩
  · exact ⟨0, 2, 0, 2, by decide +kernel⟩
  · exact ⟨0, 0, 1, 2, by decide +kernel⟩
  · exact ⟨0, 1, 1, 2, by decide +kernel⟩
  · exact ⟨0, 3, 0, 2, by decide +kernel⟩
  · exact ⟨0, 2, 1, 2, by decide +kernel⟩

private theorem block34 (n : ℕ) (hl : 34 ≤ n) (hu : n ≤ 49) : Claim n := by
  interval_cases n
  · exact ⟨0, 7, 0, 1, by decide +kernel⟩
  · exact ⟨1, 7, 0, 1, by decide +kernel⟩
  · exact ⟨0, 3, 1, 2, by decide +kernel⟩
  · exact ⟨1, 3, 1, 2, by decide +kernel⟩
  · exact ⟨0, 7, 1, 1, by decide +kernel⟩
  · exact ⟨1, 7, 1, 1, by decide +kernel⟩
  · exact ⟨0, 4, 1, 2, by decide +kernel⟩
  · exact ⟨0, 5, 0, 2, by decide +kernel⟩
  · exact ⟨0, 8, 0, 1, by decide +kernel⟩
  · exact ⟨1, 8, 0, 1, by decide +kernel⟩
  · exact ⟨2, 5, 0, 2, by decide +kernel⟩
  · exact ⟨0, 5, 1, 2, by decide +kernel⟩
  · exact ⟨0, 8, 1, 1, by decide +kernel⟩
  · exact ⟨0, 6, 0, 2, by decide +kernel⟩
  · exact ⟨1, 6, 0, 2, by decide +kernel⟩
  · exact ⟨2, 8, 1, 1, by decide +kernel⟩

private theorem block50 (n : ℕ) (hl : 50 ≤ n) (hu : n ≤ 65) : Claim n := by
  interval_cases n
  · exact ⟨0, 0, 2, 2, by decide +kernel⟩
  · exact ⟨0, 1, 2, 2, by decide +kernel⟩
  · exact ⟨1, 1, 2, 2, by decide +kernel⟩
  · exact ⟨0, 2, 2, 2, by decide +kernel⟩
  · exact ⟨0, 7, 0, 2, by decide +kernel⟩
  · exact ⟨0, 9, 1, 1, by decide +kernel⟩
  · exact ⟨0, 3, 2, 2, by decide +kernel⟩
  · exact ⟨0, 10, 0, 0, by decide +kernel⟩
  · exact ⟨0, 7, 1, 2, by decide +kernel⟩
  · exact ⟨1, 7, 1, 2, by decide +kernel⟩
  · exact ⟨0, 4, 2, 2, by decide +kernel⟩
  · exact ⟨0, 10, 0, 1, by decide +kernel⟩
  · exact ⟨0, 8, 0, 2, by decide +kernel⟩
  · exact ⟨1, 8, 0, 2, by decide +kernel⟩
  · exact ⟨2, 10, 0, 1, by decide +kernel⟩
  · exact ⟨0, 5, 2, 2, by decide +kernel⟩

private theorem block66 (n : ℕ) (hl : 66 ≤ n) (hu : n ≤ 81) : Claim n := by
  interval_cases n
  · exact ⟨0, 8, 1, 2, by decide +kernel⟩
  · exact ⟨1, 8, 1, 2, by decide +kernel⟩
  · exact ⟨0, 11, 0, 0, by decide +kernel⟩
  · exact ⟨1, 11, 0, 0, by decide +kernel⟩
  · exact ⟨4, 4, 2, 2, by decide +kernel⟩
  · exact ⟨0, 6, 2, 2, by decide +kernel⟩
  · exact ⟨0, 11, 0, 1, by decide +kernel⟩
  · exact ⟨1, 11, 0, 1, by decide +kernel⟩
  · exact ⟨2, 6, 2, 2, by decide +kernel⟩
  · exact ⟨0, 9, 1, 2, by decide +kernel⟩
  · exact ⟨0, 11, 1, 1, by decide +kernel⟩
  · exact ⟨1, 11, 1, 1, by decide +kernel⟩
  · exact ⟨0, 7, 2, 2, by decide +kernel⟩
  · exact ⟨1, 7, 2, 2, by decide +kernel⟩
  · exact ⟨0, 12, 0, 0, by decide +kernel⟩
  · exact ⟨0, 10, 0, 2, by decide +kernel⟩

private theorem block82 (n : ℕ) (hl : 82 ≤ n) (hu : n ≤ 97) : Claim n := by
  interval_cases n
  · exact ⟨1, 10, 0, 2, by decide +kernel⟩
  · exact ⟨2, 12, 0, 0, by decide +kernel⟩
  · exact ⟨0, 12, 0, 1, by decide +kernel⟩
  · exact ⟨0, 10, 1, 2, by decide +kernel⟩
  · exact ⟨0, 8, 2, 2, by decide +kernel⟩
  · exact ⟨1, 8, 2, 2, by decide +kernel⟩
  · exact ⟨0, 12, 1, 1, by decide +kernel⟩
  · exact ⟨1, 12, 1, 1, by decide +kernel⟩
  · exact ⟨3, 12, 0, 1, by decide +kernel⟩
  · exact ⟨2, 12, 1, 1, by decide +kernel⟩
  · exact ⟨0, 11, 0, 2, by decide +kernel⟩
  · exact ⟨0, 13, 0, 0, by decide +kernel⟩
  · exact ⟨1, 13, 0, 0, by decide +kernel⟩
  · exact ⟨0, 9, 2, 2, by decide +kernel⟩
  · exact ⟨0, 11, 1, 2, by decide +kernel⟩
  · exact ⟨0, 13, 0, 1, by decide +kernel⟩

private theorem block98 (n : ℕ) (hl : 98 ≤ n) (hu : n ≤ 113) : Claim n := by
  interval_cases n
  · exact ⟨1, 13, 0, 1, by decide +kernel⟩
  · exact ⟨2, 11, 1, 2, by decide +kernel⟩
  · exact ⟨2, 13, 0, 1, by decide +kernel⟩
  · exact ⟨0, 13, 1, 1, by decide +kernel⟩
  · exact ⟨1, 13, 1, 1, by decide +kernel⟩
  · exact ⟨3, 13, 0, 1, by decide +kernel⟩
  · exact ⟨0, 12, 0, 2, by decide +kernel⟩
  · exact ⟨0, 10, 2, 2, by decide +kernel⟩
  · exact ⟨1, 10, 2, 2, by decide +kernel⟩
  · exact ⟨0, 14, 0, 0, by decide +kernel⟩
  · exact ⟨0, 12, 1, 2, by decide +kernel⟩
  · exact ⟨1, 12, 1, 2, by decide +kernel⟩
  · exact ⟨2, 14, 0, 0, by decide +kernel⟩
  · exact ⟨0, 14, 0, 1, by decide +kernel⟩
  · exact ⟨1, 14, 0, 1, by decide +kernel⟩
  · exact ⟨3, 14, 0, 0, by decide +kernel⟩

private theorem block114 (n : ℕ) (hl : 114 ≤ n) (hu : n ≤ 129) : Claim n := by
  interval_cases n
  · exact ⟨2, 14, 0, 1, by decide +kernel⟩
  · exact ⟨0, 14, 1, 1, by decide +kernel⟩
  · exact ⟨0, 11, 2, 2, by decide +kernel⟩
  · exact ⟨0, 13, 0, 2, by decide +kernel⟩
  · exact ⟨1, 13, 0, 2, by decide +kernel⟩
  · exact ⟨2, 11, 2, 2, by decide +kernel⟩
  · exact ⟨2, 13, 0, 2, by decide +kernel⟩
  · exact ⟨0, 13, 1, 2, by decide +kernel⟩
  · exact ⟨0, 15, 0, 0, by decide +kernel⟩
  · exact ⟨1, 15, 0, 0, by decide +kernel⟩
  · exact ⟨2, 13, 1, 2, by decide +kernel⟩
  · exact ⟨2, 15, 0, 0, by decide +kernel⟩
  · exact ⟨0, 0, 0, 3, by decide +kernel⟩
  · exact ⟨0, 1, 0, 3, by decide +kernel⟩
  · exact ⟨0, 12, 2, 2, by decide +kernel⟩
  · exact ⟨0, 2, 0, 3, by decide +kernel⟩

private theorem block130 (n : ℕ) (hl : 130 ≤ n) (hu : n ≤ 145) : Claim n := by
  interval_cases n
  · exact ⟨0, 0, 1, 3, by decide +kernel⟩
  · exact ⟨0, 1, 1, 3, by decide +kernel⟩
  · exact ⟨0, 3, 0, 3, by decide +kernel⟩
  · exact ⟨0, 2, 1, 3, by decide +kernel⟩
  · exact ⟨1, 2, 1, 3, by decide +kernel⟩
  · exact ⟨0, 14, 1, 2, by decide +kernel⟩
  · exact ⟨0, 3, 1, 3, by decide +kernel⟩
  · exact ⟨1, 3, 1, 3, by decide +kernel⟩
  · exact ⟨0, 16, 0, 0, by decide +kernel⟩
  · exact ⟨1, 16, 0, 0, by decide +kernel⟩
  · exact ⟨0, 4, 1, 3, by decide +kernel⟩
  · exact ⟨0, 5, 0, 3, by decide +kernel⟩
  · exact ⟨0, 16, 0, 1, by decide +kernel⟩
  · exact ⟨1, 16, 0, 1, by decide +kernel⟩
  · exact ⟨2, 5, 0, 3, by decide +kernel⟩
  · exact ⟨0, 5, 1, 3, by decide +kernel⟩

private theorem block146 (n : ℕ) (hl : 146 ≤ n) (hu : n ≤ 161) : Claim n := by
  interval_cases n
  · exact ⟨0, 15, 0, 2, by decide +kernel⟩
  · exact ⟨0, 6, 0, 3, by decide +kernel⟩
  · exact ⟨1, 6, 0, 3, by decide +kernel⟩
  · exact ⟨2, 15, 0, 2, by decide +kernel⟩
  · exact ⟨0, 0, 2, 3, by decide +kernel⟩
  · exact ⟨0, 1, 2, 3, by decide +kernel⟩
  · exact ⟨1, 1, 2, 3, by decide +kernel⟩
  · exact ⟨0, 2, 2, 3, by decide +kernel⟩
  · exact ⟨0, 7, 0, 3, by decide +kernel⟩
  · exact ⟨0, 14, 2, 2, by decide +kernel⟩
  · exact ⟨0, 3, 2, 3, by decide +kernel⟩
  · exact ⟨1, 3, 2, 3, by decide +kernel⟩
  · exact ⟨0, 7, 1, 3, by decide +kernel⟩
  · exact ⟨0, 17, 0, 1, by decide +kernel⟩
  · exact ⟨0, 4, 2, 3, by decide +kernel⟩
  · exact ⟨1, 4, 2, 3, by decide +kernel⟩

private theorem block162 (n : ℕ) (hl : 162 ≤ n) (hu : n ≤ 177) : Claim n := by
  interval_cases n
  · exact ⟨0, 8, 0, 3, by decide +kernel⟩
  · exact ⟨0, 17, 1, 1, by decide +kernel⟩
  · exact ⟨1, 17, 1, 1, by decide +kernel⟩
  · exact ⟨0, 5, 2, 3, by decide +kernel⟩
  · exact ⟨0, 8, 1, 3, by decide +kernel⟩
  · exact ⟨1, 8, 1, 3, by decide +kernel⟩
  · exact ⟨2, 5, 2, 3, by decide +kernel⟩
  · exact ⟨2, 8, 1, 3, by decide +kernel⟩
  · exact ⟨0, 15, 2, 2, by decide +kernel⟩
  · exact ⟨0, 6, 2, 3, by decide +kernel⟩
  · exact ⟨1, 6, 2, 3, by decide +kernel⟩
  · exact ⟨0, 18, 0, 0, by decide +kernel⟩
  · exact ⟨1, 18, 0, 0, by decide +kernel⟩
  · exact ⟨0, 9, 1, 3, by decide +kernel⟩
  · exact ⟨1, 9, 1, 3, by decide +kernel⟩
  · exact ⟨0, 18, 0, 1, by decide +kernel⟩

private theorem block178 (n : ℕ) (hl : 178 ≤ n) (hu : n ≤ 193) : Claim n := by
  interval_cases n
  · exact ⟨0, 7, 2, 3, by decide +kernel⟩
  · exact ⟨0, 17, 0, 2, by decide +kernel⟩
  · exact ⟨1, 17, 0, 2, by decide +kernel⟩
  · exact ⟨0, 10, 0, 3, by decide +kernel⟩
  · exact ⟨1, 10, 0, 3, by decide +kernel⟩
  · exact ⟨0, 17, 1, 2, by decide +kernel⟩
  · exact ⟨1, 17, 1, 2, by decide +kernel⟩
  · exact ⟨0, 10, 1, 3, by decide +kernel⟩
  · exact ⟨0, 8, 2, 3, by decide +kernel⟩
  · exact ⟨1, 8, 2, 3, by decide +kernel⟩
  · exact ⟨2, 10, 1, 3, by decide +kernel⟩
  · exact ⟨2, 8, 2, 3, by decide +kernel⟩
  · exact ⟨5, 9, 1, 3, by decide +kernel⟩
  · exact ⟨3, 10, 1, 3, by decide +kernel⟩
  · exact ⟨0, 11, 0, 3, by decide +kernel⟩
  · exact ⟨1, 11, 0, 3, by decide +kernel⟩

private theorem block194 (n : ℕ) (hl : 194 ≤ n) (hu : n ≤ 200) : Claim n := by
  interval_cases n
  · exact ⟨5, 17, 0, 2, by decide +kernel⟩
  · exact ⟨0, 9, 2, 3, by decide +kernel⟩
  · exact ⟨0, 11, 1, 3, by decide +kernel⟩
  · exact ⟨0, 18, 0, 2, by decide +kernel⟩
  · exact ⟨1, 18, 0, 2, by decide +kernel⟩
  · exact ⟨2, 11, 1, 3, by decide +kernel⟩
  · exact ⟨0, 19, 1, 1, by decide +kernel⟩

theorem bounded : OMA.R_oeis_a303389_R1.H1 := by
  intro n hi lo
  obtain h2 | h18 | h34 | h50 | h66 | h82 | h98 | h114 | h130 | h146 | h162 | h178 | h194 :
    (2 ≤ n ∧ n ≤ 17) ∨ (18 ≤ n ∧ n ≤ 33) ∨ (34 ≤ n ∧ n ≤ 49) ∨ (50 ≤ n ∧ n ≤ 65) ∨ (66 ≤ n ∧ n ≤ 81) ∨ (82 ≤ n ∧ n ≤ 97) ∨ (98 ≤ n ∧ n ≤ 113) ∨ (114 ≤ n ∧ n ≤ 129) ∨ (130 ≤ n ∧ n ≤ 145) ∨ (146 ≤ n ∧ n ≤ 161) ∨ (162 ≤ n ∧ n ≤ 177) ∨ (178 ≤ n ∧ n ≤ 193) ∨ (194 ≤ n ∧ n ≤ 200) := by omega
  · exact block2 n h2.1 h2.2
  · exact block18 n h18.1 h18.2
  · exact block34 n h34.1 h34.2
  · exact block50 n h50.1 h50.2
  · exact block66 n h66.1 h66.2
  · exact block82 n h82.1 h82.2
  · exact block98 n h98.1 h98.2
  · exact block114 n h114.1 h114.2
  · exact block130 n h130.1 h130.2
  · exact block146 n h146.1 h146.2
  · exact block162 n h162.1 h162.2
  · exact block178 n h178.1 h178.2
  · exact block194 n h194.1 h194.2

end OMA.A303389Certificate

theorem OMA.solution : OMA.R_oeis_a303389_R1.H1 := OMA.A303389Certificate.bounded

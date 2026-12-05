import OMAStatements.S_oeis_a248035

-- Reduction oeis-a248035.R1 of A248035: least m with m + n dividing phi(m)^2 + phi(n)^2.
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main proves: explicit witnesses m <= n^2 for n < 33; for n = 33 no m <= 1089 works
-- (exhaustive kernel check) while m = 1523 does. H1, H2: a witness m <= n^2 for every n > 33,
-- split by whether n is prime.

namespace OMA.R_oeis_a248035_R1

open OMA.S_oeis_a248035

def H1 : Prop := ∀ n : ℕ, 33 < n → n.Prime →
  ∃ m : ℕ, 0 < m ∧ m ≤ n ^ 2 ∧ m + n ∣ Nat.totient m ^ 2 + Nat.totient n ^ 2

def H2 : Prop := ∀ n : ℕ, 33 < n → ¬ n.Prime →
  ∃ m : ℕ, 0 < m ∧ m ≤ n ^ 2 ∧ m + n ∣ Nat.totient m ^ 2 + Nat.totient n ^ 2

lemma small (n : ℕ) (h0 : 0 < n) (h : n < 33) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ^ 2 ∧ m + n ∣ Nat.totient m ^ 2 + Nat.totient n ^ 2 := by
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨1, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨15, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨14, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨8, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨9, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨30, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨30, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨14, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨6, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨9, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨8, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨55, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨60, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨9, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨4, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨83, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨28, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨25, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨71, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨9, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨1, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨24, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨4, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨43, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨32, by norm_num, by norm_num, by decide +kernel⟩

set_option maxRecDepth 100000 in
lemma none33_0 : ∀ k < 110, ¬ ((k + 0) + 33 ∣ Nat.totient (k + 0) ^ 2 + 400) := by decide +kernel

set_option maxRecDepth 100000 in
lemma none33_1 : ∀ k < 110, ¬ ((k + 110) + 33 ∣ Nat.totient (k + 110) ^ 2 + 400) := by decide +kernel

set_option maxRecDepth 100000 in
lemma none33_2 : ∀ k < 110, ¬ ((k + 220) + 33 ∣ Nat.totient (k + 220) ^ 2 + 400) := by decide +kernel

set_option maxRecDepth 100000 in
lemma none33_3 : ∀ k < 110, ¬ ((k + 330) + 33 ∣ Nat.totient (k + 330) ^ 2 + 400) := by decide +kernel

set_option maxRecDepth 100000 in
lemma none33_4 : ∀ k < 110, ¬ ((k + 440) + 33 ∣ Nat.totient (k + 440) ^ 2 + 400) := by decide +kernel

set_option maxRecDepth 100000 in
lemma none33_5 : ∀ k < 110, ¬ ((k + 550) + 33 ∣ Nat.totient (k + 550) ^ 2 + 400) := by decide +kernel

set_option maxRecDepth 100000 in
lemma none33_6 : ∀ k < 110, ¬ ((k + 660) + 33 ∣ Nat.totient (k + 660) ^ 2 + 400) := by decide +kernel

set_option maxRecDepth 100000 in
lemma none33_7 : ∀ k < 110, ¬ ((k + 770) + 33 ∣ Nat.totient (k + 770) ^ 2 + 400) := by decide +kernel

set_option maxRecDepth 100000 in
lemma none33_8 : ∀ k < 110, ¬ ((k + 880) + 33 ∣ Nat.totient (k + 880) ^ 2 + 400) := by decide +kernel

set_option maxRecDepth 100000 in
lemma none33_9 : ∀ k < 100, ¬ ((k + 990) + 33 ∣ Nat.totient (k + 990) ^ 2 + 400) := by decide +kernel

lemma none33 : ∀ m < 1090, ¬ (m + 33 ∣ Nat.totient m ^ 2 + 400) := by
  intro m hm
  rcases (show (0 ≤ m ∧ m < 110) ∨ (110 ≤ m ∧ m < 220) ∨ (220 ≤ m ∧ m < 330) ∨ (330 ≤ m ∧ m < 440) ∨ (440 ≤ m ∧ m < 550) ∨ (550 ≤ m ∧ m < 660) ∨ (660 ≤ m ∧ m < 770) ∨ (770 ≤ m ∧ m < 880) ∨ (880 ≤ m ∧ m < 990) ∨ (990 ≤ m ∧ m < 1090) by omega) with h | h | h | h | h | h | h | h | h | h
  · have := none33_0 (m - 0) (by omega); rwa [show m - 0 + 0 = m by omega] at this
  · have := none33_1 (m - 110) (by omega); rwa [show m - 110 + 110 = m by omega] at this
  · have := none33_2 (m - 220) (by omega); rwa [show m - 220 + 220 = m by omega] at this
  · have := none33_3 (m - 330) (by omega); rwa [show m - 330 + 330 = m by omega] at this
  · have := none33_4 (m - 440) (by omega); rwa [show m - 440 + 440 = m by omega] at this
  · have := none33_5 (m - 550) (by omega); rwa [show m - 550 + 550 = m by omega] at this
  · have := none33_6 (m - 660) (by omega); rwa [show m - 660 + 660 = m by omega] at this
  · have := none33_7 (m - 770) (by omega); rwa [show m - 770 + 770 = m by omega] at this
  · have := none33_8 (m - 880) (by omega); rwa [show m - 880 + 880 = m by omega] at this
  · have := none33_9 (m - 990) (by omega); rwa [show m - 990 + 990 = m by omega] at this

lemma tot33 : Nat.totient 33 = 20 := by decide +kernel

lemma big33 : 1523 + 33 ∣ Nat.totient 1523 ^ 2 + Nat.totient 33 ^ 2 := by
  rw [Nat.totient_prime (by norm_num), tot33]; norm_num

lemma large (h1 : H1) (h2 : H2) (n : ℕ) (hn : 33 < n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ^ 2 ∧ m + n ∣ Nat.totient m ^ 2 + Nat.totient n ^ 2 := by
  by_cases hp : n.Prime
  · exact h1 n hn hp
  · exact h2 n hn hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248035.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun n hn => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases lt_trichotomy n 33 with hlt | rfl | hgt
    · obtain ⟨m, hm, -, hd⟩ := small n hn hlt
      exact ⟨m, hm, hd⟩
    · exact ⟨1523, by norm_num, big33⟩
    · obtain ⟨m, hm, -, hd⟩ := large h1 h2 n hgt
      exact ⟨m, hm, hd⟩
  · rintro rfl
    obtain ⟨m, -, hm, hd⟩ := h
    rw [tot33] at hd
    exact none33 m (by norm_num at hm; omega) (by simpa using hd)
  · rcases lt_trichotomy n 33 with hlt | rfl | hgt
    · exact small n hn hlt
    · exact absurd rfl h
    · exact large h1 h2 n hgt

end OMA.R_oeis_a248035_R1

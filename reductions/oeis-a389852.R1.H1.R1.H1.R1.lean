import OMAReductions.R_oeis_a389852_R1_H1_R1

/-!
Reduction oeis-a389852.R1.H1.R1.H1.R1 of step oeis-a389852.R1.H1.R1.H1
(cube-free even n > 1000 with 3 ∣ n).

1. Eliminates n ≡ 0 (mod 54) (27 ∣ n) and n ≡ 0 (mod 8) (8 ∣ n) directly from the
   cube-free hypothesis.
2. Eliminates 100% of n ≡ 18 (mod 54) via the degree-2/3 polynomial identity:
     n = 54*s + 18:
       d = 3*s^3 + 39*s^2 + 168*s + 244, x = 3*s^2 + 30*s + 71,
       y = 6*s^2 + 51*s + 106, z = 3*s^3 + 39*s^2 + 168*s + 235.
3. Eliminates nine additional linear congruence families (allowing negative initial offsets
   shifted above 1000): 666/324, 666/342, 750/564, 1644/1350, 2142/414, 2478/630,
   2934/594, 2934/2340, and 3438/1368.
4. Splits the remaining even classes into n ≡ 36 (mod 54) (H1, the only remaining 9 ∣ n case),
   n ≡ 6 (mod 18) (H2), and n ≡ 12 (mod 18) (H3).
-/

namespace OMA.R_oeis_a389852_R1_H1_R1_H1_R1

open OMA.R_oeis_a389852_R1_H1_R1

private lemma split_54_18 (n : ℕ) (h3 : n % 3 = 0) (h2 : n % 2 = 0)
    (h0 : n % 54 ≠ 0) (h18 : n % 54 ≠ 18) :
    n % 54 = 36 ∨ n % 18 = 6 ∨ n % 18 = 12 := by
  omega

/-- Remaining even cube-free multiples of 3 with n ≡ 36 (mod 54). -/
def H1 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 54 = 36 → n % 8 ≠ 0 →
    n % 234 ≠ 0 → n % 468 ≠ 342 → n % 750 ≠ 186 → n % 750 ≠ 564 →
    n % 798 ≠ 702 → n % 798 ≠ 96 → n % 666 ≠ 126 → n % 666 ≠ 324 →
    n % 666 ≠ 342 → n % 1008 ≠ 126 → n % 1008 ≠ 882 → n % 1644 ≠ 1350 →
    n % 1758 ≠ 552 → n % 2142 ≠ 414 → n % 2478 ≠ 630 → n % 2604 ≠ 930 →
    n % 2934 ≠ 594 → n % 2934 ≠ 2340 → n % 3438 ≠ 1368 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- Remaining even cube-free multiples of 3 with n ≡ 6 (mod 18). -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 18 = 6 → n % 8 ≠ 0 →
    n % 750 ≠ 186 → n % 750 ≠ 564 → n % 798 ≠ 702 → n % 798 ≠ 96 →
    n % 1644 ≠ 1350 → n % 1758 ≠ 552 → n % 2478 ≠ 630 → n % 2604 ≠ 930 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- Remaining even cube-free multiples of 3 with n ≡ 12 (mod 18). -/
def H3 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 18 = 12 → n % 8 ≠ 0 →
    n % 750 ≠ 186 → n % 750 ≠ 564 → n % 798 ≠ 702 → n % 798 ≠ 96 →
    n % 1644 ≠ 1350 → n % 1758 ≠ 552 → n % 2478 ≠ 630 → n % 2604 ≠ 930 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → H3 → OMA.R_oeis_a389852_R1_H1_R1.H1 := by
  intro h1 h2 h3 n hn hcf hm3 hm2 _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 hloc
  have h54_0 : n % 54 ≠ 0 := fun hz => hcf 3 (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
  have h8_0 : n % 8 ≠ 0 := fun hz => hcf 2 (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
  by_cases h54_18 : n % 54 = 18
  · obtain ⟨s, rfl⟩ : ∃ s, n = 54 * s + 18 := ⟨(n - 18) / 54, by omega⟩
    exact ⟨3 * s ^ 3 + 39 * s ^ 2 + 168 * s + 244, 3 * s ^ 2 + 30 * s + 71,
      6 * s ^ 2 + 51 * s + 106, 3 * s ^ 3 + 39 * s ^ 2 + 168 * s + 235,
      by positivity, by positivity, by positivity, by positivity, by ring⟩
  by_cases d1 : n % 666 = 324
  · obtain ⟨s, rfl⟩ : ∃ s, n = 666 * s + 1656 := ⟨(n - 1656) / 666, by omega⟩
    exact ⟨6 * s + 17, 3 * s + 2, 4 * s + 9, 5 * s + 18,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases d2 : n % 666 = 342
  · obtain ⟨s, rfl⟩ : ∃ s, n = 666 * s + 1008 := ⟨(n - 1008) / 666, by omega⟩
    exact ⟨6 * s + 7, 3 * s + 10, 4 * s + 7, 5 * s + 2,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases d3 : n % 750 = 564
  · obtain ⟨s, rfl⟩ : ∃ s, n = 750 * s + 1314 := ⟨(n - 1314) / 750, by omega⟩
    exact ⟨25 * s + 46, 4 * s + 3, 17 * s + 34, 22 * s + 39,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases d4 : n % 1644 = 1350
  · obtain ⟨s, rfl⟩ : ∃ s, n = 1644 * s + 1350 := ⟨(n - 1350) / 1644, by omega⟩
    exact ⟨44 * s + 35, 16 * s + 17, 23 * s + 15, 41 * s + 33,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases d5 : n % 2142 = 414
  · obtain ⟨s, rfl⟩ : ∃ s, n = 2142 * s + 2556 := ⟨(n - 2556) / 2142, by omega⟩
    exact ⟨20 * s + 23, 7 * s + 14, 14 * s + 11, 17 * s + 22,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases d6 : n % 2478 = 630
  · obtain ⟨s, rfl⟩ : ∃ s, n = 2478 * s + 3108 := ⟨(n - 3108) / 2478, by omega⟩
    exact ⟨20 * s + 17, 7 * s + 16, 14 * s + 13, 17 * s + 12,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases d7 : n % 2934 = 594
  · obtain ⟨s, rfl⟩ : ∃ s, n = 2934 * s + 3528 := ⟨(n - 3528) / 2934, by omega⟩
    exact ⟨29 * s + 38, 11 * s + 11, 15 * s + 13, 27 * s + 38,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases d8 : n % 2934 = 2340
  · obtain ⟨s, rfl⟩ : ∃ s, n = 2934 * s + 2340 := ⟨(n - 2340) / 2934, by omega⟩
    exact ⟨29 * s + 20, 11 * s + 11, 15 * s + 17, 27 * s + 16,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases d9 : n % 3438 = 1368
  · obtain ⟨s, rfl⟩ : ∃ s, n = 3438 * s + 1368 := ⟨(n - 1368) / 3438, by omega⟩
    exact ⟨25 * s + 8, 4 * s + 5, 17 * s + 12, 22 * s + 3,
      by omega, by omega, by omega, by omega, by ring⟩
  have hsplit : n % 54 = 36 ∨ n % 18 = 6 ∨ n % 18 = 12 :=
    split_54_18 n hm3 hm2 h54_0 h54_18
  rcases hsplit with hm36 | hm6 | hm12
  · exact h1 n hn hcf hm36 h8_0 c0 c1 c2 d3 c3 c4 c5 d1 d2 c6 c7 d4 c8 d5 d6 c9 d7 d8 d9 hloc
  · exact h2 n hn hcf hm6 h8_0 c2 d3 c3 c4 d4 c8 d6 c9 hloc
  · exact h3 n hn hcf hm12 h8_0 c2 d3 c3 c4 d4 c8 d6 c9 hloc

end OMA.R_oeis_a389852_R1_H1_R1_H1_R1

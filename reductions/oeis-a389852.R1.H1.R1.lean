import OMAReductions.R_oeis_a389852_R1

/-!
Reduction oeis-a389852.R1.H1.R1 of step oeis-a389852.R1.H1 (cube-free n > 1000 with 3 ∣ n).

Each cube identity α³ + β³ + γ³ = δ³ (here 3,4,5,6 / 1,6,8,9 / 3,10,18,19 / 7,14,17,20 /
11,15,27,29 / 6,32,33,41 and others) gives linear families
d = δt + e, x = αt + a, y = βt + b, z = γt + c with α²a + β²b + γ²c = δ²e, so the cubic and
quadratic terms cancel and x³ + y³ + z³ - d³ = L t + K.  The 19 families below have
1 ≤ K ≤ 1001 and residues K mod L divisible by 3, so every n > 1000 in such a class is proved
outright.  They cover about 7 percent of the cube-free residues left open by step H1.

  n = 312t + 243:  d = 41t + 11, x = 2t + 6, y = 17t + 3, z = 40t + 11
  n = 288t + 513:  d = 9t + 17, x = 1t + 1, y = 6t + 8, z = 8t + 17
  n = 288t + 351:  d = 9t + 10, x = 1t + 2, y = 6t + 10, z = 8t + 7
  n = 492t + 189:  d = 25t + 6, x = 4t + 5, y = 17t + 6, z = 22t + 4
  n = 492t + 795:  d = 25t + 44, x = 4t + 3, y = 17t + 28, z = 22t + 40
  n = 468t + 810:  d = 19t + 18, x = 3t + 10, y = 10t + 9, z = 18t + 17
  n = 396t + 513:  d = 6t + 8, x = 3t + 8, y = 4t + 1, z = 5t + 8
  n = 396t + 675:  d = 6t + 10, x = 3t + 1, y = 4t + 11, z = 5t + 7
  n = 750t + 936:  d = 25t + 29, x = 4t + 9, y = 17t + 17, z = 22t + 27
  n = 798t + 702:  d = 20t + 17, x = 7t + 8, y = 14t + 15, z = 17t + 12
  n = 798t + 894:  d = 20t + 23, x = 7t + 6, y = 14t + 13, z = 17t + 22
  n = 666t + 792:  d = 9t + 4, x = 1t + 8, y = 6t + 7, z = 8t + 1
  n = 1092t + 975:  d = 20t + 17, x = 7t + 4, y = 14t + 16, z = 17t + 12
  n = 1008t + 126:  d = 58t + 3, x = 15t + 5, y = 42t + 1, z = 49t + 3
  n = 1008t + 882:  d = 70t + 55, x = 7t + 10, y = 54t + 41, z = 57t + 46
  n = 1758t + 552:  d = 41t + 2, x = 2t + 7, y = 17t + 6, z = 40t + 1
  n = 2604t + 930:  d = 71t + 20, x = 14t + 7, y = 23t + 12, z = 70t + 19
  n = 3174t + 825:  d = 53t + 15, x = 29t + 11, y = 34t + 5, z = 44t + 14
  n = 3708t + 999:  d = 44t + 9, x = 16t + 8, y = 23t + 10, z = 41t + 6

All moduli L are even, so each family has a fixed parity.  The remaining classes are split
by parity, one hypothesis each, listing only the families of that parity.
-/

namespace OMA.R_oeis_a389852_R1_H1_R1

/-- The remaining classes of step H1 with n even. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 3 = 0 → n % 2 = 0 →
    n % 126 ≠ 63 → n % 234 ≠ 0 →
    n % 468 ≠ 342 → n % 750 ≠ 186 → n % 798 ≠ 702 → n % 798 ≠ 96 → n % 666 ≠ 126 →
    n % 1008 ≠ 126 → n % 1008 ≠ 882 → n % 1758 ≠ 552 → n % 2604 ≠ 930 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- The remaining classes of step H1 with n odd. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 3 = 0 → n % 2 = 1 →
    n % 126 ≠ 63 → n % 234 ≠ 0 →
    n % 312 ≠ 243 → n % 288 ≠ 225 → n % 288 ≠ 63 → n % 492 ≠ 189 → n % 492 ≠ 303 →
    n % 396 ≠ 117 → n % 396 ≠ 279 → n % 1092 ≠ 975 → n % 3174 ≠ 825 → n % 3708 ≠ 999 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a389852_R1.H1 := by
  intro h1 h2 n hn hcf h3 h63 h0 hloc
  by_cases c0 : n % 312 = 243
  · obtain ⟨t, rfl⟩ : ∃ t, n = 312 * t + 243 := ⟨(n - 243) / 312, by omega⟩
    exact ⟨41 * t + 11, 2 * t + 6, 17 * t + 3, 40 * t + 11,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c1 : n % 288 = 225
  · obtain ⟨t, rfl⟩ : ∃ t, n = 288 * t + 513 := ⟨(n - 513) / 288, by omega⟩
    exact ⟨9 * t + 17, 1 * t + 1, 6 * t + 8, 8 * t + 17,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c2 : n % 288 = 63
  · obtain ⟨t, rfl⟩ : ∃ t, n = 288 * t + 351 := ⟨(n - 351) / 288, by omega⟩
    exact ⟨9 * t + 10, 1 * t + 2, 6 * t + 10, 8 * t + 7,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c3 : n % 492 = 189
  · obtain ⟨t, rfl⟩ : ∃ t, n = 492 * t + 189 := ⟨(n - 189) / 492, by omega⟩
    exact ⟨25 * t + 6, 4 * t + 5, 17 * t + 6, 22 * t + 4,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c4 : n % 492 = 303
  · obtain ⟨t, rfl⟩ : ∃ t, n = 492 * t + 795 := ⟨(n - 795) / 492, by omega⟩
    exact ⟨25 * t + 44, 4 * t + 3, 17 * t + 28, 22 * t + 40,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c5 : n % 468 = 342
  · obtain ⟨t, rfl⟩ : ∃ t, n = 468 * t + 810 := ⟨(n - 810) / 468, by omega⟩
    exact ⟨19 * t + 18, 3 * t + 10, 10 * t + 9, 18 * t + 17,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c6 : n % 396 = 117
  · obtain ⟨t, rfl⟩ : ∃ t, n = 396 * t + 513 := ⟨(n - 513) / 396, by omega⟩
    exact ⟨6 * t + 8, 3 * t + 8, 4 * t + 1, 5 * t + 8,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c7 : n % 396 = 279
  · obtain ⟨t, rfl⟩ : ∃ t, n = 396 * t + 675 := ⟨(n - 675) / 396, by omega⟩
    exact ⟨6 * t + 10, 3 * t + 1, 4 * t + 11, 5 * t + 7,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c8 : n % 750 = 186
  · obtain ⟨t, rfl⟩ : ∃ t, n = 750 * t + 936 := ⟨(n - 936) / 750, by omega⟩
    exact ⟨25 * t + 29, 4 * t + 9, 17 * t + 17, 22 * t + 27,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c9 : n % 798 = 702
  · obtain ⟨t, rfl⟩ : ∃ t, n = 798 * t + 702 := ⟨(n - 702) / 798, by omega⟩
    exact ⟨20 * t + 17, 7 * t + 8, 14 * t + 15, 17 * t + 12,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c10 : n % 798 = 96
  · obtain ⟨t, rfl⟩ : ∃ t, n = 798 * t + 894 := ⟨(n - 894) / 798, by omega⟩
    exact ⟨20 * t + 23, 7 * t + 6, 14 * t + 13, 17 * t + 22,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c11 : n % 666 = 126
  · obtain ⟨t, rfl⟩ : ∃ t, n = 666 * t + 792 := ⟨(n - 792) / 666, by omega⟩
    exact ⟨9 * t + 4, 1 * t + 8, 6 * t + 7, 8 * t + 1,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c12 : n % 1092 = 975
  · obtain ⟨t, rfl⟩ : ∃ t, n = 1092 * t + 975 := ⟨(n - 975) / 1092, by omega⟩
    exact ⟨20 * t + 17, 7 * t + 4, 14 * t + 16, 17 * t + 12,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c13 : n % 1008 = 126
  · obtain ⟨t, rfl⟩ : ∃ t, n = 1008 * t + 126 := ⟨(n - 126) / 1008, by omega⟩
    exact ⟨58 * t + 3, 15 * t + 5, 42 * t + 1, 49 * t + 3,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c14 : n % 1008 = 882
  · obtain ⟨t, rfl⟩ : ∃ t, n = 1008 * t + 882 := ⟨(n - 882) / 1008, by omega⟩
    exact ⟨70 * t + 55, 7 * t + 10, 54 * t + 41, 57 * t + 46,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c15 : n % 1758 = 552
  · obtain ⟨t, rfl⟩ : ∃ t, n = 1758 * t + 552 := ⟨(n - 552) / 1758, by omega⟩
    exact ⟨41 * t + 2, 2 * t + 7, 17 * t + 6, 40 * t + 1,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c16 : n % 2604 = 930
  · obtain ⟨t, rfl⟩ : ∃ t, n = 2604 * t + 930 := ⟨(n - 930) / 2604, by omega⟩
    exact ⟨71 * t + 20, 14 * t + 7, 23 * t + 12, 70 * t + 19,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c17 : n % 3174 = 825
  · obtain ⟨t, rfl⟩ : ∃ t, n = 3174 * t + 825 := ⟨(n - 825) / 3174, by omega⟩
    exact ⟨53 * t + 15, 29 * t + 11, 34 * t + 5, 44 * t + 14,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c18 : n % 3708 = 999
  · obtain ⟨t, rfl⟩ : ∃ t, n = 3708 * t + 999 := ⟨(n - 999) / 3708, by omega⟩
    exact ⟨44 * t + 9, 16 * t + 8, 23 * t + 10, 41 * t + 6,
      by omega, by omega, by omega, by omega, by ring⟩
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · exact h1 n hn hcf h3 hp h63 h0 c5 c8 c9 c10 c11 c13 c14 c15 c16 hloc
  · exact h2 n hn hcf h3 hp h63 h0 c0 c1 c2 c3 c4 c6 c7 c12 c17 c18 hloc

end OMA.R_oeis_a389852_R1_H1_R1

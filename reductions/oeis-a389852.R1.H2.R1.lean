import OMAReductions.R_oeis_a389852_R1

/-!
Reduction oeis-a389852.R1.H2.R1 of step oeis-a389852.R1.H2 (cube-free n > 1000 with 3 ∤ n).

Each cube identity α³ + β³ + γ³ = δ³ (here 3,4,5,6 / 1,6,8,9 / 3,10,18,19 / 7,14,17,20 /
11,15,27,29 / 6,32,33,41 and others) gives linear families
d = δt + e, x = αt + a, y = βt + b, z = γt + c with α²a + β²b + γ²c = δ²e, so the cubic and
quadratic terms cancel and x³ + y³ + z³ - d³ = L t + K.  The 25 families below have
1 ≤ K ≤ 1001 and residues K mod L prime to 3, so every n > 1000 in such a class is proved
outright.  They cover about 15 percent of the residues left open by step H2.

  n = 72t + 304:  d = 9t + 49, x = 1t + 1, y = 6t + 32, z = 8t + 44
  n = 72t + 128:  d = 9t + 5, x = 1t + 5, y = 6t + 4, z = 8t + 4
  n = 144t + 136:  d = 6t + 6, x = 3t + 1, y = 4t + 2, z = 5t + 7
  n = 144t + 152:  d = 6t + 6, x = 3t + 5, y = 4t + 6, z = 5t + 3
  n = 216t + 955:  d = 9t + 41, x = 1t + 1, y = 6t + 30, z = 8t + 35
  n = 216t + 341:  d = 9t + 13, x = 1t + 5, y = 6t + 6, z = 8t + 13
  n = 234t + 344:  d = 6t + 11, x = 3t + 1, y = 4t + 7, z = 5t + 11
  n = 234t + 358:  d = 6t + 7, x = 3t + 8, y = 4t + 5, z = 5t + 4
  n = 234t + 566:  d = 9t + 21, x = 1t + 1, y = 6t + 17, z = 8t + 17
  n = 234t + 136:  d = 9t + 6, x = 1t + 2, y = 6t + 1, z = 8t + 7
  n = 378t + 406:  d = 9t + 8, x = 1t + 4, y = 6t + 9, z = 8t + 5
  n = 486t + 334:  d = 29t + 23, x = 11t + 5, y = 15t + 12, z = 27t + 22
  n = 486t + 152:  d = 29t + 6, x = 11t + 6, y = 15t + 3, z = 27t + 5
  n = 360t + 872:  d = 6t + 16, x = 3t + 3, y = 4t + 14, z = 5t + 13
  n = 576t + 640:  d = 6t + 6, x = 3t + 7, y = 4t + 8, z = 5t + 1
  n = 414t + 415:  d = 6t + 5, x = 3t + 3, y = 4t + 8, z = 5t + 1
  n = 414t + 827:  d = 6t + 13, x = 3t + 6, y = 4t + 4, z = 5t + 14
  n = 414t + 629:  d = 6t + 7, x = 3t + 9, y = 4t + 6, z = 5t + 3
  n = 360t + 568:  d = 6t + 8, x = 3t + 9, y = 4t + 2, z = 5t + 7
  n = 630t + 539:  d = 19t + 4, x = 3t + 8, y = 10t + 4, z = 18t + 3
  n = 882t + 217:  d = 41t + 10, x = 6t + 1, y = 32t + 10, z = 33t + 6
  n = 882t + 665:  d = 41t + 31, x = 6t + 5, y = 32t + 22, z = 33t + 27
  n = 702t + 793:  d = 19t + 13, x = 3t + 9, y = 10t + 4, z = 18t + 13
  n = 2394t + 938:  d = 29t + 15, x = 11t + 6, y = 15t + 1, z = 27t + 16
  n = 2034t + 793:  d = 103t + 45, x = 12t + 4, y = 31t + 9, z = 102t + 45

All moduli L are even, so each family has a fixed parity.  The remaining classes are split
by parity, one hypothesis each, listing only the families of that parity.
-/

namespace OMA.R_oeis_a389852_R1_H2_R1

/-- The remaining classes of step H2 with n even. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 3 ≠ 0 → n % 2 = 0 →
    n % 18 ≠ 7 → n % 18 ≠ 11 → n % 36 ≠ 1 → n % 36 ≠ 35 →
    n % 90 ≠ 26 → n % 90 ≠ 64 →
    n % 72 ≠ 16 → n % 72 ≠ 56 → n % 144 ≠ 136 → n % 144 ≠ 8 → n % 234 ≠ 110 →
    n % 234 ≠ 124 → n % 234 ≠ 98 → n % 234 ≠ 136 → n % 378 ≠ 28 → n % 486 ≠ 334 →
    n % 486 ≠ 152 → n % 360 ≠ 152 → n % 576 ≠ 64 → n % 360 ≠ 208 → n % 2394 ≠ 938 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- The remaining classes of step H2 with n odd. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 3 ≠ 0 → n % 2 = 1 →
    n % 18 ≠ 7 → n % 18 ≠ 11 → n % 36 ≠ 1 → n % 36 ≠ 35 →
    n % 90 ≠ 26 → n % 90 ≠ 64 →
    n % 216 ≠ 91 → n % 216 ≠ 125 → n % 414 ≠ 1 → n % 414 ≠ 413 → n % 414 ≠ 215 →
    n % 630 ≠ 539 → n % 882 ≠ 217 → n % 882 ≠ 665 → n % 702 ≠ 91 → n % 2034 ≠ 793 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a389852_R1.H2 := by
  intro h1 h2 n hn hcf h3 h7 h11 h1' h35 h26 h64 hloc
  by_cases c0 : n % 72 = 16
  · obtain ⟨t, rfl⟩ : ∃ t, n = 72 * t + 304 := ⟨(n - 304) / 72, by omega⟩
    exact ⟨9 * t + 49, 1 * t + 1, 6 * t + 32, 8 * t + 44,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c1 : n % 72 = 56
  · obtain ⟨t, rfl⟩ : ∃ t, n = 72 * t + 128 := ⟨(n - 128) / 72, by omega⟩
    exact ⟨9 * t + 5, 1 * t + 5, 6 * t + 4, 8 * t + 4,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c2 : n % 144 = 136
  · obtain ⟨t, rfl⟩ : ∃ t, n = 144 * t + 136 := ⟨(n - 136) / 144, by omega⟩
    exact ⟨6 * t + 6, 3 * t + 1, 4 * t + 2, 5 * t + 7,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c3 : n % 144 = 8
  · obtain ⟨t, rfl⟩ : ∃ t, n = 144 * t + 152 := ⟨(n - 152) / 144, by omega⟩
    exact ⟨6 * t + 6, 3 * t + 5, 4 * t + 6, 5 * t + 3,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c4 : n % 216 = 91
  · obtain ⟨t, rfl⟩ : ∃ t, n = 216 * t + 955 := ⟨(n - 955) / 216, by omega⟩
    exact ⟨9 * t + 41, 1 * t + 1, 6 * t + 30, 8 * t + 35,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c5 : n % 216 = 125
  · obtain ⟨t, rfl⟩ : ∃ t, n = 216 * t + 341 := ⟨(n - 341) / 216, by omega⟩
    exact ⟨9 * t + 13, 1 * t + 5, 6 * t + 6, 8 * t + 13,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c6 : n % 234 = 110
  · obtain ⟨t, rfl⟩ : ∃ t, n = 234 * t + 344 := ⟨(n - 344) / 234, by omega⟩
    exact ⟨6 * t + 11, 3 * t + 1, 4 * t + 7, 5 * t + 11,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c7 : n % 234 = 124
  · obtain ⟨t, rfl⟩ : ∃ t, n = 234 * t + 358 := ⟨(n - 358) / 234, by omega⟩
    exact ⟨6 * t + 7, 3 * t + 8, 4 * t + 5, 5 * t + 4,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c8 : n % 234 = 98
  · obtain ⟨t, rfl⟩ : ∃ t, n = 234 * t + 566 := ⟨(n - 566) / 234, by omega⟩
    exact ⟨9 * t + 21, 1 * t + 1, 6 * t + 17, 8 * t + 17,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c9 : n % 234 = 136
  · obtain ⟨t, rfl⟩ : ∃ t, n = 234 * t + 136 := ⟨(n - 136) / 234, by omega⟩
    exact ⟨9 * t + 6, 1 * t + 2, 6 * t + 1, 8 * t + 7,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c10 : n % 378 = 28
  · obtain ⟨t, rfl⟩ : ∃ t, n = 378 * t + 406 := ⟨(n - 406) / 378, by omega⟩
    exact ⟨9 * t + 8, 1 * t + 4, 6 * t + 9, 8 * t + 5,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c11 : n % 486 = 334
  · obtain ⟨t, rfl⟩ : ∃ t, n = 486 * t + 334 := ⟨(n - 334) / 486, by omega⟩
    exact ⟨29 * t + 23, 11 * t + 5, 15 * t + 12, 27 * t + 22,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c12 : n % 486 = 152
  · obtain ⟨t, rfl⟩ : ∃ t, n = 486 * t + 152 := ⟨(n - 152) / 486, by omega⟩
    exact ⟨29 * t + 6, 11 * t + 6, 15 * t + 3, 27 * t + 5,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c13 : n % 360 = 152
  · obtain ⟨t, rfl⟩ : ∃ t, n = 360 * t + 872 := ⟨(n - 872) / 360, by omega⟩
    exact ⟨6 * t + 16, 3 * t + 3, 4 * t + 14, 5 * t + 13,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c14 : n % 576 = 64
  · obtain ⟨t, rfl⟩ : ∃ t, n = 576 * t + 640 := ⟨(n - 640) / 576, by omega⟩
    exact ⟨6 * t + 6, 3 * t + 7, 4 * t + 8, 5 * t + 1,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c15 : n % 414 = 1
  · obtain ⟨t, rfl⟩ : ∃ t, n = 414 * t + 415 := ⟨(n - 415) / 414, by omega⟩
    exact ⟨6 * t + 5, 3 * t + 3, 4 * t + 8, 5 * t + 1,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c16 : n % 414 = 413
  · obtain ⟨t, rfl⟩ : ∃ t, n = 414 * t + 827 := ⟨(n - 827) / 414, by omega⟩
    exact ⟨6 * t + 13, 3 * t + 6, 4 * t + 4, 5 * t + 14,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c17 : n % 414 = 215
  · obtain ⟨t, rfl⟩ : ∃ t, n = 414 * t + 629 := ⟨(n - 629) / 414, by omega⟩
    exact ⟨6 * t + 7, 3 * t + 9, 4 * t + 6, 5 * t + 3,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c18 : n % 360 = 208
  · obtain ⟨t, rfl⟩ : ∃ t, n = 360 * t + 568 := ⟨(n - 568) / 360, by omega⟩
    exact ⟨6 * t + 8, 3 * t + 9, 4 * t + 2, 5 * t + 7,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c19 : n % 630 = 539
  · obtain ⟨t, rfl⟩ : ∃ t, n = 630 * t + 539 := ⟨(n - 539) / 630, by omega⟩
    exact ⟨19 * t + 4, 3 * t + 8, 10 * t + 4, 18 * t + 3,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c20 : n % 882 = 217
  · obtain ⟨t, rfl⟩ : ∃ t, n = 882 * t + 217 := ⟨(n - 217) / 882, by omega⟩
    exact ⟨41 * t + 10, 6 * t + 1, 32 * t + 10, 33 * t + 6,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c21 : n % 882 = 665
  · obtain ⟨t, rfl⟩ : ∃ t, n = 882 * t + 665 := ⟨(n - 665) / 882, by omega⟩
    exact ⟨41 * t + 31, 6 * t + 5, 32 * t + 22, 33 * t + 27,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c22 : n % 702 = 91
  · obtain ⟨t, rfl⟩ : ∃ t, n = 702 * t + 793 := ⟨(n - 793) / 702, by omega⟩
    exact ⟨19 * t + 13, 3 * t + 9, 10 * t + 4, 18 * t + 13,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c23 : n % 2394 = 938
  · obtain ⟨t, rfl⟩ : ∃ t, n = 2394 * t + 938 := ⟨(n - 938) / 2394, by omega⟩
    exact ⟨29 * t + 15, 11 * t + 6, 15 * t + 1, 27 * t + 16,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c24 : n % 2034 = 793
  · obtain ⟨t, rfl⟩ : ∃ t, n = 2034 * t + 793 := ⟨(n - 793) / 2034, by omega⟩
    exact ⟨103 * t + 45, 12 * t + 4, 31 * t + 9, 102 * t + 45,
      by omega, by omega, by omega, by omega, by ring⟩
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · exact h1 n hn hcf h3 hp h7 h11 h1' h35 h26 h64 c0 c1 c2 c3 c6 c7 c8 c9 c10 c11 c12 c13 c14 c18 c23 hloc
  · exact h2 n hn hcf h3 hp h7 h11 h1' h35 h26 h64 c4 c5 c15 c16 c17 c19 c20 c21 c22 c24 hloc

end OMA.R_oeis_a389852_R1_H2_R1

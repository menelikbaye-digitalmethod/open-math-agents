import OMAReductions.R_oeis_a389852_R1_H2_R1

/-!
Reduction oeis-a389852.R1.H2.R1.H1.R1 of step oeis-a389852.R1.H2.R1.H1
(even cube-free n > 1000 with 3 ∤ n).

1. Cube-freeness eliminates n % 8 = 0 (2^3 ∣ n), subsuming the seven parent
   exclusions n % 72 ≠ 56, n % 144 ≠ 8, n % 360 ≠ 152, n % 72 ≠ 16,
   n % 144 ≠ 136, n % 576 ≠ 64, and n % 360 ≠ 208.

2. Three degree-2/3 polynomial identities eliminate 100% of n % 54 = 38,
   n % 162 = 128, and n % 162 = 74 for all n > 1000:
   - n = 54 * t + 1010:
     d = 9 * t ^ 3 + 522 * t ^ 2 + 10089 * t + 64979,
     x = 3 * t ^ 2 + 120 * t + 1196,
     y = 6 * t ^ 2 + 231 * t + 2221,
     z = 9 * t ^ 3 + 522 * t ^ 2 + 10089 * t + 64978
   - n = 162 * t + 1100:
     d = 12 * t ^ 3 + 252 * t ^ 2 + 1773 * t + 4175,
     x = 6 * t ^ 2 + 81 * t + 276,
     y = 6 * t ^ 2 + 87 * t + 315,
     z = 12 * t ^ 3 + 252 * t ^ 2 + 1773 * t + 4174
   - n = 162 * t + 1046:
     d = 3 * t ^ 3 + 72 * t ^ 2 + 567 * t + 1466,
     x = 3 * t ^ 2 + 48 * t + 186,
     y = 3 * t + 21,
     z = 3 * t ^ 3 + 72 * t ^ 2 + 567 * t + 1465

3. Four new linear families eliminate n % 378 = 224, n % 666 = 2,
   n % 666 = 664, and n % 1188 = 1072 for all n > 1000:
   - n = 378 * t + 1358: d = 9 * t + 7, x = 1 * t + 11, y = 6 * t + 3, z = 8 * t + 7
   - n = 666 * t + 1334: d = 6 * t + 11, x = 3 * t + 7, y = 4 * t + 13, z = 5 * t + 5
   - n = 666 * t + 1330: d = 6 * t + 13, x = 3 * t + 5, y = 4 * t + 3, z = 5 * t + 15
   - n = 1188 * t + 1072: d = 19 * t + 9, x = 3 * t + 9, y = 10 * t + 9, z = 18 * t + 7

4. The remaining even classes with 3 ∤ n are partitioned mod 6 into
   H1 (n % 6 = 2) and H2 (n % 6 = 4), dropping odd-only parent exclusions
   and exclusions subsumed by n % 8 ≠ 0.
-/

namespace OMA.R_oeis_a389852_R1_H2_R1_H1_R1

private lemma not_mod8_of_cf {n : ℕ} (hcf : ∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) :
    n % 8 ≠ 0 := by
  intro h8
  exact hcf 2 (by omega) ⟨n / 8, by omega⟩

private lemma split_mod6_even {n : ℕ} (h3 : n % 3 ≠ 0) (h2 : n % 2 = 0) :
    n % 6 = 2 ∨ n % 6 = 4 := by
  omega

/-- Remaining even cube-free n > 1000 with n % 6 = 2. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 6 = 2 → n % 8 ≠ 0 →
    n % 54 ≠ 38 → n % 90 ≠ 26 → n % 162 ≠ 74 → n % 162 ≠ 128 →
    n % 234 ≠ 98 → n % 234 ≠ 110 → n % 378 ≠ 224 → n % 486 ≠ 152 →
    n % 666 ≠ 2 → n % 2394 ≠ 938 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- Remaining even cube-free n > 1000 with n % 6 = 4. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 6 = 4 → n % 8 ≠ 0 →
    n % 90 ≠ 64 → n % 234 ≠ 124 → n % 234 ≠ 136 → n % 378 ≠ 28 →
    n % 486 ≠ 334 → n % 666 ≠ 664 → n % 1188 ≠ 1072 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a389852_R1_H2_R1.H1 := by
  intro h1 h2 n hn hcf h3 hpar h18_7 h18_11 h36_1 h36_35 h90_26 h90_64
    h72_16 h72_56 h144_136 h144_8 h234_110 h234_124 h234_98 h234_136
    h378_28 h486_334 h486_152 h360_152 h576_64 h360_208 h2394_938 hloc
  have h8 : n % 8 ≠ 0 := not_mod8_of_cf hcf
  by_cases c54 : n % 54 = 38
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 1010 := ⟨(n - 1010) / 54, by omega⟩
    exact ⟨9 * t ^ 3 + 522 * t ^ 2 + 10089 * t + 64979,
      3 * t ^ 2 + 120 * t + 1196,
      6 * t ^ 2 + 231 * t + 2221,
      9 * t ^ 3 + 522 * t ^ 2 + 10089 * t + 64978,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c162a : n % 162 = 128
  · obtain ⟨t, rfl⟩ : ∃ t, n = 162 * t + 1100 := ⟨(n - 1100) / 162, by omega⟩
    exact ⟨12 * t ^ 3 + 252 * t ^ 2 + 1773 * t + 4175,
      6 * t ^ 2 + 81 * t + 276,
      6 * t ^ 2 + 87 * t + 315,
      12 * t ^ 3 + 252 * t ^ 2 + 1773 * t + 4174,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c162b : n % 162 = 74
  · obtain ⟨t, rfl⟩ : ∃ t, n = 162 * t + 1046 := ⟨(n - 1046) / 162, by omega⟩
    exact ⟨3 * t ^ 3 + 72 * t ^ 2 + 567 * t + 1466,
      3 * t ^ 2 + 48 * t + 186,
      3 * t + 21,
      3 * t ^ 3 + 72 * t ^ 2 + 567 * t + 1465,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c378 : n % 378 = 224
  · obtain ⟨t, rfl⟩ : ∃ t, n = 378 * t + 1358 := ⟨(n - 1358) / 378, by omega⟩
    exact ⟨9 * t + 7, 1 * t + 11, 6 * t + 3, 8 * t + 7,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c666a : n % 666 = 2
  · obtain ⟨t, rfl⟩ : ∃ t, n = 666 * t + 1334 := ⟨(n - 1334) / 666, by omega⟩
    exact ⟨6 * t + 11, 3 * t + 7, 4 * t + 13, 5 * t + 5,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c666b : n % 666 = 664
  · obtain ⟨t, rfl⟩ : ∃ t, n = 666 * t + 1330 := ⟨(n - 1330) / 666, by omega⟩
    exact ⟨6 * t + 13, 3 * t + 5, 4 * t + 3, 5 * t + 15,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c1188 : n % 1188 = 1072
  · obtain ⟨t, rfl⟩ : ∃ t, n = 1188 * t + 1072 := ⟨(n - 1072) / 1188, by omega⟩
    exact ⟨19 * t + 9, 3 * t + 9, 10 * t + 9, 18 * t + 7,
      by omega, by omega, by omega, by omega, by ring⟩
  rcases split_mod6_even h3 hpar with hm6 | hm6
  · exact h1 n hn hcf hm6 h8 c54 h90_26 c162b c162a h234_98 h234_110 c378 h486_152 c666a h2394_938 hloc
  · exact h2 n hn hcf hm6 h8 h90_64 h234_124 h234_136 h378_28 h486_334 c666b c1188 hloc

end OMA.R_oeis_a389852_R1_H2_R1_H1_R1

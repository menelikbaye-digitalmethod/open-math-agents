import OMAStatements.S_oeis_a217482

-- Reduction oeis-a217482.R1 of A217482: Quarter-square tetrahedrals: a(n) = k*(k - 1)*(k - 2)/6, k = A002620(n).
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
With `T = n (n + 1) (n + 2) / 6`, the equation `(3/2) T + 2 = 2 ^ j` is the same as
`n (n + 1) (n + 2) + 8 = 2 ^ (j + 2)` in `ℕ` (equivalently `m ^ 3 - m + 8 = 2 ^ (j + 2)` with
`m = n + 1`). Proved here:

* `T > 84` forces `n ≥ 8`; the cases `8 ≤ n ≤ 11` give `728, 998, 1328, 1724`, not powers of 2.
* For `n ≥ 12` the left side exceeds `2 ^ 11`, so `2 ^ 12` divides it. A kernel check of all
  residues modulo `4096` shows `n (n + 1) (n + 2) + 8 ≡ 0 (mod 4096)` only for
  `n ≡ 306, 519, 1220, 2354, 3268 (mod 4096)`. So `4091` of the `4096` classes of `n` are
  settled at once (2-adic residue kill; the 5 classes are the lifts of the three 2-adic roots
  of `m ^ 3 - m + 8`).

Left open: the class `n ≡ 519` (`m ≡ 520`, the even 2-adic root; H1) and the four classes
`n ≡ 306, 1220, 2354, 3268 (mod 4096)` (`m` odd, the two odd 2-adic roots; H2).
-/

namespace OMA.R_oeis_a217482_R1

/-- The even 2-adic class `n ≡ 519 (mod 4096)`. -/
def H1 : Prop := ∀ n j : ℕ, n % 4096 = 519 → n * (n + 1) * (n + 2) + 8 ≠ 2 ^ j

/-- The odd 2-adic classes `n ≡ 306, 1220, 2354, 3268 (mod 4096)`. -/
def H2 : Prop := ∀ n j : ℕ,
    (n % 4096 = 306 ∨ n % 4096 = 1220 ∨ n % 4096 = 2354 ∨ n % 4096 = 3268) →
    n * (n + 1) * (n + 2) + 8 ≠ 2 ^ j

lemma polymod (M n c : ℕ) :
    (n * (n + 1) * (n + 2) + c) % M = ((n % M) * ((n % M) + 1) * ((n % M) + 2) + c) % M := by
  have h : n ≡ n % M [MOD M] := (Nat.mod_modEq n M).symm
  exact ((h.mul (h.add_right 1)).mul (h.add_right 2)).add_right c

lemma six_dvd (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have e := polymod 6 n 0
  simp only [add_zero] at e
  rw [e]
  have key : ∀ r : ℕ, r < 6 → r * (r + 1) * (r + 2) % 6 = 0 := by decide
  exact key _ (Nat.mod_lt _ (by norm_num))

set_option maxRecDepth 100000 in
lemma table : ∀ r : ℕ, r < 4096 → (r * (r + 1) * (r + 2) + 8) % 4096 = 0 →
    r = 306 ∨ r = 519 ∨ r = 1220 ∨ r = 2354 ∨ r = 3268 := by
  decide +kernel

lemma not_pow (x a j : ℕ) (h1 : 2 ^ a < x) (h2 : x < 2 ^ (a + 1)) : x ≠ 2 ^ j := by
  rintro rfl
  rcases Nat.lt_or_ge a j with h | h
  · have : 2 ^ (a + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
    omega
  · have : 2 ^ j ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
    omega

/-- The integer form of the equation. -/
lemma to_nat (n j : ℕ)
    (h : (3 / 2 : ℚ) * (OMA.S_oeis_a217482.tetra n : ℚ) + 2 = 2 ^ j) :
    n * (n + 1) * (n + 2) + 8 = 2 ^ (j + 2) := by
  have hT : 6 * OMA.S_oeis_a217482.tetra n = n * (n + 1) * (n + 2) :=
    Nat.mul_div_cancel' (six_dvd n)
  have h2 : (3 * OMA.S_oeis_a217482.tetra n + 4 : ℚ) = 2 * 2 ^ j := by linarith
  have h3 : 3 * OMA.S_oeis_a217482.tetra n + 4 = 2 * 2 ^ j := by exact_mod_cast h2
  rw [pow_add, ← hT, show (2 : ℕ) ^ 2 = 4 by norm_num]
  generalize OMA.S_oeis_a217482.tetra n = T at h3 ⊢
  generalize 2 ^ j = Q at h3 ⊢
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217482.main := by
  intro h1 h2 n h84 j h
  have e := to_nat n j h
  have hn8 : 8 ≤ n := by
    by_contra hc
    rw [not_le] at hc
    interval_cases n <;> norm_num [OMA.S_oeis_a217482.tetra] at h84
  rcases Nat.lt_or_ge n 12 with hs | hb
  · interval_cases n
    · exact not_pow _ 9 (j + 2) (by norm_num) (by norm_num) e
    · exact not_pow _ 9 (j + 2) (by norm_num) (by norm_num) e
    · exact not_pow _ 10 (j + 2) (by norm_num) (by norm_num) e
    · exact not_pow _ 10 (j + 2) (by norm_num) (by norm_num) e
  · have hP : 12 * 13 * 14 ≤ n * (n + 1) * (n + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul hb (by omega)) (by omega)
    have hj : 12 ≤ j + 2 := by
      by_contra hc
      rw [not_le] at hc
      have hle : 2 ^ (j + 2) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h11 : (2 : ℕ) ^ 11 = 2048 := by norm_num
      rw [h11] at hle
      generalize n * (n + 1) * (n + 2) = P at e hP
      generalize 2 ^ (j + 2) = Q at e hle
      omega
    have hd : 2 ^ 12 ∣ n * (n + 1) * (n + 2) + 8 := by
      rw [e]
      exact pow_dvd_pow 2 hj
    have h4096 : (4096 : ℕ) ∣ n * (n + 1) * (n + 2) + 8 := by
      have : (2 : ℕ) ^ 12 = 4096 := by norm_num
      rwa [this] at hd
    have hm : (n * (n + 1) * (n + 2) + 8) % 4096 = 0 := Nat.mod_eq_zero_of_dvd h4096
    rw [polymod] at hm
    rcases table _ (Nat.mod_lt _ (by norm_num)) hm with r | r | r | r | r
    · exact h2 n (j + 2) (Or.inl r) e
    · exact h1 n (j + 2) r e
    · exact h2 n (j + 2) (Or.inr (Or.inl r)) e
    · exact h2 n (j + 2) (Or.inr (Or.inr (Or.inl r))) e
    · exact h2 n (j + 2) (Or.inr (Or.inr (Or.inr r))) e

end OMA.R_oeis_a217482_R1

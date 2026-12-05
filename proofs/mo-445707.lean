import OMAStatements.S_mo_445707
import Mathlib

namespace OMA.MO445707Proof

open OMA.S_mo_445707

private lemma choose_cast_eq {n k : ℕ} (h : k ≤ n) :
    (n.choose k : ℚ) = (n.factorial : ℚ) / ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) := by
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  have hnk : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have hnat : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  field_simp [hk, hnk]
  linarith

private lemma zchoose_neg (a : ℕ) {b : ℤ} (hb : b < 0) : zchoose a b = 0 := by
  simp [zchoose, not_le.2 hb]

private lemma zchoose_of_nonneg (a : ℕ) {b : ℤ} (hb : 0 ≤ b) :
    zchoose a b = (a.choose b.toNat : ℚ) := by
  simp [zchoose, hb]

private lemma zchoose_gt (a : ℕ) {b : ℤ} (hb : (a : ℤ) < b) : zchoose a b = 0 := by
  by_cases h0 : 0 ≤ b
  · rw [zchoose_of_nonneg a h0, Nat.choose_eq_zero_of_lt (by omega)]
    norm_num
  · exact zchoose_neg a (lt_of_not_ge h0)

private lemma zchoose_symm (a : ℕ) (b : ℤ) : zchoose a b = zchoose a ((a : ℤ) - b) := by
  by_cases h0 : 0 ≤ b
  · by_cases ha : b ≤ (a : ℤ)
    · have h0' : 0 ≤ (a : ℤ) - b := by omega
      rw [zchoose_of_nonneg a h0, zchoose_of_nonneg a h0']
      have hsub : ((a : ℤ) - b).toNat = a - b.toNat := by omega
      rw [hsub, Nat.choose_symm (by omega)]
    · have hlt : (a : ℤ) - b < 0 := by omega
      rw [zchoose_gt a (lt_of_not_ge ha), zchoose_neg a hlt]
  · have hlt : (a : ℤ) < (a : ℤ) - b := by omega
    rw [zchoose_neg a (lt_of_not_ge h0), zchoose_gt a hlt]

private lemma zchoose_add_one (a : ℕ) (b : ℤ) :
    zchoose (a + 1) b = zchoose a (b - 1) + zchoose a b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [zchoose_neg _ hb, zchoose_neg _ (by omega), zchoose_neg _ hb, add_zero]
  · simp [zchoose]
  · have h0 : 0 ≤ b := le_of_lt hb
    have h1 : 0 ≤ b - 1 := by omega
    rw [zchoose_of_nonneg _ h0, zchoose_of_nonneg _ h1, zchoose_of_nonneg _ h0]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, b = (k + 1 : ℕ) := ⟨(b - 1).toNat, by omega⟩
    subst hk
    have hto1 : ((k + 1 : ℕ) : ℤ).toNat = k + 1 := by omega
    have hto2 : (((k + 1 : ℕ) : ℤ) - 1).toNat = k := by omega
    rw [hto1, hto2, Nat.choose_succ_succ]
    push_cast
    ring

private lemma zchoose_add_two (a : ℕ) (b : ℤ) :
    zchoose (a + 2) b = zchoose a (b - 2) + 2 * zchoose a (b - 1) + zchoose a b := by
  rw [zchoose_add_one (a + 1) b, zchoose_add_one a (b - 1), zchoose_add_one a b]
  ring

private def B (m i j : ℕ) : ℚ :=
  zchoose (2 * m) ((j : ℤ) - (i : ℤ) + (m : ℤ)) -
    zchoose (2 * m) ((m : ℤ) - (i : ℤ) - (j : ℤ) - 1)

private lemma B_zero (i j : ℕ) : B 0 i j = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    have hneg : -(i : ℤ) - (i : ℤ) - 1 < 0 := by omega
    simp [B, zchoose_neg _ hneg, zchoose_of_nonneg]
  · simp only [B, hij, ↓reduceIte, mul_zero, Nat.cast_zero, add_zero, zero_sub]
    have h1 : (j : ℤ) - (i : ℤ) ≠ 0 := by omega
    have h2 : -(i : ℤ) - (j : ℤ) - 1 < 0 := by omega
    have hz1 : zchoose 0 ((j : ℤ) - (i : ℤ)) = 0 := by
      rcases lt_or_gt_of_ne h1 with h | h
      · exact zchoose_neg 0 h
      · exact zchoose_gt 0 (by exact_mod_cast h)
    have hz2 : zchoose 0 (-(i : ℤ) - (j : ℤ) - 1) = 0 := zchoose_neg 0 h2
    rw [hz1, hz2, sub_self]

private lemma B_succ (m i j : ℕ) :
    B (m + 1) i j =
      (if i = 0 then -B m 0 j else B m (i - 1) j) + 2 * B m i j + B m (i + 1) j := by
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, B]
    have hmul : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [hmul]
    have h1 := zchoose_add_two (2 * m) ((j : ℤ) - ((0 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ))
    have h2 := zchoose_add_two (2 * m) (((m + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - (j : ℤ) - 1)
    have hs1 : zchoose (2 * m) (((j : ℤ) - ((0 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ)) - 2) =
        zchoose (2 * m) ((j : ℤ) - ((0 + 1 : ℕ) : ℤ) + (m : ℤ)) := by
      congr 1; push_cast; ring
    have ha1 : zchoose (2 * m) (((j : ℤ) - ((0 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ)) - 1) =
        zchoose (2 * m) ((j : ℤ) - ((0 : ℕ) : ℤ) + (m : ℤ)) := by
      congr 1; push_cast; ring
    have ha2 : zchoose (2 * m) ((j : ℤ) - ((0 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ)) =
        zchoose (2 * m) ((m : ℤ) - ((0 : ℕ) : ℤ) - (j : ℤ) - 1) := by
      rw [zchoose_symm (2 * m)]
      congr 1; push_cast; ring
    have hs3 : zchoose (2 * m) ((((m + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - (j : ℤ) - 1) - 2) =
        zchoose (2 * m) ((m : ℤ) - ((0 + 1 : ℕ) : ℤ) - (j : ℤ) - 1) := by
      congr 1; push_cast; ring
    have ha3 : zchoose (2 * m) ((((m + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - (j : ℤ) - 1) - 1) =
        zchoose (2 * m) ((m : ℤ) - ((0 : ℕ) : ℤ) - (j : ℤ) - 1) := by
      congr 1; push_cast; ring
    have hs2 : zchoose (2 * m) (((m + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - (j : ℤ) - 1) =
        zchoose (2 * m) ((j : ℤ) - ((0 : ℕ) : ℤ) + (m : ℤ)) := by
      rw [zchoose_symm (2 * m)]
      congr 1; push_cast; ring
    rw [hs1, ha1, ha2] at h1
    rw [hs3, ha3, hs2] at h2
    linarith
  · simp only [hi, ↓reduceIte, B]
    have hmul : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [hmul]
    have h1 := zchoose_add_two (2 * m) ((j : ℤ) - (i : ℤ) + ((m + 1 : ℕ) : ℤ))
    have h2 := zchoose_add_two (2 * m) (((m + 1 : ℕ) : ℤ) - (i : ℤ) - (j : ℤ) - 1)
    have ha1 : zchoose (2 * m) (((j : ℤ) - (i : ℤ) + ((m + 1 : ℕ) : ℤ)) - 2) =
        zchoose (2 * m) ((j : ℤ) - ((i + 1 : ℕ) : ℤ) + (m : ℤ)) := by
      congr 1; push_cast; omega
    have ha2 : zchoose (2 * m) (((j : ℤ) - (i : ℤ) + ((m + 1 : ℕ) : ℤ)) - 1) =
        zchoose (2 * m) ((j : ℤ) - (i : ℤ) + (m : ℤ)) := by
      congr 1; push_cast; omega
    have ha3 : zchoose (2 * m) ((j : ℤ) - (i : ℤ) + ((m + 1 : ℕ) : ℤ)) =
        zchoose (2 * m) ((j : ℤ) - ((i - 1 : ℕ) : ℤ) + (m : ℤ)) := by
      congr 1
      rw [Nat.cast_sub (Nat.pos_of_ne_zero hi)]
      push_cast
      ring
    have hb1 : zchoose (2 * m) ((((m + 1 : ℕ) : ℤ) - (i : ℤ) - (j : ℤ) - 1) - 2) =
        zchoose (2 * m) ((m : ℤ) - ((i + 1 : ℕ) : ℤ) - (j : ℤ) - 1) := by
      congr 1; push_cast; omega
    have hb2 : zchoose (2 * m) ((((m + 1 : ℕ) : ℤ) - (i : ℤ) - (j : ℤ) - 1) - 1) =
        zchoose (2 * m) ((m : ℤ) - (i : ℤ) - (j : ℤ) - 1) := by
      congr 1; push_cast; omega
    have hb3 : zchoose (2 * m) (((m + 1 : ℕ) : ℤ) - (i : ℤ) - (j : ℤ) - 1) =
        zchoose (2 * m) ((m : ℤ) - ((i - 1 : ℕ) : ℤ) - (j : ℤ) - 1) := by
      congr 1
      rw [Nat.cast_sub (Nat.pos_of_ne_zero hi)]
      push_cast
      ring
    rw [ha1, ha2, ha3] at h1
    rw [hb1, hb2, hb3] at h2
    linarith

private def L (m i k : ℕ) : ℚ :=
  if k ≤ i ∧ i ≤ k + m then
    ((m.choose (i - k) : ℚ) * ((i + k).factorial : ℚ) * (2 * (i : ℚ) + 1) *
      ((2 * k + m + 1).factorial : ℚ)) /
      (((2 * k + 1).factorial : ℚ) * ((i + k + m + 1).factorial : ℚ))
  else 0

private def P (m k : ℕ) : ℚ :=
  (((2 * k + 2 * m).factorial : ℚ) * ((2 * k + 1).factorial : ℚ)) /
    (((2 * k + m + 1).factorial : ℚ) * ((2 * k + m).factorial : ℚ))

private lemma P_pos (m k : ℕ) : 0 < P m k := by
  unfold P
  positivity

private lemma P_zero (k : ℕ) : P 0 k = 1 := by
  simp only [P, mul_zero, add_zero]
  have h1 : ((2 * k + 1).factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
  field_simp [h1, h2]

private lemma L_self (m k : ℕ) : L m k k = 1 := by
  have hcond : k ≤ k ∧ k ≤ k + m := ⟨le_rfl, Nat.le_add_right k m⟩
  simp only [L, hcond, and_self, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
    one_mul]
  have h2k : (k + k).factorial = (2 * k).factorial := by congr 1; omega
  have hden : (k + k + m + 1).factorial = (2 * k + m + 1).factorial := by congr 1; omega
  rw [h2k, hden, Nat.factorial_succ (2 * k)]
  push_cast
  have hf1 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
  have hf2 : ((2 * k + m + 1).factorial : ℚ) ≠ 0 := by positivity
  field_simp [hf1, hf2]

private lemma L_zero (i k : ℕ) : L 0 i k = if i = k then 1 else 0 := by
  by_cases hik : i = k
  · subst hik
    simp [L_self]
  · have hcond : ¬ (k ≤ i ∧ i ≤ k + 0) := by omega
    rw [L, if_neg hcond, if_neg hik]

private lemma L_eq_zero_of_lt {m i k : ℕ} (h : i < k) : L m i k = 0 := by
  have hcond : ¬ (k ≤ i ∧ i ≤ k + m) := by omega
  simp [L, hcond]

private lemma L_eq_zero_of_gt {m i k : ℕ} (h : k + m < i) : L m i k = 0 := by
  have hcond : ¬ (k ≤ i ∧ i ≤ k + m) := by omega
  simp [L, hcond]

private lemma L_P_step (m i r : ℕ) :
    L m i r * P (m + 1) r + L m i (r + 1) * P m (r + 1) = L (m + 1) i r * P (m + 1) r := by
  by_cases hlt : i < r
  · rw [L_eq_zero_of_lt hlt, L_eq_zero_of_lt (by omega), L_eq_zero_of_lt hlt]
    ring
  by_cases hgt : r + m + 1 < i
  · rw [L_eq_zero_of_gt (show r + m < i by omega), L_eq_zero_of_gt (show r + 1 + m < i by omega),
      L_eq_zero_of_gt (show r + (m + 1) < i by omega)]
    ring
  by_cases hir : i = r
  · subst hir
    rw [L_self, L_eq_zero_of_lt (by omega), L_self]
    ring
  by_cases hit : i = r + m + 1
  · subst hit
    rw [L_eq_zero_of_gt (by omega)]
    have hc1 : r + 1 ≤ r + m + 1 ∧ r + m + 1 ≤ r + 1 + m := by omega
    have hc2 : r ≤ r + m + 1 ∧ r + m + 1 ≤ r + (m + 1) := by omega
    simp only [L, P, hc1, hc2, and_self, ↓reduceIte]
    have hs1 : r + m + 1 - (r + 1) = m := by omega
    have hs2 : r + m + 1 - r = m + 1 := by omega
    have hf1 : r + m + 1 + (r + 1) = 2 * r + m + 2 := by ring
    have hf2 : 2 * (r + 1) + m + 1 = 2 * r + m + 3 := by ring
    have hf3 : 2 * (r + 1) + 1 = 2 * r + 3 := by ring
    have hf5 : 2 * (r + 1) + 2 * m = 2 * r + 2 * m + 2 := by ring
    have hf6 : 2 * (r + 1) + m = 2 * r + m + 2 := by ring
    have hf7 : r + m + 1 + r = 2 * r + m + 1 := by ring
    have hf8 : 2 * r + (m + 1) + 1 = 2 * r + m + 2 := by ring
    have hf10 : 2 * r + 2 * (m + 1) = 2 * r + 2 * m + 2 := by ring
    have hf11 : 2 * r + (m + 1) = 2 * r + m + 1 := by ring
    rw [hs1, hs2, hf1, hf2, hf3, hf5, hf6, hf7, hf8, hf10, hf11]
    have hf4 : 2 * r + m + 2 + m + 1 = 2 * r + 2 * m + 3 := by ring
    have hf9 : 2 * r + m + 1 + (m + 1) + 1 = 2 * r + 2 * m + 3 := by ring
    rw [hf4, hf9]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, zero_mul, zero_add]
    have hne1 : ((2 * r + 3).factorial : ℚ) ≠ 0 := by positivity
    have hne2 : ((2 * r + m + 3).factorial : ℚ) ≠ 0 := by positivity
    have hne3 : ((2 * r + m + 2).factorial : ℚ) ≠ 0 := by positivity
    have hne4 : ((2 * r + 2 * m + 3).factorial : ℚ) ≠ 0 := by positivity
    have hne5 : ((2 * r + 1).factorial : ℚ) ≠ 0 := by positivity
    have hne6 : ((2 * r + m + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3, hne4, hne5, hne6]
  have ha1 : 1 ≤ i - r := by omega
  have ha2 : i - r ≤ m := by omega
  have hc1 : r ≤ i ∧ i ≤ r + m := by omega
  have hc2 : r + 1 ≤ i ∧ i ≤ r + 1 + m := by omega
  have hc3 : r ≤ i ∧ i ≤ r + (m + 1) := by omega
  simp only [L, P, hc1, hc2, hc3, and_self, ↓reduceIte]
  have hs_sub : i - (r + 1) = i - r - 1 := by omega
  rw [hs_sub]
  have hch1 := choose_cast_eq ha2
  have hch2 := choose_cast_eq (show i - r - 1 ≤ m by omega)
  have hch3 := choose_cast_eq (show i - r ≤ m + 1 by omega)
  rw [hch1, hch2, hch3]
  have he1 : 2 * (r + 1) + m + 1 = (2 * r + m + 2) + 1 := by ring
  have he2 : 2 * (r + 1) + 1 = 2 * r + 3 := by ring
  have he3 : i + (r + 1) + m + 1 = (i + r + m + 1) + 1 := by ring
  have he4 : 2 * (r + 1) + 2 * m = 2 * r + 2 * m + 2 := by ring
  have he5 : 2 * (r + 1) + m = 2 * r + m + 2 := by ring
  have he6 : 2 * r + (m + 1) + 1 = (2 * r + m + 1) + 1 := by ring
  have he7 : i + r + (m + 1) + 1 = (i + r + m + 1) + 1 := by ring
  have he8 : 2 * r + 2 * (m + 1) = 2 * r + 2 * m + 2 := by ring
  have he9 : 2 * r + (m + 1) = 2 * r + m + 1 := by ring
  have he10 : i + (r + 1) = (i + r) + 1 := by ring
  have he11 : (i - r).factorial = (i - r) * (i - r - 1).factorial := by
    have := Nat.mul_factorial_pred (show i - r ≠ 0 by omega)
    rw [← this]
  have he12 : (m - (i - r - 1)).factorial = (m + 1 - (i - r)) * (m - (i - r)).factorial := by
    have hpred : m - (i - r - 1) - 1 = m - (i - r) := by omega
    have := Nat.mul_factorial_pred (show m - (i - r - 1) ≠ 0 by omega)
    rw [hpred] at this
    rw [← this]
    congr 1
    omega
  have he13 : (m + 1 - (i - r)).factorial = (m + 1 - (i - r)) * (m - (i - r)).factorial := by
    have hpred : m + 1 - (i - r) - 1 = m - (i - r) := by omega
    have := Nat.mul_factorial_pred (show m + 1 - (i - r) ≠ 0 by omega)
    rw [hpred] at this
    rw [← this]
  rw [he1, he2, he3, he4, he5, he6, he7, he8, he9, he10]
  rw [Nat.factorial_succ (2 * r + m + 2), Nat.factorial_succ (i + r + m + 1),
    Nat.factorial_succ (2 * r + m + 1), Nat.factorial_succ (i + r), Nat.factorial_succ m,
    he11, he12, he13]
  have hcast1 : ((m + 1 - (i - r) : ℕ) : ℚ) = (m : ℚ) + 1 - ((i - r : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hcast2 : ((i - r : ℕ) : ℚ) = (i : ℚ) - (r : ℚ) := by
    rw [Nat.cast_sub (by omega)]
  push_cast
  have hf1 : ((2 * r + 1).factorial : ℚ) ≠ 0 := by positivity
  have hf2 : ((2 * r + 3).factorial : ℚ) ≠ 0 := by positivity
  have hf3 : ((2 * r + m + 1).factorial : ℚ) ≠ 0 := by positivity
  have hf4 : ((2 * r + m + 2).factorial : ℚ) ≠ 0 := by positivity
  have hf5 : ((i + r).factorial : ℚ) ≠ 0 := by positivity
  have hf6 : ((i + r + m + 1).factorial : ℚ) ≠ 0 := by positivity
  have hf7 : ((i - r - 1).factorial : ℚ) ≠ 0 := by positivity
  have hf8 : ((m - (i - r)).factorial : ℚ) ≠ 0 := by positivity
  have hf9 : (m.factorial : ℚ) ≠ 0 := by positivity
  have hne_a : ((i - r : ℕ) : ℚ) ≠ 0 := by positivity
  have hne_ma : ((m + 1 - (i - r) : ℕ) : ℚ) ≠ 0 := by
    have : 0 < m + 1 - (i - r) := by omega
    positivity
  have hne_r1 : (2 * (r : ℚ) + (m : ℚ) + 2) ≠ 0 := by positivity
  have hne_r2 : (2 * (r : ℚ) + (m : ℚ) + 3) ≠ 0 := by positivity
  have hne_ir : ((i : ℚ) + (r : ℚ) + (m : ℚ) + 2) ≠ 0 := by positivity
  field_simp [hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hne_a, hne_ma, hne_r1, hne_r2, hne_ir]
  rw [hcast1, hcast2]
  ring

private lemma choose_helper_1 {m a : ℕ} (ha : a ≤ m + 1) :
    (if a = 0 then (0 : ℚ) else (m.choose (a - 1) : ℚ)) =
      (a : ℚ) * ((a : ℚ) + 1) *
        ((m.factorial : ℚ) / (((a + 1).factorial : ℚ) * ((m + 1 - a).factorial : ℚ))) := by
  by_cases ha0 : a = 0
  · subst ha0
    simp
  · simp only [ha0, ↓reduceIte]
    rw [choose_cast_eq (show a - 1 ≤ m by omega)]
    have he1 : m - (a - 1) = m + 1 - a := by omega
    have he2 : (a + 1).factorial = (a + 1) * a * (a - 1).factorial := by
      rw [Nat.factorial_succ a, ← Nat.mul_factorial_pred ha0]
      ring
    rw [he1, he2]
    push_cast
    have hf1 : ((a - 1).factorial : ℚ) ≠ 0 := by positivity
    have hf2 : ((m + 1 - a).factorial : ℚ) ≠ 0 := by positivity
    have hfa : (a : ℚ) ≠ 0 := by positivity
    have hfa1 : ((a : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hf1, hf2, hfa, hfa1]

private lemma choose_helper_2 {m a : ℕ} (ha : a ≤ m + 1) :
    (if a ≤ m then (m.choose a : ℚ) else 0) =
      ((a : ℚ) + 1) * ((m : ℚ) - (a : ℚ) + 1) *
        ((m.factorial : ℚ) / (((a + 1).factorial : ℚ) * ((m + 1 - a).factorial : ℚ))) := by
  by_cases ham : a ≤ m
  · simp only [ham, ↓reduceIte]
    rw [choose_cast_eq ham]
    have he1 : (a + 1).factorial = (a + 1) * a.factorial := Nat.factorial_succ a
    have he2 : (m + 1 - a).factorial = (m + 1 - a) * (m - a).factorial := by
      have hpred : m + 1 - a - 1 = m - a := by omega
      have := Nat.mul_factorial_pred (show m + 1 - a ≠ 0 by omega)
      rw [hpred] at this
      exact this.symm
    rw [he1, he2]
    have hcast : ((m + 1 - a : ℕ) : ℚ) = (m : ℚ) - (a : ℚ) + 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    push_cast
    rw [hcast]
    have hf1 : (a.factorial : ℚ) ≠ 0 := by positivity
    have hf2 : ((m - a).factorial : ℚ) ≠ 0 := by positivity
    have ha1 : ((a : ℚ) + 1) ≠ 0 := by positivity
    have hma : ((m : ℚ) - (a : ℚ) + 1) ≠ 0 := by
      have : (a : ℚ) ≤ m := by exact_mod_cast ham
      linarith
    field_simp [hf1, hf2, ha1, hma]
  · have ham1 : a = m + 1 := by omega
    subst ham1
    simp only [show ¬ (m + 1 ≤ m) by omega, ↓reduceIte]
    push_cast
    ring

private lemma choose_helper_3 {m a : ℕ} (ha : a ≤ m + 1) :
    (if a + 1 ≤ m then (m.choose (a + 1) : ℚ) else 0) =
      ((m : ℚ) - (a : ℚ)) * ((m : ℚ) - (a : ℚ) + 1) *
        ((m.factorial : ℚ) / (((a + 1).factorial : ℚ) * ((m + 1 - a).factorial : ℚ))) := by
  by_cases ham : a + 1 ≤ m
  · simp only [ham, ↓reduceIte]
    rw [choose_cast_eq ham]
    have he1 : (m + 1 - a).factorial = (m + 1 - a) * (m - a) * (m - (a + 1)).factorial := by
      have hp1 : m + 1 - a - 1 = m - a := by omega
      have hp2 : m - a - 1 = m - (a + 1) := by omega
      have h1 := Nat.mul_factorial_pred (show m + 1 - a ≠ 0 by omega)
      have h2 := Nat.mul_factorial_pred (show m - a ≠ 0 by omega)
      rw [hp1] at h1
      rw [hp2] at h2
      rw [← h1, ← h2]
      ring
    rw [he1]
    have hcast1 : ((m + 1 - a : ℕ) : ℚ) = (m : ℚ) - (a : ℚ) + 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hcast2 : ((m - a : ℕ) : ℚ) = (m : ℚ) - (a : ℚ) := by
      rw [Nat.cast_sub (by omega)]
    push_cast
    rw [hcast1, hcast2]
    have hf1 : ((a + 1).factorial : ℚ) ≠ 0 := by positivity
    have hf2 : ((m - (a + 1)).factorial : ℚ) ≠ 0 := by positivity
    have hma0 : ((m : ℚ) - (a : ℚ)) ≠ 0 := by
      have : (a : ℚ) + 1 ≤ m := by exact_mod_cast ham
      linarith
    have hma1 : ((m : ℚ) - (a : ℚ) + 1) ≠ 0 := by
      have : (a : ℚ) + 1 ≤ m := by exact_mod_cast ham
      linarith
    field_simp [hf1, hf2, hma0, hma1]
  · simp only [ham, ↓reduceIte]
    rcases (show a = m ∨ a = m + 1 by omega) with rfl | rfl <;> push_cast <;> ring

private lemma choose_helper_4 {m a : ℕ} (ha : a ≤ m + 1) :
    (if a + 1 ≤ m + 1 then ((m + 1).choose (a + 1) : ℚ) else 0) =
      ((m : ℚ) + 1) * ((m : ℚ) - (a : ℚ) + 1) *
        ((m.factorial : ℚ) / (((a + 1).factorial : ℚ) * ((m + 1 - a).factorial : ℚ))) := by
  by_cases ham : a + 1 ≤ m + 1
  · simp only [ham, ↓reduceIte]
    rw [choose_cast_eq ham, Nat.factorial_succ m]
    have he1 : m + 1 - (a + 1) = m - a := by omega
    have he2 : (m + 1 - a).factorial = (m + 1 - a) * (m - a).factorial := by
      have hpred : m + 1 - a - 1 = m - a := by omega
      have := Nat.mul_factorial_pred (show m + 1 - a ≠ 0 by omega)
      rw [hpred] at this
      exact this.symm
    rw [he1, he2]
    have hcast : ((m + 1 - a : ℕ) : ℚ) = (m : ℚ) - (a : ℚ) + 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    push_cast
    rw [hcast]
    have hf1 : ((a + 1).factorial : ℚ) ≠ 0 := by positivity
    have hf2 : ((m - a).factorial : ℚ) ≠ 0 := by positivity
    have hma : ((m : ℚ) - (a : ℚ) + 1) ≠ 0 := by
      have : (a : ℚ) ≤ m := by exact_mod_cast (show a ≤ m by omega)
      linarith
    field_simp [hf1, hf2, hma]
  · have ha' : a = m + 1 := by omega
    subst ha'
    simp only [ham, ↓reduceIte]
    push_cast
    ring

private lemma choose_helper_5 {m a : ℕ} (ha : a ≤ m + 1) :
    ((m + 1).choose a : ℚ) =
      ((m : ℚ) + 1) * ((a : ℚ) + 1) *
        ((m.factorial : ℚ) / (((a + 1).factorial : ℚ) * ((m + 1 - a).factorial : ℚ))) := by
  rw [choose_cast_eq ha, Nat.factorial_succ m, Nat.factorial_succ a]
  push_cast
  have hf1 : (a.factorial : ℚ) ≠ 0 := by positivity
  have hf2 : ((m + 1 - a).factorial : ℚ) ≠ 0 := by positivity
  have ha1 : ((a : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hf1, hf2, ha1]

private lemma T_L_step (m i k : ℕ) :
    (if i = 0 then -L m 0 k else L m (i - 1) k) + 2 * L m i k + L m (i + 1) k =
      (if k = 0 then 0 else L (m + 1) i (k - 1)) + (P (m + 1) k / P m k) * L (m + 1) i k := by
  by_cases hlt : i + 1 < k
  · have hk0 : k ≠ 0 := by omega
    rw [L_eq_zero_of_lt hlt, L_eq_zero_of_lt (show i < k by omega), if_neg hk0,
      L_eq_zero_of_lt (show i < k - 1 by omega), L_eq_zero_of_lt (show i < k by omega)]
    by_cases hi0 : i = 0
    · subst hi0
      rw [if_pos rfl, L_eq_zero_of_lt (show 0 < k by omega)]
      ring
    · rw [if_neg hi0, L_eq_zero_of_lt (show i - 1 < k by omega)]
      ring
  by_cases heq : i + 1 = k
  · have hk0 : k ≠ 0 := by omega
    have hik : i = k - 1 := by omega
    by_cases hi0 : i = 0
    · subst hi0
      have hk1 : k = 1 := by omega
      subst hk1
      simp [L_self, L_eq_zero_of_lt (by decide : 0 < 1)]
    · rw [if_neg hi0, if_neg hk0, hik, L_eq_zero_of_lt (show k - 1 - 1 < k by omega),
        L_eq_zero_of_lt (show k - 1 < k by omega), show k - 1 + 1 = k by omega, L_self,
        L_self, L_eq_zero_of_lt (show k - 1 < k by omega)]
      ring
  by_cases hgt : k + m + 1 < i
  · have hi0 : i ≠ 0 := by omega
    rw [if_neg hi0, L_eq_zero_of_gt (by omega), L_eq_zero_of_gt (by omega),
      L_eq_zero_of_gt (by omega)]
    by_cases hk0 : k = 0
    · rw [if_pos hk0, L_eq_zero_of_gt (by omega)]
      ring
    · rw [if_neg hk0, L_eq_zero_of_gt (by omega), L_eq_zero_of_gt (by omega)]
      ring
  by_cases hik0 : i = 0 ∧ k = 0
  · rcases hik0 with ⟨rfl, rfl⟩
    simp only [↓reduceIte, L_self, zero_add]
    have hl1 : L m 1 0 = (3 * (m : ℚ)) / ((m : ℚ) + 2) := by
      by_cases hm0 : m = 0
      · subst hm0
        rw [L_eq_zero_of_gt (by omega)]
        norm_num
      · have hc : 0 ≤ 1 ∧ 1 ≤ 0 + m := ⟨by omega, by omega⟩
        rw [L, if_pos hc]
        simp only [Nat.sub_zero, Nat.choose_one_right, zero_add, mul_zero,
          Nat.factorial_one, Nat.cast_one, one_mul]
        rw [show 1 + 0 + m + 1 = m + 2 by omega, Nat.factorial_succ (m + 1)]
        push_cast
        have hfm : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
        have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
        field_simp [hfm, hm2]
        ring
    have hp : P (m + 1) 0 / P m 0 = (2 * (m : ℚ) + 2) * (2 * (m : ℚ) + 1) /
        (((m : ℚ) + 2) * ((m : ℚ) + 1)) := by
      simp only [P, mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, mul_one]
      have h2m1 : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [h2m1, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
        Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      push_cast
      have hf1 : ((2 * m).factorial : ℚ) ≠ 0 := by positivity
      have hf2 : (m.factorial : ℚ) ≠ 0 := by positivity
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
      field_simp [hf1, hf2, hm1, hm2]
      ring
    rw [hl1, hp]
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
    field_simp [hm1, hm2]
    ring
  have hki : k ≤ i := by omega
  have hikm : i ≤ k + m + 1 := by omega
  have ha : i - k ≤ m + 1 := by omega
  have hi_ne : i ≠ 0 := by
    intro h0
    subst h0
    have : k = 0 := by omega
    exact hik0 ⟨rfl, this⟩
  have h1_term : (if i = 0 then -L m 0 k else L m (i - 1) k) =
      (if i - k = 0 then (0 : ℚ) else (m.choose (i - k - 1) : ℚ)) *
        ((i + k - 1).factorial : ℚ) * (2 * (i : ℚ) - 1) * ((2 * k + m + 1).factorial : ℚ) /
        (((2 * k + 1).factorial : ℚ) * ((i + k + m).factorial : ℚ)) := by
    rw [if_neg hi_ne]
    by_cases ha0 : i - k = 0
    · rw [L_eq_zero_of_lt (by omega), if_pos ha0]
      ring
    · have hc : k ≤ i - 1 ∧ i - 1 ≤ k + m := by omega
      simp only [L, hc, and_self, ↓reduceIte, ha0]
      have hs1 : i - 1 - k = i - k - 1 := by omega
      have hs2 : i - 1 + k = i + k - 1 := by omega
      have hcast : ((i - 1 : ℕ) : ℚ) = (i : ℚ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hi_ne)]
        push_cast
        ring
      rw [hs1, hs2, hcast]
      have hs3 : i + k - 1 + m + 1 = i + k + m := by omega
      rw [hs3]
      ring
  have h2_term : L m i k =
      (if i - k ≤ m then (m.choose (i - k) : ℚ) else 0) *
        ((i + k).factorial : ℚ) * (2 * (i : ℚ) + 1) * ((2 * k + m + 1).factorial : ℚ) /
        (((2 * k + 1).factorial : ℚ) * ((i + k + m + 1).factorial : ℚ)) := by
    by_cases ham : i - k ≤ m
    · have hc : k ≤ i ∧ i ≤ k + m := ⟨hki, by omega⟩
      simp [L, hc, ham]
    · have hgt' : k + m < i := by omega
      rw [L_eq_zero_of_gt hgt', if_neg ham]
      ring
  have h3_term : L m (i + 1) k =
      (if i - k + 1 ≤ m then (m.choose (i - k + 1) : ℚ) else 0) *
        ((i + k + 1).factorial : ℚ) * (2 * (i : ℚ) + 3) * ((2 * k + m + 1).factorial : ℚ) /
        (((2 * k + 1).factorial : ℚ) * ((i + k + m + 2).factorial : ℚ)) := by
    by_cases ham : i - k + 1 ≤ m
    · have hc : k ≤ i + 1 ∧ i + 1 ≤ k + m := by omega
      simp only [L, hc, and_self, ↓reduceIte, ham]
      have hs1 : i + 1 - k = i - k + 1 := by omega
      have hs2 : i + 1 + k = i + k + 1 := by omega
      rw [hs1, hs2]
      have hs3 : i + k + 1 + m + 1 = i + k + m + 2 := by omega
      rw [hs3]
      push_cast
      ring
    · have hgt' : k + m < i + 1 := by omega
      rw [L_eq_zero_of_gt hgt', if_neg ham]
      ring
  have h4_term : (if k = 0 then 0 else L (m + 1) i (k - 1)) =
      (if k = 0 then 0 else (if i - k + 1 ≤ m + 1 then ((m + 1).choose (i - k + 1) : ℚ) else 0)) *
        ((i + k - 1).factorial : ℚ) * (2 * (i : ℚ) + 1) * ((2 * k + m).factorial : ℚ) /
        (((2 * k - 1).factorial : ℚ) * ((i + k + m + 1).factorial : ℚ)) := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]
      by_cases ham : i - k + 1 ≤ m + 1
      · have hc : k - 1 ≤ i ∧ i ≤ k - 1 + (m + 1) := by omega
        simp only [L, hc, and_self, ↓reduceIte, ham]
        have hs1 : i - (k - 1) = i - k + 1 := by omega
        have hs2 : i + (k - 1) = i + k - 1 := by omega
        have hs3 : 2 * (k - 1) + (m + 1) + 1 = 2 * k + m := by omega
        have hs4 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
        rw [hs1, hs2, hs3, hs4]
        have hs5 : i + k - 1 + (m + 1) + 1 = i + k + m + 1 := by omega
        rw [hs5]
      · have hgt' : k - 1 + (m + 1) < i := by omega
        rw [L_eq_zero_of_gt hgt', if_neg ham]
        ring
  have h5_term : (P (m + 1) k / P m k) * L (m + 1) i k =
      ((m + 1).choose (i - k) : ℚ) * ((i + k).factorial : ℚ) * (2 * (i : ℚ) + 1) *
        ((2 * k + m).factorial : ℚ) * (2 * (k : ℚ) + 2 * (m : ℚ) + 2) *
        (2 * (k : ℚ) + 2 * (m : ℚ) + 1) /
        (((2 * k + 1).factorial : ℚ) * ((i + k + m + 2).factorial : ℚ)) := by
    have hc : k ≤ i ∧ i ≤ k + (m + 1) := ⟨hki, hikm⟩
    simp only [L, P, hc, and_self, ↓reduceIte]
    have he1 : 2 * k + 2 * (m + 1) = (2 * k + 2 * m + 1) + 1 := by ring
    have he2 : 2 * k + (m + 1) + 1 = (2 * k + m + 1) + 1 := by ring
    have he3 : 2 * k + (m + 1) = (2 * k + m) + 1 := by ring
    have he4 : i + k + (m + 1) + 1 = i + k + m + 2 := by ring
    rw [he1, he2, he3, he4, Nat.factorial_succ (2 * k + 2 * m + 1),
      Nat.factorial_succ (2 * k + 2 * m), Nat.factorial_succ (2 * k + m + 1),
      Nat.factorial_succ (2 * k + m)]
    push_cast
    have hf1 : ((2 * k + 2 * m).factorial : ℚ) ≠ 0 := by positivity
    have hf2 : ((2 * k + 1).factorial : ℚ) ≠ 0 := by positivity
    have hf3 : ((2 * k + m).factorial : ℚ) ≠ 0 := by positivity
    have hf4 : ((i + k + m + 2).factorial : ℚ) ≠ 0 := by positivity
    have hne1 : (2 * (k : ℚ) + (m : ℚ) + 2) ≠ 0 := by positivity
    have hne2 : (2 * (k : ℚ) + (m : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hf1, hf2, hf3, hf4, hne1, hne2]
    ring
  rw [h1_term, h2_term, h3_term, h4_term, h5_term]
  rw [choose_helper_1 ha, choose_helper_2 ha, choose_helper_3 ha, choose_helper_4 ha,
    choose_helper_5 ha]
  have hik_pos : 0 < i + k := by omega
  have hfac_ik : ((i + k).factorial : ℚ) = ((i : ℚ) + (k : ℚ)) * ((i + k - 1).factorial : ℚ) := by
    have := Nat.mul_factorial_pred hik_pos.ne'
    exact_mod_cast this.symm
  have hfac_ik1 : ((i + k + 1).factorial : ℚ) =
      ((i : ℚ) + (k : ℚ) + 1) * ((i : ℚ) + (k : ℚ)) * ((i + k - 1).factorial : ℚ) := by
    rw [Nat.factorial_succ (i + k)]
    push_cast
    rw [hfac_ik]
    ring
  have hfac_m1 : ((i + k + m + 1).factorial : ℚ) =
      ((i : ℚ) + (k : ℚ) + (m : ℚ) + 1) * ((i + k + m).factorial : ℚ) := by
    rw [Nat.factorial_succ (i + k + m)]
    push_cast
    ring
  have hfac_m2 : ((i + k + m + 2).factorial : ℚ) =
      ((i : ℚ) + (k : ℚ) + (m : ℚ) + 2) * ((i : ℚ) + (k : ℚ) + (m : ℚ) + 1) *
        ((i + k + m).factorial : ℚ) := by
    rw [Nat.factorial_succ (i + k + m + 1)]
    push_cast
    rw [hfac_m1]
    ring
  have hfac_km : ((2 * k + m + 1).factorial : ℚ) =
      (2 * (k : ℚ) + (m : ℚ) + 1) * ((2 * k + m).factorial : ℚ) := by
    rw [Nat.factorial_succ (2 * k + m)]
    push_cast
    ring
  have hfac_k2 : ((2 * k + 1).factorial : ℚ) =
      (if k = 0 then (1 : ℚ) else 2 * (k : ℚ) * (2 * (k : ℚ) + 1)) *
        ((2 * k - 1).factorial : ℚ) := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]
      have hkpos : 0 < 2 * k := by omega
      have hpred : 2 * k - 1 + 1 = 2 * k := by omega
      rw [Nat.factorial_succ (2 * k), ← Nat.mul_factorial_pred hkpos.ne']
      push_cast
      ring
  have h4_simp :
      (if k = 0 then (0 : ℚ)
       else ((m : ℚ) + 1) * ((m : ℚ) - ((i - k : ℕ) : ℚ) + 1) *
         ((m.factorial : ℚ) /
           (((i - k + 1).factorial : ℚ) * ((m + 1 - (i - k)).factorial : ℚ)))) *
        ((i + k - 1).factorial : ℚ) * (2 * (i : ℚ) + 1) * ((2 * k + m).factorial : ℚ) /
        (((2 * k - 1).factorial : ℚ) * ((i + k + m + 1).factorial : ℚ)) =
      (((m : ℚ) + 1) * ((m : ℚ) - ((i - k : ℕ) : ℚ) + 1) *
        ((m.factorial : ℚ) /
          (((i - k + 1).factorial : ℚ) * ((m + 1 - (i - k)).factorial : ℚ)))) *
        ((i + k - 1).factorial : ℚ) * (2 * (i : ℚ) + 1) * ((2 * k + m).factorial : ℚ) *
        (2 * (k : ℚ) * (2 * (k : ℚ) + 1)) /
        (((2 * k + 1).factorial : ℚ) * ((i + k + m + 1).factorial : ℚ)) := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · rw [if_neg hk0, hfac_k2, if_neg hk0]
      have hf1 : ((2 * k - 1).factorial : ℚ) ≠ 0 := by positivity
      have hf2 : ((i + k + m + 1).factorial : ℚ) ≠ 0 := by positivity
      have hk1 : (k : ℚ) ≠ 0 := by positivity
      have hk2 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hf1, hf2, hk1, hk2]
  rw [h4_simp, hfac_ik, hfac_ik1, hfac_m2, hfac_m1, hfac_km]
  have hf_ik : ((i + k - 1).factorial : ℚ) ≠ 0 := by positivity
  have hf_ikm : ((i + k + m).factorial : ℚ) ≠ 0 := by positivity
  have hf_km : ((2 * k + m).factorial : ℚ) ≠ 0 := by positivity
  have hf_k2 : ((2 * k + 1).factorial : ℚ) ≠ 0 := by positivity
  have hf_a : ((i - k + 1).factorial : ℚ) ≠ 0 := by positivity
  have hf_ma : ((m + 1 - (i - k)).factorial : ℚ) ≠ 0 := by positivity
  have hne1 : ((i : ℚ) + (k : ℚ) + (m : ℚ) + 1) ≠ 0 := by positivity
  have hne2 : ((i : ℚ) + (k : ℚ) + (m : ℚ) + 2) ≠ 0 := by positivity
  have hcast_a : ((i - k : ℕ) : ℚ) = (i : ℚ) - (k : ℚ) := by
    rw [Nat.cast_sub hki]
  field_simp [hf_ik, hf_ikm, hf_km, hf_k2, hf_a, hf_ma, hne1, hne2]
  rw [hcast_a]
  ring

private lemma B_eq_sum (m i j : ℕ) :
    B m i j = ∑ k ∈ Finset.range (i + 1), L m i k * P m k * L m j k := by
  induction m generalizing i j with
  | zero =>
    rw [B_zero]
    have hsum : ∑ k ∈ Finset.range (i + 1), L 0 i k * P 0 k * L 0 j k =
        ∑ k ∈ Finset.range (i + 1), (if i = k then (1 : ℚ) else 0) * (if j = k then 1 else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [L_zero, L_zero, P_zero]
      ring
    rw [hsum]
    have hmem : i ∈ Finset.range (i + 1) := Finset.mem_range.2 (Nat.lt_succ_self i)
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hnot
      exact False.elim (hnot hmem)
  | succ m ih =>
    rw [B_succ]
    have hprev : (if i = 0 then -B m 0 j else B m (i - 1) j) =
        ∑ k ∈ Finset.range (i + 2),
          (if i = 0 then -L m 0 k else L m (i - 1) k) * P m k * L m j k := by
      by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte]
        symm
        rw [Finset.sum_range_succ, L_eq_zero_of_lt Nat.zero_lt_one, neg_zero, zero_mul, zero_mul,
          add_zero, ih 0 j, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      · simp only [hi, ↓reduceIte, ih (i - 1) j]
        have hsum1 : ∑ k ∈ Finset.range (i - 1 + 1), L m (i - 1) k * P m k * L m j k =
            ∑ k ∈ Finset.range (i + 2), L m (i - 1) k * P m k * L m j k := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
          rw [Finset.mem_range] at hk
          rw [L_eq_zero_of_lt (by omega), zero_mul, zero_mul]
        exact hsum1
    have hcurr : B m i j = ∑ k ∈ Finset.range (i + 2), L m i k * P m k * L m j k := by
      symm
      rw [Finset.sum_range_succ, L_eq_zero_of_lt (Nat.lt_succ_self i), zero_mul, zero_mul, add_zero]
      exact (ih i j).symm
    have hnext : B m (i + 1) j = ∑ k ∈ Finset.range (i + 2), L m (i + 1) k * P m k * L m j k :=
      ih (i + 1) j
    rw [hprev, hcurr, hnext, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hstep1 : ∑ k ∈ Finset.range (i + 2),
        ((if i = 0 then -L m 0 k else L m (i - 1) k) * P m k * L m j k +
          2 * (L m i k * P m k * L m j k) +
          L m (i + 1) k * P m k * L m j k) =
        ∑ k ∈ Finset.range (i + 2),
          ((if k = 0 then 0 else L (m + 1) i (k - 1)) * P m k * L m j k +
            L (m + 1) i k * P (m + 1) k * L m j k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have htl := T_L_step m i k
      have hp0 : P m k ≠ 0 := (P_pos m k).ne'
      calc (if i = 0 then -L m 0 k else L m (i - 1) k) * P m k * L m j k +
            2 * (L m i k * P m k * L m j k) + L m (i + 1) k * P m k * L m j k
          = ((if i = 0 then -L m 0 k else L m (i - 1) k) + 2 * L m i k + L m (i + 1) k) *
              P m k * L m j k := by ring
        _ = ((if k = 0 then 0 else L (m + 1) i (k - 1)) + (P (m + 1) k / P m k) * L (m + 1) i k) *
              P m k * L m j k := by rw [htl]
        _ = (if k = 0 then 0 else L (m + 1) i (k - 1)) * P m k * L m j k +
              L (m + 1) i k * P (m + 1) k * L m j k := by
            field_simp [hp0]
    rw [hstep1, Finset.sum_add_distrib]
    have hs1 : ∑ k ∈ Finset.range (i + 2),
        (if k = 0 then 0 else L (m + 1) i (k - 1)) * P m k * L m j k =
        ∑ r ∈ Finset.range (i + 1), L (m + 1) i r * P m (r + 1) * L m j (r + 1) := by
      rw [Finset.sum_range_succ']
      simp
    have hs2 : ∑ k ∈ Finset.range (i + 2), L (m + 1) i k * P (m + 1) k * L m j k =
        ∑ r ∈ Finset.range (i + 1), L (m + 1) i r * P (m + 1) r * L m j r := by
      rw [Finset.sum_range_succ, L_eq_zero_of_lt (by omega), zero_mul, zero_mul, add_zero]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hlp := L_P_step m j r
    calc L (m + 1) i r * P m (r + 1) * L m j (r + 1) + L (m + 1) i r * P (m + 1) r * L m j r
        = L (m + 1) i r * (L m j r * P (m + 1) r + L m j (r + 1) * P m (r + 1)) := by ring
      _ = L (m + 1) i r * (L (m + 1) j r * P (m + 1) r) := by rw [hlp]
      _ = L (m + 1) i r * P (m + 1) r * L (m + 1) j r := by ring

private lemma band_eq_LDL (n m : ℕ) :
    band n m =
      (Matrix.of fun i k : Fin n => L m i.1 k.1) *
        Matrix.diagonal (fun k : Fin n => P m k.1) *
        Matrix.transpose (Matrix.of fun i k : Fin n => L m i.1 k.1) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.mul_diagonal]
  have h1 : band n m i j = B m i.1 j.1 := rfl
  rw [h1, B_eq_sum m i.1 j.1]
  have hsum : ∑ k : Fin n, L m i.1 k.1 * P m k.1 * L m j.1 k.1 =
      ∑ k ∈ Finset.range n, L m i.1 k * P m k * L m j.1 k :=
    Fin.sum_univ_eq_sum_range (fun k => L m i.1 k * P m k * L m j.1 k) n
  rw [hsum]
  have hlt : i.1 + 1 ≤ n := i.2
  exact Finset.sum_subset (Finset.range_mono hlt) fun k hk hnot => by
    rw [Finset.mem_range] at hnot
    rw [L_eq_zero_of_lt (by omega), zero_mul, zero_mul]

private lemma det_band_eq_prod (n m : ℕ) :
    (band n m).det = ∏ k : Fin n, P m k.1 := by
  rw [band_eq_LDL, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  have htri : (Matrix.of fun i k : Fin n => L m i.1 k.1).IsLowerTriangular := by
    intro i j hij
    exact L_eq_zero_of_lt hij
  have hdet : (Matrix.of fun i k : Fin n => L m i.1 k.1).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    refine Finset.prod_eq_one fun i _ => ?_
    exact L_self m i.1
  rw [hdet, one_mul, mul_one]

private lemma prod_Ioi_eq_prod_range (m : ℕ) (g : ℕ → ℕ → ℚ) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, g i.1 j.1) =
      ∏ j ∈ Finset.range m, ∏ i ∈ Finset.range j, g i j := by
  have h1 : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, g i.1 j.1) =
      ∏ i : Fin m, ∏ j : Fin m, (if i.1 < j.1 then g i.1 j.1 else 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  rw [h1, Finset.prod_comm]
  have h2 : (∏ j : Fin m, ∏ i : Fin m, (if i.1 < j.1 then g i.1 j.1 else 1)) =
      ∏ j ∈ Finset.range m, ∏ i ∈ Finset.range m, (if i < j then g i j else 1) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => ∏ i : Fin m, if i.1 < j then g i.1 j else 1) m]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact Fin.prod_univ_eq_prod_range (fun i => if i < j then g i j else 1) m
  rw [h2]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private lemma prod_shift_two (a : ℚ) (m : ℕ) :
    a * (a + 1) * ∏ i ∈ Finset.range m, (a + (i : ℚ) + 2) =
      (a + (m : ℚ)) * (a + (m : ℚ) + 1) * ∏ i ∈ Finset.range m, (a + (i : ℚ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    push_cast
    calc a * (a + 1) * ((∏ i ∈ Finset.range m, (a + (i : ℚ) + 2)) * (a + (m : ℚ) + 2))
        = (a * (a + 1) * ∏ i ∈ Finset.range m, (a + (i : ℚ) + 2)) * (a + (m : ℚ) + 2) := by ring
      _ = ((a + (m : ℚ)) * (a + (m : ℚ) + 1) * ∏ i ∈ Finset.range m, (a + (i : ℚ))) *
            (a + (m : ℚ) + 2) := by rw [ih]
      _ = (a + ((m : ℚ) + 1)) * (a + ((m : ℚ) + 1) + 1) *
            ((∏ i ∈ Finset.range m, (a + (i : ℚ))) * (a + (m : ℚ))) := by ring

private lemma P_succ_mul (m n : ℕ) :
    P (m + 1) n * ∏ i ∈ Finset.range m, (2 * (n : ℚ) + (i : ℚ) + (m : ℚ) + 1) =
      P m n * ∏ i ∈ Finset.range m, (2 * (n : ℚ) + (i : ℚ) + (m : ℚ) + 3) := by
  have hshift := prod_shift_two (2 * (n : ℚ) + (m : ℚ) + 1) m
  have hsh1 : ∏ i ∈ Finset.range m, (2 * (n : ℚ) + (m : ℚ) + 1 + (i : ℚ) + 2) =
      ∏ i ∈ Finset.range m, (2 * (n : ℚ) + (i : ℚ) + (m : ℚ) + 3) :=
    Finset.prod_congr rfl fun i _ => by ring
  have hsh2 : ∏ i ∈ Finset.range m, (2 * (n : ℚ) + (m : ℚ) + 1 + (i : ℚ)) =
      ∏ i ∈ Finset.range m, (2 * (n : ℚ) + (i : ℚ) + (m : ℚ) + 1) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [hsh1, hsh2] at hshift
  simp only [P]
  have he1 : 2 * n + 2 * (m + 1) = (2 * n + 2 * m + 1) + 1 := by ring
  have he2 : 2 * n + (m + 1) + 1 = (2 * n + m + 1) + 1 := by ring
  have he3 : 2 * n + (m + 1) = (2 * n + m) + 1 := by ring
  rw [he1, he2, he3, Nat.factorial_succ (2 * n + 2 * m + 1),
    Nat.factorial_succ (2 * n + 2 * m), Nat.factorial_succ (2 * n + m + 1),
    Nat.factorial_succ (2 * n + m)]
  push_cast
  have hf1 : ((2 * n + 2 * m).factorial : ℚ) ≠ 0 := by positivity
  have hf2 : ((2 * n + 1).factorial : ℚ) ≠ 0 := by positivity
  have hf3 : ((2 * n + m + 1).factorial : ℚ) ≠ 0 := by positivity
  have hf4 : ((2 * n + m).factorial : ℚ) ≠ 0 := by positivity
  have hne1 : (2 * (n : ℚ) + (m : ℚ) + 2) ≠ 0 := by positivity
  have hne2 : (2 * (n : ℚ) + (m : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hf1, hf2, hf3, hf4, hne1, hne2]
  linarith [show (2 * (n : ℚ) + (m : ℚ) + 1) * (2 * (n : ℚ) + (m : ℚ) + 2) *
      ∏ i ∈ Finset.range m, (2 * (n : ℚ) + (i : ℚ) + (m : ℚ) + 3) =
      (2 * (n : ℚ) + 2 * (m : ℚ) + 1) * (2 * (n : ℚ) + 2 * (m : ℚ) + 2) *
      ∏ i ∈ Finset.range m, (2 * (n : ℚ) + (i : ℚ) + (m : ℚ) + 1) by
    convert hshift using 2 <;> ring]

private noncomputable def F (n m : ℕ) : ℚ :=
  ∏ j ∈ Finset.range m, ∏ i ∈ Finset.range j,
    ((2 * (n : ℚ) + (i : ℚ) + (j : ℚ) + 1) / ((i : ℚ) + (j : ℚ) + 1))

private lemma F_zero (m : ℕ) : F 0 m = 1 := by
  simp only [F, Nat.cast_zero, mul_zero, zero_add]
  refine Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun i _ => ?_
  have hne : ((i : ℚ) + (j : ℚ) + 1) ≠ 0 := by positivity
  exact div_self hne

private lemma F_succ (n m : ℕ) : F (n + 1) m = P m n * F n m := by
  induction m with
  | zero => simp [F, P_zero]
  | succ m ih =>
    simp only [F, Finset.prod_range_succ] at ih ⊢
    rw [ih]
    have hprod_split (k : ℕ) :
        (∏ i ∈ Finset.range m,
          ((2 * (k : ℚ) + (i : ℚ) + (m : ℚ) + 1) / ((i : ℚ) + (m : ℚ) + 1))) =
        (∏ i ∈ Finset.range m, (2 * (k : ℚ) + (i : ℚ) + (m : ℚ) + 1)) /
          ∏ i ∈ Finset.range m, ((i : ℚ) + (m : ℚ) + 1) := by
      rw [Finset.prod_div_distrib]
    have h1 : (∏ i ∈ Finset.range m,
        ((2 * ((n + 1 : ℕ) : ℚ) + (i : ℚ) + (m : ℚ) + 1) / ((i : ℚ) + (m : ℚ) + 1))) =
        (∏ i ∈ Finset.range m, (2 * (n : ℚ) + (i : ℚ) + (m : ℚ) + 3)) /
          ∏ i ∈ Finset.range m, ((i : ℚ) + (m : ℚ) + 1) := by
      rw [Finset.prod_div_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast
      ring
    have hden_ne : (∏ i ∈ Finset.range m, ((i : ℚ) + (m : ℚ) + 1)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun i _ => by positivity
    have hnum_ne : (∏ i ∈ Finset.range m, (2 * (n : ℚ) + (i : ℚ) + (m : ℚ) + 1)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun i _ => by positivity
    rw [h1, hprod_split n]
    have hpm := P_succ_mul m n
    field_simp [hden_ne, hnum_ne]
    nlinarith [hpm]

private lemma prod_P_eq_F (n m : ℕ) :
    (∏ k : Fin n, P m k.1) = F n m := by
  induction n with
  | zero => simp [F_zero]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.val_last]
    have hcast : (∏ k : Fin n, P m k.castSucc.1) = ∏ k : Fin n, P m k.1 := rfl
    rw [hcast, ih, F_succ]
    ring

end OMA.MO445707Proof

open OMA.MO445707Proof in
theorem OMA.solution : type_of% @OMA.S_mo_445707.main := by
  intro n m
  rw [det_band_eq_prod, prod_P_eq_F]
  exact (prod_Ioi_eq_prod_range m
    (fun i j => (2 * (n : ℚ) + (i : ℚ) + (j : ℚ) + 1) / ((i : ℚ) + (j : ℚ) + 1))).symm

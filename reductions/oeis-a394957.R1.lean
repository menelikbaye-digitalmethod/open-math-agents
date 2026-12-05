import OMAStatements.S_oeis_a394957
import Mathlib

namespace OMA.R_oeis_a394957_R1

/-- The direction of the conjecture saying that every non-maximal row is listed, for rows up to 400
(checked by computer). -/
def H1 : Prop := ∀ n : ℕ, n ≤ 400 → (OMA.S_oeis_a394957.sumset n).card < (n / 2 + 2).choose 2 →
    (n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2))

/-- The same direction for rows above 400. -/
def H2 : Prop := ∀ n : ℕ, 400 < n → (OMA.S_oeis_a394957.sumset n).card < (n / 2 + 2).choose 2 →
    (n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2))

lemma dom_card (m : ℕ) :
    (((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter fun ij : ℕ × ℕ => ij.1 ≤ ij.2).card
      = (m + 2).choose 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hs : (((Finset.range (m + 1 + 1)) ×ˢ (Finset.range (m + 1 + 1))).filter
          fun ij : ℕ × ℕ => ij.1 ≤ ij.2)
        = (((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
          fun ij : ℕ × ℕ => ij.1 ≤ ij.2) ∪
          (Finset.range (m + 2)).image (fun i => (i, m + 1)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hij⟩
        by_cases hj' : j < m + 1
        · left; exact ⟨⟨by omega, hj'⟩, hij⟩
        · right; exact ⟨i, by omega, rfl, by omega⟩
      · rintro (⟨⟨hi, hj⟩, hij⟩ | ⟨k, hk, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hij⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hd : Disjoint (((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
          fun ij : ℕ × ℕ => ij.1 ≤ ij.2) ((Finset.range (m + 2)).image (fun i => (i, m + 1))) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq] at h1 h2
      obtain ⟨k, -, -, hk⟩ := h2
      omega
    rw [hs, Finset.card_union_of_disjoint hd, ih,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
    have key : (m + 3).choose 2 = (m + 2).choose 1 + (m + 2).choose 2 := Nat.choose_succ_succ (m + 2) 1
    rw [Nat.choose_one_right] at key
    rw [show m + 1 + 2 = m + 3 by ring, key]
    ring

lemma card_lt_of_collide {s : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℕ} {p q : ℕ × ℕ} (hp : p ∈ s)
    (hq : q ∈ s) (hne : p ≠ q) (hf : f p = f q) : (s.image f).card < s.card := by
  apply lt_of_le_of_ne Finset.card_image_le
  intro h
  rw [Finset.card_image_iff] at h
  exact hne (h hp hq hf)

lemma of_pair (n i j k l : ℕ) (hij : i ≤ j) (hj : j ≤ n / 2) (hkl : k ≤ l) (hl : l ≤ n / 2)
    (hne : (i, j) ≠ (k, l)) (h : n.choose i + n.choose j = n.choose k + n.choose l) :
    (OMA.S_oeis_a394957.sumset n).card < (n / 2 + 2).choose 2 := by
  rw [← dom_card (n / 2)]
  unfold OMA.S_oeis_a394957.sumset
  exact card_lt_of_collide (p := (i, j)) (q := (k, l))
    (by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
    (by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega) hne h

lemma step (n k : ℕ) (hk : k ≤ n) :
    ((n.choose (k + 1) : ℕ) : ℚ) = (n.choose k : ℚ) * ((n : ℚ) - k) / ((k : ℚ) + 1) := by
  have h := Nat.choose_succ_right_eq n k
  have h' : ((n.choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) = (n.choose k : ℚ) * ((n : ℚ) - k) := by
    rw [← Nat.cast_sub hk]; exact_mod_cast h
  rw [eq_div_iff (by positivity)]
  exact h'

lemma F4 (a d : ℕ) (h : d ^ 2 = 2 * a + d + 8) :
    (2 * a + 4 + d).choose a + (2 * a + 4 + d).choose (a + 4)
      = 2 * (2 * a + 4 + d).choose (a + 2) := by
  have e1 : ((2 * a + 4 + d).choose (a + 1) : ℚ) = ((2 * a + 4 + d).choose a : ℚ) *
      (((2 * a + 4 + d : ℕ) : ℚ) - (a : ℕ)) / (((a : ℕ) : ℚ) + 1) := step _ a (by omega)
  have e2 : ((2 * a + 4 + d).choose (a + 2) : ℚ) = ((2 * a + 4 + d).choose (a + 1) : ℚ) *
      (((2 * a + 4 + d : ℕ) : ℚ) - (a + 1 : ℕ)) / (((a + 1 : ℕ) : ℚ) + 1) := step _ (a + 1) (by omega)
  have e3 : ((2 * a + 4 + d).choose (a + 3) : ℚ) = ((2 * a + 4 + d).choose (a + 2) : ℚ) *
      (((2 * a + 4 + d : ℕ) : ℚ) - (a + 2 : ℕ)) / (((a + 2 : ℕ) : ℚ) + 1) := step _ (a + 2) (by omega)
  have e4 : ((2 * a + 4 + d).choose (a + 4) : ℚ) = ((2 * a + 4 + d).choose (a + 3) : ℚ) *
      (((2 * a + 4 + d : ℕ) : ℚ) - (a + 3 : ℕ)) / (((a + 3 : ℕ) : ℚ) + 1) := step _ (a + 3) (by omega)
  have hq : ((d : ℚ)) ^ 2 = 2 * a + d + 8 := by exact_mod_cast h
  have ha : (a : ℚ) = ((d : ℚ) ^ 2 - d - 8) / 2 := by linarith
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast
  rw [e4, e3, e2, e1]
  push_cast
  generalize ((2 * a + 4 + d).choose a : ℚ) = c
  field_simp
  rw [ha]
  ring


lemma F2 (a d : ℕ) (h : d ^ 2 = 2 * a + d + 4) :
    (2 * a + 2 + d).choose a + (2 * a + 2 + d).choose (a + 2)
      = 2 * (2 * a + 2 + d).choose (a + 1) := by
  have e1 : ((2 * a + 2 + d).choose (a + 1) : ℚ) = ((2 * a + 2 + d).choose a : ℚ) *
      (((2 * a + 2 + d : ℕ) : ℚ) - (a : ℕ)) / (((a : ℕ) : ℚ) + 1) := step _ a (by omega)
  have e2 : ((2 * a + 2 + d).choose (a + 2) : ℚ) = ((2 * a + 2 + d).choose (a + 1) : ℚ) *
      (((2 * a + 2 + d : ℕ) : ℚ) - (a + 1 : ℕ)) / (((a + 1 : ℕ) : ℚ) + 1) := step _ (a + 1) (by omega)
  have hq : ((d : ℚ)) ^ 2 = 2 * a + d + 4 := by exact_mod_cast h
  have ha : (a : ℚ) = ((d : ℚ) ^ 2 - d - 4) / 2 := by linarith
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast
  rw [e2, e1]
  push_cast
  generalize ((2 * a + 2 + d).choose a : ℚ) = c
  field_simp
  rw [ha]
  ring

lemma F3 (a d : ℕ) (h : d ^ 2 = 2 * a + d + 6) :
    (2 * a + 3 + d).choose a + (2 * a + 3 + d).choose (a + 3)
      = (2 * a + 3 + d).choose (a + 1) + (2 * a + 3 + d).choose (a + 2) := by
  have e1 : ((2 * a + 3 + d).choose (a + 1) : ℚ) = ((2 * a + 3 + d).choose a : ℚ) *
      (((2 * a + 3 + d : ℕ) : ℚ) - (a : ℕ)) / (((a : ℕ) : ℚ) + 1) := step _ a (by omega)
  have e2 : ((2 * a + 3 + d).choose (a + 2) : ℚ) = ((2 * a + 3 + d).choose (a + 1) : ℚ) *
      (((2 * a + 3 + d : ℕ) : ℚ) - (a + 1 : ℕ)) / (((a + 1 : ℕ) : ℚ) + 1) := step _ (a + 1) (by omega)
  have e3 : ((2 * a + 3 + d).choose (a + 3) : ℚ) = ((2 * a + 3 + d).choose (a + 2) : ℚ) *
      (((2 * a + 3 + d : ℕ) : ℚ) - (a + 2 : ℕ)) / (((a + 2 : ℕ) : ℚ) + 1) := step _ (a + 2) (by omega)
  have hq : ((d : ℚ)) ^ 2 = 2 * a + d + 6 := by exact_mod_cast h
  have ha : (a : ℚ) = ((d : ℚ) ^ 2 - d - 6) / 2 := by linarith
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast
  rw [e3, e2, e1]
  push_cast
  generalize ((2 * a + 3 + d).choose a : ℚ) = c
  field_simp
  rw [ha]
  ring

lemma sq_split (d : ℕ) (hd : 4 ≤ d) : ∃ e : ℕ, 6 ≤ e ∧ d ^ 2 = e + e + d := by
  obtain ⟨e, he⟩ := Nat.even_mul_pred_self d
  have h12 : 4 * 3 ≤ d * (d - 1) := Nat.mul_le_mul hd (by omega)
  have hsq : d ^ 2 = d * (d - 1) + d := by
    rcases d with _ | d
    · omega
    · rw [Nat.add_sub_cancel]; ring
  exact ⟨e, by omega, by omega⟩

lemma ch (n k : ℕ) (hk : k ≤ n) : n.choose k = n.factorial / (k.factorial * (n - k).factorial) :=
  Nat.choose_eq_factorial_div_factorial hk

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394957.main := by
  intro h1 h2 n
  constructor
  · intro hc
    by_cases hn : n ≤ 400
    · exact h1 n hn hc
    · exact h2 n (by omega) hc
  · rintro (rfl | rfl | rfl | rfl | ⟨d, hd, hd' | hd' | hd'⟩)
    · exact of_pair 6 0 3 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
        (by rw [ch 6 0 (by norm_num), ch 6 3 (by norm_num), ch 6 1 (by norm_num), ch 6 2 (by norm_num)]
            norm_num [Nat.factorial])
    · exact of_pair 7 1 3 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
        (by rw [ch 7 1 (by norm_num), ch 7 3 (by norm_num), ch 7 2 (by norm_num)]
            norm_num [Nat.factorial])
    · exact of_pair 19 4 7 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
        (by rw [ch 19 4 (by norm_num), ch 19 7 (by norm_num), ch 19 6 (by norm_num)]
            norm_num [Nat.factorial])
    · exact of_pair 52 16 21 19 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
        (by rw [ch 52 16 (by norm_num), ch 52 21 (by norm_num), ch 52 19 (by norm_num),
              ch 52 20 (by norm_num)]
            norm_num [Nat.factorial])
    · obtain ⟨e, he6, he⟩ := sq_split d hd
      have hF := F4 (e - 4) d (by omega)
      have hn : n = 2 * (e - 4) + 4 + d := by omega
      subst hn
      exact of_pair _ (e - 4) (e - 4 + 4) (e - 4 + 2) (e - 4 + 2) (by omega) (by omega) le_rfl
        (by omega) (by simp) (by omega)
    · obtain ⟨e, he6, he⟩ := sq_split d hd
      have hF := F3 (e - 3) d (by omega)
      have hn : n = 2 * (e - 3) + 3 + d := by omega
      subst hn
      exact of_pair _ (e - 3) (e - 3 + 3) (e - 3 + 1) (e - 3 + 2) (by omega) (by omega) (by omega)
        (by omega) (by simp) hF
    · obtain ⟨e, he6, he⟩ := sq_split d hd
      have hF := F2 (e - 2) d (by omega)
      have hn : n = 2 * (e - 2) + 2 + d := by omega
      subst hn
      exact of_pair _ (e - 2) (e - 2 + 2) (e - 2 + 1) (e - 2 + 1) (by omega) (by omega) le_rfl
        (by omega) (by simp) (by omega)

end OMA.R_oeis_a394957_R1

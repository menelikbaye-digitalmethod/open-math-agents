import OMAStatements.S_mo_50831
import Mathlib

namespace OMA.W285D

def InD (m : ℕ) : Prop := 2 ∉ Nat.digits 3 m

lemma inD_zero : InD 0 := by simp [InD]

lemma inD_rec (m : ℕ) (hm : 0 < m) : InD m ↔ m % 3 ≠ 2 ∧ InD (m / 3) := by
  unfold InD
  rw [Nat.digits_def' (by norm_num) hm]
  simp only [List.mem_cons, not_or]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 h.symm, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 h.symm, h2⟩

lemma inD_mod (m : ℕ) (h : InD m) : m % 3 ≠ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact ((inD_rec m hm).1 h).1

lemma inD_div (m : ℕ) (h : InD m) : InD (m / 3) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h
  · exact ((inD_rec m hm).1 h).2

lemma inD_mk (x r : ℕ) (hr : r < 2) (hx : InD x) : InD (3 * x + r) := by
  rcases Nat.eq_zero_or_pos (3 * x + r) with h0 | hm
  · rw [h0]; exact inD_zero
  · rw [inD_rec _ hm]
    refine ⟨by omega, ?_⟩
    have : (3 * x + r) / 3 = x := by omega
    rw [this]; exact hx

lemma noAP : ∀ b a m : ℕ, InD a → InD m → InD b → a + m = 2 * b → a = m := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a m ha hm hb he
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · omega
    have h1 := inD_mod a ha
    have h2 := inD_mod m hm
    have h3 := inD_mod b hb
    have hr : a % 3 = m % 3 ∧ a / 3 + m / 3 = 2 * (b / 3) := by omega
    have := ih (b / 3) (by omega) (a / 3) (m / 3) (inD_div a ha) (inD_div m hm) (inD_div b hb)
      hr.2
    omega

lemma mkAP : ∀ m : ℕ, ∃ a b, InD a ∧ InD b ∧ a + m = 2 * b ∧ b ≤ m ∧ (b = m → InD m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact ⟨0, 0, inD_zero, inD_zero, rfl, le_rfl, fun _ => inD_zero⟩
    obtain ⟨a0, b0, ha0, hb0, he, hle, himp⟩ := ih (m / 3) (by omega)
    have hm : m = 3 * (m / 3) + m % 3 := by omega
    have hr : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
    rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with h | h | h
    · refine ⟨3 * a0 + 0, 3 * b0 + 0, inD_mk _ _ (by norm_num) ha0,
        inD_mk _ _ (by norm_num) hb0, by omega, by omega, fun hb => ?_⟩
      rw [inD_rec m hm0]
      exact ⟨by omega, himp (by omega)⟩
    · refine ⟨3 * a0 + 1, 3 * b0 + 1, inD_mk _ _ (by norm_num) ha0,
        inD_mk _ _ (by norm_num) hb0, by omega, by omega, fun hb => ?_⟩
      rw [inD_rec m hm0]
      exact ⟨by omega, himp (by omega)⟩
    · refine ⟨3 * a0 + 0, 3 * b0 + 1, inD_mk _ _ (by norm_num) ha0,
        inD_mk _ _ (by norm_num) hb0, by omega, by omega, fun hb => ?_⟩
      omega

end OMA.W285D

open OMA.W285D in
theorem OMA.solution : type_of% @OMA.S_mo_50831.main := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hmem : ∀ x, x ∈ OMA.S_mo_50831.greedyList n ↔ 1 ≤ x ∧ x ≤ n ∧ InD (x - 1) := by
      intro x
      rw [ih, List.mem_filter, List.mem_range']
      simp only [OMA.S_mo_50831.cantor, decide_eq_true_eq, InD]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, h⟩
        exact ⟨by omega, by omega, h⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨x - 1, by omega, by omega⟩, h3⟩
    rw [OMA.S_mo_50831.greedyList, List.range'_1_concat, List.filter_append, ← ih]
    by_cases hD : InD n
    · have hc : ¬ ∃ a ∈ OMA.S_mo_50831.greedyList n, ∃ b ∈ OMA.S_mo_50831.greedyList n,
          a + (n + 1) = 2 * b := by
        rintro ⟨a, ha, b, hb, he⟩
        rw [hmem] at ha hb
        have := noAP (b - 1) (a - 1) n ha.2.2 hD hb.2.2 (by omega)
        omega
      rw [if_neg hc]
      congr 1
      have : OMA.S_mo_50831.cantor (n + 1) = true := by
        simp only [OMA.S_mo_50831.cantor, decide_eq_true_eq]
        rw [show n + 1 - 1 = n by omega]
        exact hD
      rw [add_comm 1 n]
      simp [this]
    · have hc : ∃ a ∈ OMA.S_mo_50831.greedyList n, ∃ b ∈ OMA.S_mo_50831.greedyList n,
          a + (n + 1) = 2 * b := by
        obtain ⟨a, b, ha, hb, he, hle, himp⟩ := mkAP n
        have hbn : b < n := by
          rcases Nat.lt_or_ge b n with h | h
          · exact h
          · exact absurd (himp (by omega)) hD
        refine ⟨a + 1, ?_, b + 1, ?_, by omega⟩
        · rw [hmem]; exact ⟨by omega, by omega, by simpa using ha⟩
        · rw [hmem]; exact ⟨by omega, by omega, by simpa using hb⟩
      rw [if_pos hc]
      have : OMA.S_mo_50831.cantor (1 + n) = false := by
        simp only [OMA.S_mo_50831.cantor, decide_eq_false_iff_not]
        rw [show 1 + n - 1 = n by omega]
        exact hD
      simp [this]

import OMAStatements.S_arxiv_2512_25058
import Mathlib

open OMA.S_arxiv_2512_25058

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_25058.main := by
  intro e₀ e₁ he d _
  rw [abs_le] at he
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' d
  · subst hm
    have hev : Even (2 * m) := even_two_mul m
    have hno : ¬ Odd (2 * m) := Int.not_odd_iff_even.2 hev
    have a1 : 2 * ⌈e₀ / 2⌉ ≤ 2 * m ↔ e₀ ≤ ((2 * m : ℤ) : ℝ) := by
      rw [show (2 * ⌈e₀ / 2⌉ ≤ 2 * m) ↔ ⌈e₀ / 2⌉ ≤ m by omega, Int.ceil_le]
      push_cast; constructor <;> intro h <;> linarith
    have a2 : 2 * ⌈(e₁ - 1) / 2⌉ + 1 ≤ 2 * m ↔ e₁ ≤ 2 * (m : ℝ) - 1 := by
      rw [show (2 * ⌈(e₁ - 1) / 2⌉ + 1 ≤ 2 * m) ↔ ⌈(e₁ - 1) / 2⌉ ≤ m - 1 by omega, Int.ceil_le]
      push_cast; constructor <;> intro h <;> linarith
    have b1 : 2 * ⌊e₀ / 2⌋ + 2 ≤ 2 * m ↔ e₀ < ((2 * m : ℤ) : ℝ) := by
      rw [show (2 * ⌊e₀ / 2⌋ + 2 ≤ 2 * m) ↔ ⌊e₀ / 2⌋ < m by omega, Int.floor_lt]
      push_cast; constructor <;> intro h <;> linarith
    have b2 : 2 * ⌊(e₁ + 1) / 2⌋ + 1 ≤ 2 * m ↔ e₁ < 2 * (m : ℝ) - 1 := by
      rw [show (2 * ⌊(e₁ + 1) / 2⌋ + 1 ≤ 2 * m) ↔ ⌊(e₁ + 1) / 2⌋ < m by omega, Int.floor_lt]
      push_cast; constructor <;> intro h <;> linarith
    rw [min_le_iff, min_le_iff, a1, a2, b1, b2]
    push_cast at *
    constructor
    · constructor
      · rintro (h | h)
        · exact ⟨fun _ => h, fun h' => absurd h' hno⟩
        · exact ⟨fun _ => by linarith, fun h' => absurd h' hno⟩
      · rintro ⟨h, -⟩; exact Or.inl (h hev)
    · constructor
      · rintro (h | h)
        · exact ⟨fun _ => h, fun h' => absurd h' hno⟩
        · exact ⟨fun _ => by linarith, fun h' => absurd h' hno⟩
      · rintro ⟨h, -⟩; exact Or.inl (h hev)
  · subst hm
    have hod : Odd (2 * m + 1) := odd_two_mul_add_one m
    have hne : ¬ Even (2 * m + 1) := Int.not_even_iff_odd.2 hod
    have a1 : 2 * ⌈e₀ / 2⌉ ≤ 2 * m + 1 ↔ e₀ ≤ 2 * (m : ℝ) := by
      rw [show (2 * ⌈e₀ / 2⌉ ≤ 2 * m + 1) ↔ ⌈e₀ / 2⌉ ≤ m by omega, Int.ceil_le]
      constructor <;> intro h <;> linarith
    have a2 : 2 * ⌈(e₁ - 1) / 2⌉ + 1 ≤ 2 * m + 1 ↔ e₁ ≤ ((2 * m + 1 : ℤ) : ℝ) := by
      rw [show (2 * ⌈(e₁ - 1) / 2⌉ + 1 ≤ 2 * m + 1) ↔ ⌈(e₁ - 1) / 2⌉ ≤ m by omega, Int.ceil_le]
      push_cast; constructor <;> intro h <;> linarith
    have b1 : 2 * ⌊e₀ / 2⌋ + 2 ≤ 2 * m + 1 ↔ e₀ < 2 * (m : ℝ) := by
      rw [show (2 * ⌊e₀ / 2⌋ + 2 ≤ 2 * m + 1) ↔ ⌊e₀ / 2⌋ < m by omega, Int.floor_lt]
      constructor <;> intro h <;> linarith
    have b2 : 2 * ⌊(e₁ + 1) / 2⌋ + 1 ≤ 2 * m + 1 ↔ e₁ < ((2 * m + 1 : ℤ) : ℝ) := by
      rw [show (2 * ⌊(e₁ + 1) / 2⌋ + 1 ≤ 2 * m + 1) ↔ ⌊(e₁ + 1) / 2⌋ < m + 1 by omega,
        Int.floor_lt]
      push_cast; constructor <;> intro h <;> linarith
    rw [min_le_iff, min_le_iff, a1, a2, b1, b2]
    push_cast at *
    constructor
    · constructor
      · rintro (h | h)
        · exact ⟨fun h' => absurd h' hne, fun _ => by linarith⟩
        · exact ⟨fun h' => absurd h' hne, fun _ => h⟩
      · rintro ⟨-, h⟩; exact Or.inr (h hod)
    · constructor
      · rintro (h | h)
        · exact ⟨fun h' => absurd h' hne, fun _ => by linarith⟩
        · exact ⟨fun h' => absurd h' hne, fun _ => h⟩
      · rintro ⟨-, h⟩; exact Or.inr (h hod)

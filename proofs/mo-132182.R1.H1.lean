import OMAReductions.R_mo_132182_R1
import Mathlib

-- READY step mo-132182.R1.H1 | PR 98763 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3d3

lemma key (x y z : ℝ) (a b c : ℤ) (hx : |x - a| ≤ 1 / 2) (hy : |y - b| ≤ |x - a|)
    (hz : |z - c| ≤ |x - a|) (hodd : Odd (a + b + c)) :
    ∃ A : ℤ, Even (A + b + c) ∧ (x - A) ^ 2 + (y - b) ^ 2 + (z - c) ^ 2 ≤ 1 := by
  have h1 : (y - b) ^ 2 ≤ (x - a) ^ 2 := sq_le_sq.mpr hy
  have h2 : (z - c) ^ 2 ≤ (x - a) ^ 2 := sq_le_sq.mpr hz
  rcases le_total 0 (x - a) with h | h
  · refine ⟨a + 1, ?_, ?_⟩
    · have : a + 1 + b + c = (a + b + c) + 1 := by ring
      rw [this]
      exact hodd.add_odd odd_one
    · rw [abs_of_nonneg h] at hx
      push_cast
      nlinarith
  · refine ⟨a - 1, ?_, ?_⟩
    · have : a - 1 + b + c = (a + b + c) + (-1) := by ring
      rw [this]
      exact hodd.add_odd (by decide)
    · rw [abs_of_nonpos h] at hx
      push_cast
      nlinarith

theorem cover : ∀ x y z : ℝ, ∃ A B C : ℤ, Even (A + B + C) ∧
    (x - A) ^ 2 + (y - B) ^ 2 + (z - C) ^ 2 ≤ 1 := by
  intro x y z
  have hx := abs_sub_round x
  have hy := abs_sub_round y
  have hz := abs_sub_round z
  set a := round x
  set b := round y
  set c := round z
  rcases Int.even_or_odd (a + b + c) with he | ho
  · refine ⟨a, b, c, he, ?_⟩
    obtain ⟨hx1, hx2⟩ := abs_le.mp hx
    obtain ⟨hy1, hy2⟩ := abs_le.mp hy
    obtain ⟨hz1, hz2⟩ := abs_le.mp hz
    nlinarith
  · rcases le_total |y - b| |x - a| with h1 | h1
    · rcases le_total |z - c| |x - a| with h2 | h2
      · obtain ⟨A, hA, hB⟩ := key x y z a b c hx h1 h2 ho
        exact ⟨A, b, c, hA, hB⟩
      · -- z largest
        have h3 : |y - b| ≤ |z - c| := h1.trans h2
        obtain ⟨C, hC, hD⟩ := key z x y c a b hz h2 h3 (by
          have : c + a + b = a + b + c := by ring
          rw [this]; exact ho)
        refine ⟨a, b, C, ?_, ?_⟩
        · have : a + b + C = C + a + b := by ring
          rw [this]; exact hC
        · linarith
    · rcases le_total |z - c| |y - b| with h2 | h2
      · -- y largest
        have h3 : |x - a| ≤ |y - b| := h1
        obtain ⟨B, hB, hD⟩ := key y x z b a c hy h3 h2 (by
          have : b + a + c = a + b + c := by ring
          rw [this]; exact ho)
        refine ⟨a, B, c, ?_, ?_⟩
        · have : a + B + c = B + a + c := by ring
          rw [this]; exact hB
        · linarith
      · -- z largest
        have h3 : |x - a| ≤ |z - c| := h1.trans h2
        obtain ⟨C, hC, hD⟩ := key z x y c a b hz h3 h2 (by
          have : c + a + b = a + b + c := by ring
          rw [this]; exact ho)
        refine ⟨a, b, C, ?_, ?_⟩
        · have : a + b + C = C + a + b := by ring
          rw [this]; exact hC
        · linarith

theorem H1 : ∀ x y z : ℝ, ∃ i j k : ℤ,
    (x - ((-i + j : ℤ) : ℝ)) ^ 2 + (y - ((-i - j + k : ℤ) : ℝ)) ^ 2 +
      (z - ((-k : ℤ) : ℝ)) ^ 2 ≤ 1 := by
  intro x y z
  obtain ⟨A, B, C, ⟨m, hm⟩, h⟩ := cover x y z
  refine ⟨-m, A - m, -C, ?_⟩
  have e1 : -(-m) + (A - m) = A := by ring
  have e2 : -(-m) - (A - m) + -C = B := by omega
  have e3 : -(-C) = C := by ring
  rw [e1, e2, e3]
  exact h

end LB3d3

theorem OMA.solution : OMA.R_mo_132182_R1.H1 := by
  refine ⟨by norm_num, fun x y z => ?_⟩
  obtain ⟨i, j, k, h⟩ := LB3d3.H1 x y z
  exact ⟨i, j, k, by unfold OMA.S_mo_132182.sqDist; rw [one_pow]; exact h⟩

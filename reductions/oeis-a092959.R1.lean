import OMAStatements.S_oeis_a092959
import Mathlib

namespace OMA.R_oeis_a092959_R1

open OMA.S_oeis_a092959

/-- For every odd n, some positive arithmetic progression of n terms has product plus 1 a square. -/
def H1 : Prop := ∀ k : ℕ, ∃ a d : ℕ, 0 < a ∧ 0 < d ∧
  IsSquare ((∏ i ∈ Finset.range (2 * k + 1), (a + i * d)) + 1)

/-- For every even n ≥ 2, some positive arithmetic progression of n terms has product plus 1 a square. -/
def H2 : Prop := ∀ k : ℕ, ∃ a d : ℕ, 0 < a ∧ 0 < d ∧
  IsSquare ((∏ i ∈ Finset.range (2 * k + 2), (a + i * d)) + 1)

theorem of_exists (n : ℕ) (h : ∃ a d : ℕ, 0 < a ∧ 0 < d ∧
    IsSquare ((∏ i ∈ Finset.range n, (a + i * d)) + 1)) : a n ≠ 0 := by
  obtain ⟨x, y, hx, hy, hs⟩ := h
  have hmem : (∏ i ∈ Finset.range n, (x + i * y)) + 1 ∈ S n := ⟨hs, x, y, hx, hy, rfl⟩
  have hne : (S n).Nonempty := ⟨_, hmem⟩
  have hin := Nat.sInf_mem hne
  obtain ⟨_, b, c, _, _, hb⟩ := hin
  unfold a
  rw [hb]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092959.main := by
  intro h1 h2 n hn
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := h2 j
    rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    exact of_exists _ this
  · exact of_exists _ (h1 k)

end OMA.R_oeis_a092959_R1

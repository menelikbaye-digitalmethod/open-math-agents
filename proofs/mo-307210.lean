import OMAStatements.S_mo_307210
import Mathlib

-- Problem: Totient equal to two, and the regular tiling condition (MathOverflow 307210)

namespace OMA.P307210

theorem exists_mid (n : ℕ) (hn : 7 ≤ n) : ∃ x, 2 ≤ x ∧ x + 2 ≤ n ∧ n.Coprime x := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ho
  · rcases Nat.even_or_odd m with hm | hm
    · refine ⟨m - 1, by omega, by omega, ?_⟩
      have e : m + m = 2 + 2 * (m - 1) := by omega
      rw [e, Nat.coprime_add_mul_right_left, Nat.coprime_two_left]
      rcases hm with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    · refine ⟨m - 2, by omega, by omega, ?_⟩
      have e : m + m = 2 ^ 2 + 2 * (m - 2) := by omega
      rw [e, Nat.coprime_add_mul_right_left]
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_two_left]
      rcases hm with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
  · exact ⟨2, le_rfl, by omega, Nat.coprime_two_right.mpr ho⟩

theorem totient_ge_three (n : ℕ) (hn : 7 ≤ n) : 3 ≤ n.totient := by
  obtain ⟨x, hx1, hx2, hx⟩ := exists_mid n hn
  have hsub : ({1, x, n - 1} : Finset ℕ) ⊆ (Finset.range n).filter n.Coprime := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hy with rfl | rfl | rfl
    · exact ⟨by omega, Nat.coprime_one_right n⟩
    · exact ⟨by omega, hx⟩
    · refine ⟨by omega, ?_⟩
      rw [Nat.coprime_self_sub_right (by omega)]
      exact Nat.coprime_one_right n
  have h3 : ({1, x, n - 1} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.mpr ⟨1, x, n - 1, by omega, by omega, by omega, rfl⟩
  have := Finset.card_le_card hsub
  rw [Nat.totient_eq_card_coprime]
  exact le_trans h3.ge this

end OMA.P307210

open OMA.P307210 in
theorem OMA.solution : type_of% @OMA.S_mo_307210.main := by
  refine ⟨fun n => ⟨fun h => ?_, ?_⟩, fun p q hp hq => ⟨fun h => ?_, ?_⟩⟩
  · by_cases hn : 7 ≤ n
    · have := totient_ge_three n hn
      omega
    · interval_cases n <;> first | omega | exact absurd h (by decide)
  · rintro (rfl | rfl | rfl) <;> decide
  · have hp' : (p : ℚ) ≠ 0 := by positivity
    have hq' : (q : ℚ) ≠ 0 := by positivity
    have h2 : (2 * q + 2 * p : ℚ) = p * q := by
      field_simp at h
      linarith
    have h3 : 2 * q + 2 * p = p * q := by exact_mod_cast h2
    have bp : p ≤ 6 := by
      by_contra hc
      rcases Nat.lt_or_ge q 3 with hq3 | hq3
      · interval_cases q <;> omega
      · nlinarith
    have bq : q ≤ 6 := by
      by_contra hc
      rcases Nat.lt_or_ge p 3 with hp3 | hp3
      · interval_cases p <;> omega
      · nlinarith
    interval_cases p <;> interval_cases q <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

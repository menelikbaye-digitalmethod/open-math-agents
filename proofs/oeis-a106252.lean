import OMAStatements.S_oeis_a106252
import Mathlib.Tactic

open Finset OMA.S_oeis_a106252

theorem L n : a n = n + n / 2 + n / 3 := by
  rw [a, show triples n = (Icc 1 n).image (λ x => (x, x, x)) ∪
      (Icc 1 (n / 2)).image (λ x => (x, x, 2 * x)) ∪
      (Icc 1 (n / 3)).image λ x => (x, 2 * x, 3 * x) by
    ext ⟨x, y, z⟩
    simp [triples]
    constructor
    · rintro ⟨⟨⟨_, _⟩, _, _, _⟩, _, _, _, ⟨c, _⟩, d, _⟩
      have : d < 3 := by nlinarith
      interval_cases d <;> (have : c < 4 := by nlinarith) <;> interval_cases c <;> omega
    · rintro (⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩) <;> ring_nf <;>
        simp [Nat.mul_dvd_mul_iff_left h.1] <;> omega]
  repeat rw [card_union_of_disjoint]
  repeat rw [card_image_of_injective]
  all_goals simp [Function.Injective, disjoint_left] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a106252.main := by simp [L]; omega

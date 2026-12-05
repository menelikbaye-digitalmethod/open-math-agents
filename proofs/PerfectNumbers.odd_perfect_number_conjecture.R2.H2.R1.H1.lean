import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1
import Mathlib

-- READY step PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R1.H1 | PR 96024 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1sqp

theorem sigma_odd (k : ℕ) (hk : Odd (k * k)) : Odd (∑ d ∈ (k * k).divisors, d) := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hkk : k * k ≠ 0 := mul_ne_zero hk0 hk0
  have hcard : Odd (k * k).divisors.card := by
    rw [Nat.card_divisors hkk]
    apply Finset.prod_induction (p := Odd)
    · intro a b ha hb
      exact ha.mul hb
    · exact odd_one
    · intro p _
      rw [Nat.factorization_mul hk0 hk0, Finsupp.add_apply]
      exact ⟨k.factorization p, by ring⟩
  have hmod : (∑ d ∈ (k * k).divisors, d) % 2 = (k * k).divisors.card % 2 := by
    rw [Finset.sum_nat_mod, Finset.card_eq_sum_ones, Finset.sum_nat_mod (f := fun _ => 1)]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    have hd' : d ∣ k * k := Nat.dvd_of_mem_divisors hd
    have hodd : Odd d := Odd.of_dvd_nat hk hd'
    rw [Nat.odd_iff.mp hodd]
  rw [Nat.odd_iff] at hcard ⊢
  omega

theorem not_perfect : ∀ m : ℕ, Odd m → IsSquare m → ¬ m.Perfect := by
  rintro m hm ⟨k, rfl⟩ hp
  have hpos : 0 < k * k := hm.pos
  have h := (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hp
  have := sigma_odd k hm
  rw [h] at this
  exact (Nat.not_even_iff_odd.mpr this) (even_two_mul _)

theorem even_of_sq : ∀ n : ℕ, Nat.Perfect n → ¬ 105 ∣ n → IsSquare n → Even n := by
  intro n hp _ hsq
  by_contra hne
  exact not_perfect n (Nat.not_even_iff_odd.mp hne) hsq hp

end LB1sqp

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1.H1 :=
  LB1sqp.even_of_sq

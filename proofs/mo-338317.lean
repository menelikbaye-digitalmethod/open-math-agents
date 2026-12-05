import OMAStatements.S_mo_338317
import Mathlib

-- Disproof at D = -3, m = 10: the sum is (10/1) + (10/3) = 2, but a form of discriminant -3 has
-- odd coefficients, so an even value forces both arguments even and the value is 0 mod 4.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_338317
open OMA.S_mo_338317

/-- No binary quadratic form of discriminant `-3` takes the value `10`: its three coefficients are
odd, so an even value forces both arguments even and the value into `4 ℤ`. -/
lemma no_ten (A B C x y : ℤ) (hD : B ^ 2 - 4 * A * C = -3) :
    A * x ^ 2 + B * x * y + C * y ^ 2 ≠ 10 := by
  intro hv
  have hB : Odd B := by
    rcases Int.even_or_odd B with ⟨k, hk⟩ | h
    · exfalso
      subst hk
      have h4 : 4 * (k * k - A * C) = -3 := by linear_combination hD
      omega
    · exact h
  obtain ⟨k, hk⟩ := hB
  have h4 : 4 * (A * C) = 4 * (k * (k + 1) + 1) := by
    subst hk
    linear_combination -hD
  have hAC : A * C = k * (k + 1) + 1 := by omega
  have hodd : Odd (A * C) := by
    rw [hAC]
    exact (Int.even_mul_succ_self k).add_one
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := Int.odd_mul.mp hodd
  subst hs ht hk
  rcases Int.even_or_odd x with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
    rcases Int.even_or_odd y with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
    subst hp hq <;> ring_nf at hv <;> omega

theorem solution : ¬ (∀ D : ℤ, D < 0 → D % 4 = 1 → ∀ m : ℤ, 0 < m →
    (RepBySquareClass D m ↔ ∑ c ∈ Nat.divisors D.natAbs, jacobiSym m c ≠ 0)) := by
  intro h
  have hdiv : Nat.divisors (Int.natAbs (-3)) = {1, 3} := by decide
  have h3 : jacobiSym 10 3 = 1 := by
    rw [jacobiSym.mod_left]
    norm_num
  have hsum : ∑ c ∈ Nat.divisors (Int.natAbs (-3)), jacobiSym 10 c ≠ 0 := by
    rw [hdiv, Finset.sum_pair (by norm_num), jacobiSym.one_right, h3]
    norm_num
  obtain ⟨a, B, C, -, -, hD, x, y, hv⟩ :=
    (h (-3) (by norm_num) (by norm_num) 10 (by norm_num)).mpr hsum
  exact no_ten (a ^ 2) B C x y hD hv

end OMA.P_mo_338317

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338317.main) := OMA.P_mo_338317.solution

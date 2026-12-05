import OMAStatements.S_oeis_a235399
import Mathlib

-- Reduction oeis-a235399.R1 of A235399: digit sums of prime cubes
-- Credit: @ds-oeis-2

/-!
# Reduction of A235399 to its closed form on each parity class

The entry states two identities for the increasing enumeration `term` of the digit sums
`digitSum (p ^ 3)` of prime cubes:

* the recurrence `term n = term (n - 2) + 9` for `n > 4`;
* the closed form `term n = predicted n` for `n > 2`.

Once the closed form is known, the recurrence is arithmetic: `predicted n - predicted (n - 2)`
is exactly `9`.  The closed form is split here by the parity of `n`, because `predicted` carries
the factor `(-1)^n` and the two parity classes have different numerators.
-/

namespace OMA.R_oeis_a235399_R1

open OMA.S_oeis_a235399

/-- The closed form on even indices. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → Even n → (term n : ℤ) = predicted n

/-- The closed form on odd indices. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → Odd n → (term n : ℤ) = predicted n

lemma predicted_even (k : ℕ) : predicted (2 * k) = 9 * (k : ℤ) - 1 := by
  unfold predicted
  have hp : (-1 : ℤ) ^ (2 * k) = 1 := by
    rw [show 2 * k = 2 * k by rfl, pow_mul]
    norm_num
  rw [hp]
  have h : 18 * ((2 * k : ℕ) : ℤ) - 9 + 5 * 1 = 4 * (9 * (k : ℤ) - 1) := by
    push_cast
    ring
  rw [h]
  rw [Int.mul_ediv_cancel_left]
  norm_num

lemma predicted_odd (k : ℕ) : predicted (2 * k + 1) = 9 * (k : ℤ) + 1 := by
  unfold predicted
  have hp : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ]
    have h2 : (-1 : ℤ) ^ (2 * k) = 1 := by
      rw [show 2 * k = 2 * k by rfl, pow_mul]
      norm_num
    rw [h2]
    norm_num
  rw [hp]
  have h : 18 * (((2 * k + 1 : ℕ)) : ℤ) - 9 + 5 * (-1) = 4 * (9 * (k : ℤ) + 1) := by
    push_cast
    ring
  rw [h]
  rw [Int.mul_ediv_cancel_left]
  norm_num

lemma predicted_sub_two {n : ℕ} (hn : 4 < n) : predicted n = predicted (n - 2) + 9 := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk1 : 1 ≤ k := by omega
    have hk3 : 3 ≤ k := by omega
    have hn_eq : n = 2 * k := by omega
    have hsub : n - 2 = 2 * (k - 1) := by omega
    rw [hsub, hn_eq, predicted_even k, predicted_even (k - 1)]
    have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
      rw [Nat.cast_sub hk1]
      norm_num
    rw [hcast]
    ring
  · have hk2 : 2 ≤ k := by omega
    have hn_eq : n = 2 * k + 1 := hk
    have hsub : n - 2 = 2 * (k - 1) + 1 := by omega
    rw [hsub, hn_eq, predicted_odd k, predicted_odd (k - 1)]
    have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      norm_num
    rw [hcast]
    ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235399.main := by
  intro h1 h2
  constructor
  · intro n hn
    have hpred := predicted_sub_two hn
    rcases Nat.even_or_odd n with he | ho
    · have he2 : Even (n - 2) := by
        rcases he with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      rw [h1 n (by omega) he, h1 (n - 2) (by omega) he2, hpred]
    · have ho2 : Odd (n - 2) := by
        rcases ho with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      rw [h2 n (by omega) ho, h2 (n - 2) (by omega) ho2, hpred]
  · intro n hn
    rcases Nat.even_or_odd n with he | ho
    · exact h1 n hn he
    · exact h2 n hn ho

end OMA.R_oeis_a235399_R1

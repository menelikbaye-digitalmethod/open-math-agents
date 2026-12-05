import OMAStatements.S_oeis_a308662
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

namespace OMA.R_oeis_a308662_R2

private theorem square_mod_twelve (x : ℤ) : x ^ 2 % 12 = (x % 6) ^ 2 % 12 := by
  have he : x = x % 6 + 6 * (x / 6) := by omega
  have hs : x ^ 2 = (x % 6) ^ 2 + 12 * (x % 6 * (x / 6) + 3 * (x / 6) ^ 2) := by
    conv_lhs => rw [he]
    ring
  rw [hs, Int.add_mul_emod_self_left]

private theorem coordinates_mod_six {x y k : ℤ} (h : x ^ 2 + y ^ 2 = 12 * k + 5) :
    ((x % 6 = 1 ∨ x % 6 = 5) ∧ (y % 6 = 2 ∨ y % 6 = 4)) ∨
    ((y % 6 = 1 ∨ y % 6 = 5) ∧ (x % 6 = 2 ∨ x % 6 = 4)) := by
  have hm : ((x % 6) ^ 2 + (y % 6) ^ 2) % 12 = 5 := by
    calc
      _ = (((x % 6) ^ 2 % 12) + ((y % 6) ^ 2 % 12)) % 12 := Int.add_emod _ _ _
      _ = (x ^ 2 + y ^ 2) % 12 := by
        rw [← square_mod_twelve x, ← square_mod_twelve y, ← Int.add_emod]
      _ = 5 := by rw [h]; omega
  have hx₀ := Int.emod_nonneg x (by decide : (6 : ℤ) ≠ 0)
  have hx₁ := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 6)
  have hy₀ := Int.emod_nonneg y (by decide : (6 : ℤ) ≠ 0)
  have hy₁ := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 6)
  interval_cases hx : x % 6 <;> interval_cases hy : y % 6 <;> (norm_num at hm <;> norm_num)

private theorem c_of_coordinate (x : ℤ) (hx : x % 6 = 1 ∨ x % 6 = 5) :
    ∃ c : ℤ, x ^ 2 = 12 * (c * (3 * c + 1)) + 1 := by
  rcases hx with hx | hx
  · refine ⟨x / 6, ?_⟩
    have he : x = 6 * (x / 6) + 1 := by omega
    conv_lhs => rw [he]
    ring
  · refine ⟨-(x / 6) - 1, ?_⟩
    have he : x = 6 * (x / 6) + 5 := by omega
    conv_lhs => rw [he]
    ring

private theorem d_of_coordinate (y : ℤ) (hy : y % 6 = 2 ∨ y % 6 = 4) :
    ∃ d : ℤ, y ^ 2 = 12 * (d * (3 * d + 2)) + 4 := by
  rcases hy with hy | hy
  · refine ⟨y / 6, ?_⟩
    have he : y = 6 * (y / 6) + 2 := by omega
    conv_lhs => rw [he]
    ring
  · refine ⟨-(y / 6) - 1, ?_⟩
    have he : y = 6 * (y / 6) + 4 := by omega
    conv_lhs => rw [he]
    ring

private theorem forms_of_squares {x y k : ℤ} (h : x ^ 2 + y ^ 2 = 12 * k + 5) :
    ∃ c d : ℤ, k = c * (3 * c + 1) + d * (3 * d + 2) := by
  rcases coordinates_mod_six h with hxy | hyx
  · obtain ⟨c, hc⟩ := c_of_coordinate x hxy.1
    obtain ⟨d, hd⟩ := d_of_coordinate y hxy.2
    exact ⟨c, d, by linarith only [h, hc, hd]⟩
  · obtain ⟨c, hc⟩ := c_of_coordinate y hyx.1
    obtain ⟨d, hd⟩ := d_of_coordinate x hyx.2
    exact ⟨c, d, by linarith only [h, hc, hd]⟩

private theorem lift_five {n : ℕ} (a b : ℕ) (c d : ℤ)
    (h : (n : ℤ) = ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2)) :
    ((25 * n + 10 : ℕ) : ℤ) = ((2 ^ a * 5 ^ (b + 1)) ^ 2 : ℕ) +
      (-5 * c - 1) * (3 * (-5 * c - 1) + 1) + (-5 * d - 2) * (3 * (-5 * d - 2) + 2) := by
  push_cast at h ⊢
  rw [pow_succ]
  linear_combination 25 * h

/-- The finite range verified by exact enumeration of the three summands. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 200000000 →
  ∃ a b : ℕ, ∃ c d : ℤ, (n : ℤ) = ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2)

/-- Above the checked range, it suffices to solve the prime-factor condition
on the integers that cannot be reduced by dividing 12*n+5 by 25. -/
def H2 : Prop := ∀ n : ℕ, 200000000 < n → n % 25 ≠ 10 →
  ∃ a b : ℕ, let s := (2 ^ a * 5 ^ b) ^ 2
    s ≤ n ∧ let m := 12 * (n - s) + 5
      ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308662.main := by
  intro finite arithmetic n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hb : n ≤ 200000000
    · exact finite n hn hb
    by_cases hr : n % 25 = 10
    · let m := n / 25
      have he : n = 25 * m + 10 := by dsimp [m]; omega
      have hm : 0 < m := by dsimp [m]; omega
      obtain ⟨a, b, c, d, h⟩ := ih m (by dsimp [m]; omega) hm
      exact ⟨a, b + 1, -5 * c - 1, -5 * d - 2, he ▸ lift_five a b c d h⟩
    · obtain ⟨a, b, hs, hp⟩ := arithmetic n (lt_of_not_ge hb) hr
      obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr hp
      have hxy' := congrArg (fun m : ℕ => (m : ℤ)) hxy
      push_cast [Nat.cast_sub hs] at hxy'
      obtain ⟨c, d, hd⟩ := forms_of_squares hxy'.symm
      refine ⟨a, b, c, d, ?_⟩
      push_cast
      linarith only [hd]

end OMA.R_oeis_a308662_R2

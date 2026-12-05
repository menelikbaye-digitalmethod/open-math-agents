import OMAReductions.R_OeisA262824_conjecture_2_R1
import Mathlib

-- Reduction OeisA262824.conjecture_2.R1.H2.R2 of step OeisA262824.conjecture_2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA262824_conjecture_2_R1_H2_R2

/-- Finite range with at most five choices for the fourth-power base. -/
def H1 : Prop :=
  ∀ n : ℕ, n < 1000000 →
    ∃ w x y z : ℕ, z ≤ 4 ∧ n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + z ^ 4

/-- Large twelfth-power-free exceptions to the ternary form can be shifted
into that form by subtracting a positive doubled cube. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 ≤ n →
    (∀ d : ℕ, 1 < d → ¬ d ^ 12 ∣ n) →
    (¬ ∃ w x z : ℕ, n = w ^ 2 + x ^ 3 + z ^ 4) →
    ∃ y : ℕ, 0 < y ∧ 2 * y ^ 3 ≤ n ∧
      ∃ w x z : ℕ, n - 2 * y ^ 3 = w ^ 2 + x ^ 3 + z ^ 4

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_2_R1.H2 := by
  classical
  intro hFinite hExceptional
  have all (n : ℕ) : ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + z ^ 4 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 1000000
      · obtain ⟨w, x, y, z, _, he⟩ := hFinite n hn
        exact ⟨w, x, y, z, he⟩
      · by_cases hdiv : ∃ d : ℕ, 1 < d ∧ d ^ 12 ∣ n
        · obtain ⟨d, hd, m, rfl⟩ := hdiv
          have hpow : 1 < d ^ 12 := by
            calc
              1 < (2 : ℕ) ^ 12 := by norm_num
              _ ≤ d ^ 12 := Nat.pow_le_pow_left hd 12
          have hmpos : 0 < m := by
            by_contra! hm
            have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
            simp [hm0] at hn
          have hlt : m < d ^ 12 * m := by
            simpa using Nat.mul_lt_mul_of_pos_right hpow hmpos
          obtain ⟨w, x, y, z, he⟩ := ih m hlt
          refine ⟨d ^ 6 * w, d ^ 4 * x, d ^ 4 * y, d ^ 3 * z, ?_⟩
          conv_lhs => rw [he]
          ring
        · by_cases hternary : ∃ w x z : ℕ, n = w ^ 2 + x ^ 3 + z ^ 4
          · obtain ⟨w, x, z, he⟩ := hternary
            exact ⟨w, x, 0, z, by simpa using he⟩
          · have hfree (d : ℕ) (hd : 1 < d) : ¬ d ^ 12 ∣ n :=
              fun h => hdiv ⟨d, hd, h⟩
            obtain ⟨y, _, hy, w, x, z, hr⟩ :=
              hExceptional n (Nat.le_of_not_gt hn) hfree hternary
            refine ⟨w, x, y, z, ?_⟩
            calc
              n = (n - 2 * y ^ 3) + 2 * y ^ 3 := (Nat.sub_add_cancel hy).symm
              _ = w ^ 2 + x ^ 3 + 2 * y ^ 3 + z ^ 4 := by
                rw [hr]
                ac_rfl
  intro n _
  exact all n

end OMA.R_OeisA262824_conjecture_2_R1_H2_R2

import OMAReductions.R_oeis_a275471_R1

-- Reduction oeis-a275471.R1.H1.R1 of step oeis-a275471.R1.H1
-- Credit: @pat198707

/-!
# Odd numbers in A275471: what the three-square theorem settles

If `n - 1 = p^2 + q^2 + r^2`, two of `p, q, r` have the same parity; with these as `x, y` and the
third as `z` this is a representation with `k = 0`. So for odd `n` only `n - 1 = 4^a (8b + 7)` with
`a ≥ 1` is left. For `a = 1` the number `n - 4 = 32b + 25` is a sum of three squares; modulo `8`
exactly one of them is odd and the other two are `2s, 2t` with `s, t` of the same parity, which is
a representation with `k = 1`. What remains, besides the three-square theorem itself (`H1`), is
`a = 2` (`H2`) and `a ≥ 3` without the exception `449 = 4^3 * 7 + 1` (`H3`).
-/

namespace OMA.R_oeis_a275471_R1_H1_R1

open OMA.S_oeis_a275471

/-- The hard direction of Legendre's three-square theorem. -/
def H1 : Prop := ∀ m : ℕ, (¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7)) →
    ∃ p q r : ℕ, p ^ 2 + q ^ 2 + r ^ 2 = m

/-- The numbers `n = 16 (8b + 7) + 1` have a representation. -/
def H2 : Prop := ∀ b : ℕ, ∃ k x y z : ℕ, P (16 * (8 * b + 7) + 1) k x y z

/-- The numbers `n = 4^a (8b + 7) + 1` with `a ≥ 3`, other than `449`, have a representation. -/
def H3 : Prop := ∀ a b : ℕ, 3 ≤ a → 4 ^ a * (8 * b + 7) + 1 ≠ 449 →
    ∃ k x y z : ℕ, P (4 ^ a * (8 * b + 7) + 1) k x y z

theorem of_pair (n k s t z : ℕ) (hp : s % 2 = t % 2) (he : 4 ^ k * (1 + s ^ 2 + t ^ 2) + z ^ 2 = n) :
    ∃ k x y z : ℕ, P n k x y z := by
  rcases le_total s t with h | h
  · exact ⟨k, s, t, z, h, hp, he⟩
  · exact ⟨k, t, s, z, h, hp.symm, by rw [← he]; ring⟩

theorem zero_case (n p q r : ℕ) (h : 1 + (p ^ 2 + q ^ 2 + r ^ 2) = n) :
    ∃ k x y z : ℕ, P n k x y z := by
  have hpar : p % 2 = q % 2 ∨ p % 2 = r % 2 ∨ q % 2 = r % 2 := by omega
  rcases hpar with hp | hp | hp
  · exact of_pair n 0 p q r hp (by rw [← h]; ring)
  · exact of_pair n 0 p r q hp (by rw [← h]; ring)
  · exact of_pair n 0 q r p hp (by rw [← h]; ring)

theorem sq_mod_eight (x : ℕ) : (x % 2 = 1 ∧ x ^ 2 % 8 = 1) ∨ (x % 4 = 0 ∧ x ^ 2 % 8 = 0) ∨
    (x % 4 = 2 ∧ x ^ 2 % 8 = 4) := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
      x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [Nat.pow_mod, h] <;> omega

theorem half_case (n p q r : ℕ) (h : 4 + (p ^ 2 + q ^ 2 + r ^ 2) = n) (hp : p % 2 = 0)
    (hq : q % 2 = 0) (hs : p / 2 % 2 = q / 2 % 2) : ∃ k x y z : ℕ, P n k x y z := by
  obtain ⟨s, rfl⟩ : ∃ s, p = 2 * s := ⟨p / 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, q = 2 * t := ⟨q / 2, by omega⟩
  exact of_pair n 1 s t r (by omega) (by rw [← h]; ring)

theorem one_case (n p q r : ℕ) (h : 4 + (p ^ 2 + q ^ 2 + r ^ 2) = n) (hn : n % 8 = 5) :
    ∃ k x y z : ℕ, P n k x y z := by
  rcases sq_mod_eight p with hp | hp | hp <;> rcases sq_mod_eight q with hq | hq | hq <;>
    rcases sq_mod_eight r with hr | hr | hr <;>
    first
    | (exfalso; omega)
    | exact half_case n p q r h (by omega) (by omega) (by omega)
    | exact half_case n p r q (by rw [← h]; ring) (by omega) (by omega) (by omega)
    | exact half_case n q r p (by rw [← h]; ring) (by omega) (by omega) (by omega)

theorem not_form {m : ℕ} (hm : m % 8 = 1) : ¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7) := by
  rintro ⟨a, b, rfl⟩
  rcases a with _ | a
  · simp only [pow_zero, one_mul] at hm
    omega
  · rw [pow_succ, mul_assoc, mul_left_comm] at hm
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a275471_R1.H1 := by
  intro h1 h2 h3 n hn hne
  by_cases hf : ∃ a b : ℕ, n - 1 = 4 ^ a * (8 * b + 7)
  · obtain ⟨a, b, hab⟩ := hf
    obtain rfl : n = 4 ^ a * (8 * b + 7) + 1 := by omega
    rcases a with _ | _ | _ | a
    · simp only [pow_zero, one_mul] at hn
      omega
    · obtain ⟨p, q, r, h⟩ := h1 (32 * b + 25) (not_form (by omega))
      exact one_case _ p q r (by rw [h]; ring) (by norm_num; omega)
    · exact h2 b
    · exact h3 (a + 3) b (by omega) hne
  · obtain ⟨p, q, r, h⟩ := h1 (n - 1) hf
    exact zero_case n p q r (by omega)

end OMA.R_oeis_a275471_R1_H1_R1

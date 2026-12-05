import OMAStatements.S_oeis_a373867
import Mathlib

-- Reduction oeis-a373867.R1 of A373867: perfect powers of the form x^y + y^x, where x > 1 and y > 1.
-- Credit: @PieLord757
-- Proved here: the two listed pairs give perfect powers (2^4 + 4^2 = 2^5, 2^6 + 6^2 = 10^2), and
-- for x, y both odd with x = y (mod 4), x^y + y^x = 2 (mod 4), so it is not a perfect power.
-- The remaining parity classes are left as H1 (both odd, x /= y mod 4), H2 (mixed parity) and
-- H3 (both even, other than the two listed pairs).

namespace OMA.R_oeis_a373867_R1

open OMA.S_oeis_a373867

/-- Both odd, in different classes modulo 4. -/
def H1 : Prop := ∀ x y : ℕ, 1 < x → x < y → x % 2 = 1 → y % 2 = 1 → x % 4 ≠ y % 4 →
  ¬ IsPerfectPower (x ^ y + y ^ x)

/-- Mixed parity. -/
def H2 : Prop := ∀ x y : ℕ, 1 < x → x < y → x % 2 ≠ y % 2 → ¬ IsPerfectPower (x ^ y + y ^ x)

/-- Both even, other than (2, 4) and (2, 6). -/
def H3 : Prop := ∀ x y : ℕ, 1 < x → x < y → x % 2 = 0 → y % 2 = 0 →
  ¬ ((x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6)) → ¬ IsPerfectPower (x ^ y + y ^ x)

lemma sq_mod4_odd (x : ℕ) (hx : x % 2 = 1) : x ^ 2 % 4 = 1 := by
  have h : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := Nat.pow_mod x 2 4
  have : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h2 : x % 2 = x % 4 % 2 := (Nat.mod_mod_of_dvd x (by norm_num)).symm
  interval_cases hx4 : x % 4 <;> simp_all

lemma odd_pow_mod4 (x y : ℕ) (hx : x % 2 = 1) (hy : y % 2 = 1) : x ^ y % 4 = x % 4 := by
  obtain ⟨t, rfl⟩ : ∃ t, y = 2 * t + 1 := ⟨y / 2, by omega⟩
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, sq_mod4_odd x hx]
  simp

lemma not_pp_of_mod4 (m : ℕ) (h : m % 4 = 2) : ¬ IsPerfectPower m := by
  rintro ⟨-, c, b, hb, rfl⟩
  rcases Nat.even_or_odd c with hc | hc
  · obtain ⟨d, rfl⟩ := hc
    have : 4 ∣ (d + d) ^ b := by
      obtain ⟨e, rfl⟩ : ∃ e, b = e + 2 := ⟨b - 2, by omega⟩
      exact ⟨(d + d) ^ e * d ^ 2, by ring⟩
    omega
  · have : Odd (c ^ b) := hc.pow
    obtain ⟨k, hk⟩ := this
    omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a373867.main := by
  intro h1 h2 h3 x y hx hxy
  constructor
  · intro hpp
    by_contra hne
    by_cases hpar : x % 2 = y % 2
    · rcases Nat.mod_two_eq_zero_or_one x with h0 | h0
      · exact h3 x y hx hxy h0 (by omega) hne hpp
      · by_cases h4 : x % 4 = y % 4
        · apply not_pp_of_mod4 _ _ hpp
          have e1 := odd_pow_mod4 x y h0 (by omega)
          have e2 := odd_pow_mod4 y x (by omega) h0
          omega
        · exact h1 x y hx hxy h0 (by omega) h4 hpp
    · exact h2 x y hx hxy hpar hpp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by norm_num, 2, 5, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 10, 2, by norm_num, by norm_num⟩

end OMA.R_oeis_a373867_R1

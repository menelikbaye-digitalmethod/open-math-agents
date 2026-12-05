import OMAStatements.S_oeis_a237930
import Mathlib

namespace A237930

lemma two_a (n : ℕ) : 2 * OMA.S_oeis_a237930.a n + 1 = 7 * 3 ^ n := by
  unfold OMA.S_oeis_a237930.a
  obtain ⟨k, hk⟩ : Odd (3 ^ n) := Odd.pow (by decide)
  rw [pow_succ]
  omega

/-- If 3 is a square and 7 is not, then `7 * 3 ^ n ≠ 1`. -/
lemma no_sol {p : ℕ} [Fact p.Prime] (h3 : IsSquare (3 : ZMod p)) (h7 : ¬ IsSquare (7 : ZMod p))
    (n : ℕ) : (7 : ZMod p) * 3 ^ n ≠ 1 := by
  intro h
  obtain ⟨x, hx⟩ := h3
  rw [hx, ← pow_two, ← pow_mul, mul_comm 2 n, pow_mul] at h
  have hx0 : x ^ n ≠ 0 := fun h0 => by simp [h0] at h
  exact h7 ⟨(x ^ n)⁻¹, by field_simp; linear_combination h⟩

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

end A237930

theorem OMA.solution : type_of% @OMA.S_oeis_a237930.main := by
  intro n p hp hdvd hmem
  have hfp : Fact p.Prime := ⟨hp⟩
  have h1 : (7 : ZMod p) * 3 ^ n = 1 := by
    have h := congrArg (fun t : ℕ => (t : ZMod p)) (A237930.two_a n)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd] at h
    rw [← h]; ring
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  -- quadratic reciprocity: for p in the listed classes mod 84, 3 is a square mod p and 7 is not
  have key : IsSquare ((3 : ℕ) : ZMod p) ∧ ¬ IsSquare ((7 : ℕ) : ZMod p) := by
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4 <;> [
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by norm_num),
        ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by norm_num)];
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by norm_num) (by omega),
        ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by norm_num) (by omega)]] <;>
    rw [← ZMod.natCast_mod p 3, ← ZMod.natCast_mod p 7,
      ← Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 84), ← Nat.mod_mod_of_dvd p (by norm_num : 7 ∣ 84)] <;>
    rcases hmem with h | h | h | h | h | h <;> rw [h] <;> first | omega | decide
  exact A237930.no_sol (by exact_mod_cast key.1) (by exact_mod_cast key.2) n h1

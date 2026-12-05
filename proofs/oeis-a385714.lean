import OMAStatements.S_oeis_a385714
import Mathlib

namespace OMA.P_oeis_a385714

open OMA.S_oeis_a385714

theorem one_notMem (n : ℕ) : 1 ∉ R n := by
  rintro ⟨-, x, y, z, hx, hxy, hyz, h⟩
  rw [one_pow] at h
  have : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ hx
  have : 1 ≤ y ^ 3 := Nat.one_le_pow _ _ (by omega)
  omega

theorem cubes_mod9 : ∀ x y z : ZMod 9, x ^ 3 + y ^ 3 + z ^ 3 ≠ 4 ∧ x ^ 3 + y ^ 3 + z ^ 3 ≠ 5 := by
  decide

theorem two_notMem (m : ℕ) : 2 ∉ R (3 * m + 2) := by
  rintro ⟨-, x, y, z, -, -, -, h⟩
  have h2 := congrArg (Nat.cast : ℕ → ZMod 9) h
  push_cast at h2
  have h8 : (2 : ZMod 9) ^ (3 * m + 2) = 4 * (-1) ^ m := by
    rw [pow_add, pow_mul]
    have : (2 : ZMod 9) ^ 3 = -1 := by decide
    rw [this, mul_comm]
    congr 1
  rw [h8] at h2
  rcases neg_one_pow_eq_or (ZMod 9) m with e | e
  · rw [e] at h2
    exact (cubes_mod9 _ _ _).1 (by rw [h2]; decide)
  · rw [e] at h2
    exact (cubes_mod9 _ _ _).2 (by rw [h2]; decide)

theorem two_mem (m : ℕ) : 2 ∈ R (3 * m + 24) := by
  refine ⟨by norm_num, 9 * 2 ^ m, 58 * 2 ^ m, 255 * 2 ^ m, by positivity, ?_, ?_, ?_⟩
  · have : 0 < 2 ^ m := by positivity
    omega
  · have : 0 < 2 ^ m := by positivity
    omega
  · rw [pow_add, pow_mul']
    ring

theorem three_mem (m : ℕ) : 3 ∈ R (3 * m + 23) := by
  refine ⟨by norm_num, 1658 * 3 ^ m, 3202 * 3 ^ m, 3843 * 3 ^ m, by positivity, ?_, ?_, ?_⟩
  · have : 0 < 3 ^ m := by positivity
    omega
  · have : 0 < 3 ^ m := by positivity
    omega
  · rw [pow_add, pow_mul']
    ring

end OMA.P_oeis_a385714

open OMA.S_oeis_a385714 OMA.P_oeis_a385714 in
theorem OMA.solution : type_of% @OMA.S_oeis_a385714.main := by
  refine ⟨fun n hn h3 => ?_, fun n hn h3 => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 24 := ⟨(n - 24) / 3, by omega⟩
    refine IsLeast.csInf_eq ⟨two_mem m, fun k hk => ?_⟩
    have h0 : 0 < k := hk.1
    have h1 : k ≠ 1 := fun e => one_notMem _ (e ▸ hk)
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 23 := ⟨(n - 23) / 3, by omega⟩
    refine IsLeast.csInf_eq ⟨three_mem m, fun k hk => ?_⟩
    have h0 : 0 < k := hk.1
    have h1 : k ≠ 1 := fun e => one_notMem _ (e ▸ hk)
    have h2 : k ≠ 2 := fun e => two_notMem (m + 7) (by
      have : 3 * (m + 7) + 2 = 3 * m + 23 := by ring
      rw [this]; exact e ▸ hk)
    omega

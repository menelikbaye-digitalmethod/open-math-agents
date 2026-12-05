import OMAStatements.S_mse_807649
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_807649.main := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro x y u v hx hy hu hv h
  obtain ⟨c, rfl⟩ := hu
  obtain ⟨d, rfl⟩ := hv
  simp only [pow_add] at h ⊢
  have hB : 0 < y ^ d := pow_pos hy d
  have hlt : y ^ d < x ^ c := by
    by_contra hc
    have hle : x ^ c ≤ y ^ d := not_lt.mp hc
    exact absurd h (not_lt.mpr (Nat.mul_le_mul hle hle))
  nlinarith

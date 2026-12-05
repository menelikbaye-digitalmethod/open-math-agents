import OMAStatements.S_oeis_a215944
import Mathlib

-- 7455709 has the smaller base-two Fermat pseudoprime divisor 7957.
-- In Coman's form, the three factors are all 1 modulo p - 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215944.main) := fun h => by
  refine absurd (h 7455709 ⟨by decide +kernel, by norm_num⟩
    ⟨7957, by decide, ⟨937, rfl⟩, by decide +kernel, by norm_num⟩ ?_) (by omega)
  rintro ⟨_|_|p, m, n, h⟩
  · simp at h
  · simp at h
  let f (i : ℕ) := 1 + (i + 1) * (p + 1)
  have e (i : ℕ) : (i + 1) * (p + 2) - i = f i := by
    dsimp [f]
    rw [Nat.mul_succ]
    omega
  rw [e, e] at h
  have d : p + 2 ∣ 7455709 := ⟨_, by rw [h, mul_assoc]⟩
  have hd : p + 1 ∣ 7455708 := ⟨(f m + m + 1) * f n + n + 1, by
    dsimp [f] at h ⊢
    nlinarith⟩
  have c : (p + 2) ^ 3 ≤ 7455709 := by
    rw [h, pow_succ, pow_two]
    gcongr <;> dsimp [f] <;> nlinarith
  have : p < 194 := by
    have := lt_of_pow_lt_pow_left' 3 (c.trans_lt (by decide : 7455709 < 196 ^ 3))
    omega
  interval_cases p <;> norm_num at d <;> norm_num at hd

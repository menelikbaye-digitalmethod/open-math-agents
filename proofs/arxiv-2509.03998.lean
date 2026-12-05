import OMAStatements.S_arxiv_2509_03998
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03998.main := by
  intro x y
  constructor
  · intro h
    by_cases hx : x = 0
    · subst hx
      refine ⟨rfl, ?_⟩
      have : y ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    · exfalso
      have hd : x ^ 2 ∣ (2 * y) ^ 2 := ⟨2 * (2 * x + 1), by linear_combination 2 * h⟩
      obtain ⟨k, hk⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hd
      have hk2 : k ^ 2 = 2 * (2 * x + 1) := by
        have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
        apply mul_left_cancel₀ hx2
        linear_combination (-(2 * y + x * k)) * hk + 2 * h
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · ring_nf at hk2
        generalize m ^ 2 = t at hk2
        omega
      · ring_nf at hk2
        generalize m ^ 2 = t at hk2
        omega
  · rintro ⟨rfl, rfl⟩
    ring

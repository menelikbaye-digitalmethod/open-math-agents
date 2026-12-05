import OMAStatements.S_mo_417267
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417267.main := by
  constructor
  · intro r x
    exact r.commutes x
  · intro K _ _ u d hd hu _ r pos a b
    have hn : algebraMap ℚ K d ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hd.ne'
    have hnu : u ≠ 0 := by
      intro h
      apply hn
      simpa [h] using hu
    have hs : r u * r u = u * u := by
      rw [← map_mul, hu, map_neg, r.commutes]
    have hor : r u = u ∨ r u = -u := by
      have h : (r u - u) * (r u + u) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have hr : r u = -u := by
      rcases hor with h | h
      · have hp := pos u hnu
        rw [h, hu, map_neg, Algebra.trace_algebraMap, nsmul_eq_mul] at hp
        have : (0 : ℚ) ≤ (Module.finrank ℚ K : ℚ) * d := by positivity
        linarith
      · exact h
    rw [map_add, map_mul, r.commutes, r.commutes, hr]
    ring

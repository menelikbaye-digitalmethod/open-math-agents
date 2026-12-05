import OMAStatements.S_mo_303182
import Mathlib

open OMA.S_mo_303182

theorem OMA.solution : type_of% @OMA.S_mo_303182.main := by
  constructor
  · let Q (i j : ℤ) : ℂ := if i = j then (i : ℂ)⁻¹ else 0
    refine ⟨Q, ?_, ?_⟩ <;> intro n <;> refine ⟨1, ?_⟩ <;> intro i j <;> by_cases hij : i = j
    all_goals try {simp [leftRem, rightRem, Q, delta, hij]}
    all_goals subst j
    all_goals by_cases hi : i = 0
    all_goals try {subst i; simp [leftRem, rightRem, Q, delta, wt, circ]}
    all_goals have hc : (i : ℂ) ≠ 0 := by exact_mod_cast hi
    all_goals simp [leftRem, rightRem, Q, delta, circ, hc]
  constructor
  · exact ⟨(1,-1), by norm_num, by norm_num⟩
  · rintro ⟨Q, hQ⟩
    obtain ⟨C, hC⟩ := hQ 1
    obtain ⟨k : ℕ, hk⟩ := exists_nat_gt C
    specialize hC ((k : ℤ), -(k : ℤ)) ((k : ℤ), -(k : ℤ))
    simp [wt₂, wt, leftRem, delta, tor, circ] at hC
    linarith [Nat.cast_nonneg (α := ℝ) k]

import OMAStatements.S_mo_418738
import Mathlib

open OMA.S_mo_418738

theorem OMA.solution : type_of% @OMA.S_mo_418738.main := by
  have hQ : LineClasses quadric (2, 2) ∅ = ∅ := by
    ext ⟨a,b⟩
    simp only [LineClasses, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, h', _⟩
    simp [quadric] at h'
    omega
  have hB : LineClasses blowup (3, -1) ∅ = {(0, 1)} := by
    ext ⟨a,b⟩
    simp only [LineClasses, Set.mem_setOf_eq, Set.mem_empty_iff_false, false_implies,
      implies_true, and_true, Set.mem_singleton_iff, Prod.mk.injEq]
    change a*a-b*b = -1 ∧ 3*a - (-1)*b = 1 ↔ a = 0 ∧ b = 1
    constructor
    · rintro ⟨h, h'⟩
      have he : b = 1 - 3*a := by omega
      rw [he] at h
      have hz : a * (4*a-3) = 0 := by nlinarith
      rcases mul_eq_zero.mp hz with ha | ha <;> omega
    · rintro ⟨rfl,rfl⟩
      norm_num
  rintro ⟨f, h₁, h₂⟩
  rw [hQ] at h₁
  rw [hB] at h₂
  norm_num [quadric, blowup] at h₁ h₂
  omega

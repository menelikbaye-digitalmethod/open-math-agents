import OMAStatements.S_mo_462627
import Mathlib
open OMA.S_mo_462627
private def s (a b : ℕ) : stableArrows (Multiplicative ℤ) :=
  ⟨(Equiv.swap a b).prodCongr (Equiv.refl _), by
    constructor
    · intros; rfl
    · refine ⟨max a b + 1, ?_⟩
      intro i hi g
      have h₁ : i ≠ a := by omega
      have h₂ : i ≠ b := by omega
      simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462627.main) := by
  intro H
  obtain ⟨e⟩ := H (Multiplicative ℤ)
  have h : s 0 1 * s 1 2 = s 1 2 * s 0 1 := e.injective (by simp [mul_comm])
  have k := congrArg (fun p : stableArrows (Multiplicative ℤ) => (p.val (0,1)).1) h
  change Equiv.swap 0 1 (Equiv.swap 1 2 (0:ℕ)) = Equiv.swap 1 2 (Equiv.swap 0 1 0) at k
  revert k
  decide

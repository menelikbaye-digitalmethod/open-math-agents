import Mathlib
/-! # Quotient of S¹ by dense subgroups
Source: https://mathoverflow.net/questions/331067

Density does not determine the isomorphism type, even for proper subgroups.
-/
namespace OMA.S_mo_331067
abbrev C := AddCircle (1 : ℝ)
theorem main : ∃ H K : AddSubgroup C, H ≠ ⊤ ∧ K ≠ ⊤ ∧ Dense (H : Set C) ∧ Dense (K : Set C) ∧ IsEmpty ((C ⧸ H) ≃+ (C ⧸ K)) := by sorry
end OMA.S_mo_331067

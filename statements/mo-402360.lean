import Mathlib

/-!
# Completeness of the automorphism group of free metabelian groups

Source: https://mathoverflow.net/questions/402360
Credit: @petepp2

Let `M_n = F_n / F_n''` be the free metabelian group of rank `n ≥ 2`. Is `Aut(M_n)` complete, i.e.
centreless with every automorphism inner? This is known for free groups, for many free nilpotent
groups, and for free solvable groups of derived length at least 3 (Dyer–Formanek).

`F_n''` is the second derived subgroup. We state the positive answer for all `n ≥ 2`.
-/

namespace OMA.S_mo_402360

/-- The free metabelian group of rank `n`. -/
abbrev FreeMetabelian (n : ℕ) := FreeGroup (Fin n) ⧸ derivedSeries (FreeGroup (Fin n)) 2

/-- MathOverflow 402360: `Aut(M_n)` is complete for `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    Subgroup.center (MulAut (FreeMetabelian n)) = ⊥ ∧
    ∀ Φ : MulAut (FreeMetabelian n) ≃* MulAut (FreeMetabelian n),
      ∃ ψ : MulAut (FreeMetabelian n), ∀ φ, Φ φ = ψ * φ * ψ⁻¹ := by
  sorry

end OMA.S_mo_402360

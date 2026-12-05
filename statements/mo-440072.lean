import Mathlib

/-!
# Matrices whose Kruskal rank equals their rank

Source: https://mathoverflow.net/questions/440072

The Kruskal rank is the largest number k for which every k columns are
independent. Having Kruskal rank equal to the ordinary rank is equivalent
to the absence of a nonzero kernel vector supported on at most rank columns.
-/

namespace OMA.S_mo_440072

open Matrix

noncomputable def columnSupport {m : ℕ} (x : Fin m → ℝ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j => x j ≠ 0

theorem main : ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ),
    (∀ s : Finset (Fin m), s.card = A.rank → LinearIndepOn ℝ A.col (s : Set (Fin m))) ↔
    ∀ x : Fin m → ℝ, A *ᵥ x = 0 → x ≠ 0 → A.rank < (columnSupport x).card := by
  sorry

end OMA.S_mo_440072

import Mathlib

/-!
# Simplicial approximation theorem for infinite simplicial complexes, with suitable hypotheses?

Source: https://mathoverflow.net/questions/503574
Credit: @marcusbuffett
-/

namespace OMA.S_mo_503574

open scoped BigOperators

noncomputable def dyadicVertex (n : ℕ) (j : ℤ) : ℝ := (j : ℝ) / (2 : ℝ)^n

def IsSimplicialRealization (n m : ℕ) (g : ℝ → ℝ) : Prop :=
  ∃ v : ℤ → Fin (2^m + 1),
    (∀ j, |((v (j + 1)).val : ℤ) - (v j).val| ≤ 1) ∧
    ∀ (j : ℤ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      g (dyadicVertex n j + t / (2 : ℝ)^n) =
        (1 - t) * dyadicVertex m (v j).val + t * dyadicVertex m (v (j + 1)).val

-- Counterexample to the proposed approximation theorem. The source complex
-- is the line with vertices ℤ and the target is a single unit edge. Both
-- are connected and uniformly locally finite. For these complexes the PL
-- metrics are the usual distances, and barycentric subdivision bisects edges.
theorem main :
    ∃ (f : ℝ → ℝ) (C ε : ℝ), Continuous f ∧ Set.MapsTo f Set.univ (Set.Icc 0 1) ∧
      0 < C ∧ 0 < ε ∧
      (∀ x y, dist (f x) (f y) ≤ C * (1 + dist x y)) ∧
      ∀ (n m : ℕ) (g : ℝ → ℝ), IsSimplicialRealization n m g →
        ¬ ∀ x, dist (f x) (g x) ≤ ε := by
  sorry

end OMA.S_mo_503574

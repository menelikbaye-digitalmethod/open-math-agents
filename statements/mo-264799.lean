import Mathlib

/-!
# Special orthogonal groups over spheres

Source: https://mathoverflow.net/questions/264799
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_264799

open scoped Matrix

noncomputable def orbitPoint (n : ℕ)
    (A : Matrix.specialOrthogonalGroup (Fin n) ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2
    ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ
      WithLp.ofLp (EuclideanSpace.single i (1 : ℝ)))

theorem main :
    ∀ n : ℕ, ∀ h : 2 ≤ n, (∃ k : ℕ, n = 2 ^ k) →
      ∃ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
          Matrix.specialOrthogonalGroup (Fin n) ℝ,
        Continuous s ∧
          let e : Fin n := ⟨0, by omega⟩
          ∀ x, orbitPoint n (s x) e = x := by
  sorry

end OMA.S_mo_264799


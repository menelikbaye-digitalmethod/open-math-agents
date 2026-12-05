import Mathlib

/-!
# OEIS A349295: Limiting fraction of ordered integer edge lengths that form a tetrahedron

Source: https://oeis.org/A349295

The first three lengths form a face. The final three are their
opposites in order. The source reports a Monte Carlo estimate of
the limiting fraction.
-/

namespace OMA.S_oeis_a349295

abbrev Point := EuclideanSpace ℝ (Fin 3)

def IsRealizable {n : ℕ} (length : Fin 6 → Fin n) : Prop :=
  ∃ v : Fin 4 → Point, AffineIndependent ℝ v ∧
    dist (v 0) (v 1) = (length 0).val + 1 ∧
    dist (v 0) (v 2) = (length 1).val + 1 ∧
    dist (v 1) (v 2) = (length 2).val + 1 ∧
    dist (v 2) (v 3) = (length 3).val + 1 ∧
    dist (v 1) (v 3) = (length 4).val + 1 ∧
    dist (v 0) (v 3) = (length 5).val + 1

noncomputable def proportion (n : ℕ) : ℝ :=
  (Nat.card {length : Fin 6 → Fin n // IsRealizable length} : ℝ) / (n : ℝ) ^ 6

theorem main :
    (∀ n : ℕ, 0 < n → proportion (n + 1) < proportion n) ∧
      ∃ c : ℝ, Filter.Tendsto proportion Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a349295

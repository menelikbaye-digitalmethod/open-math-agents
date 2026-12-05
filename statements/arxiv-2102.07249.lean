import Mathlib

/-!
# Effectual topological complexity of antipodal spheres

Source: https://arxiv.org/pdf/2102.07249#page=17 (Section 5)
Credit: @romechenko

The paper uses reduced sectional category. The value is the least
`r` for which `r + 1` open sets admit local sections of the fibration
that records a path's starting point and the antipodal orbit of its
endpoint. A local section is written as a continuous family of paths.
-/

namespace OMA.S_arxiv_2102_07249

open scoped unitInterval

abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The orbit relation for the antipodal involution on the sphere. -/
def antipodal (n : ℕ) : Setoid (Sphere n) where
  r x y := x.val = y.val ∨ x.val = -y.val
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    trans := by
      intro x y z hxy hyz
      rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr (hxy.trans hyz)
      · exact Or.inr (by rw [hxy, hyz])
      · exact Or.inl (by rw [hxy, hyz, neg_neg])
  }

abbrev Orbit (n : ℕ) := Quotient (antipodal n)

/-- The parameter space can be covered by `r + 1` open sets such that
each admits a continuous choice of paths with the prescribed endpoints. -/
def HasPlanner (n r : ℕ) : Prop :=
  ∃ U : Fin (r + 1) → Set (Sphere n × Orbit n),
    (∀ z : Sphere n × Orbit n, ∃ i, z ∈ U i) ∧
      ∀ i, IsOpen (U i) ∧
        ∃ H : (U i × I) → Sphere n, Continuous H ∧
          ∀ z : U i,
            H (z, 0) = z.val.1 ∧ Quotient.mk (antipodal n) (H (z, 1)) = z.val.2

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      IsLeast {r : ℕ | HasPlanner n r}
        (n + if n = 1 ∨ n = 3 ∨ n = 7 then 0 else 1) := by
  sorry

end OMA.S_arxiv_2102_07249

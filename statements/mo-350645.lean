import Mathlib

/-!
# A surjectivity criterion for complex polynomial maps

Source: https://mathoverflow.net/questions/350645

A sufficient condition is triangularity in the first q input coordinates:
each output is unchanged by modifying a later one of these coordinates, and
each one-variable slice in its own coordinate is nonconstant. Any input
coordinates beyond the first q may be held fixed while solving for a fiber.
-/

namespace OMA.S_mo_350645

theorem main :
    ∀ (p q : ℕ), 0 < q → ∀ (hle : q ≤ p)
      (f : Fin q → MvPolynomial (Fin p) ℂ),
      (∀ (i j : Fin q), i.val < j.val → ∀ (x : Fin p → ℂ) (z : ℂ),
        MvPolynomial.eval (Function.update x (j.castLE hle) z) (f i) =
          MvPolynomial.eval x (f i)) →
      (∀ (i : Fin q) (x : Fin p → ℂ),
        ∃ g : Polynomial ℂ, g.natDegree ≠ 0 ∧
          ∀ z, MvPolynomial.eval (Function.update x (i.castLE hle) z) (f i) = g.eval z) →
      Function.Surjective (fun (x : Fin p → ℂ) i => MvPolynomial.eval x (f i)) := by
  sorry

end OMA.S_mo_350645

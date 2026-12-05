import Mathlib

namespace OMA.S_mo_508026

abbrev LogShell := {z : ℂ × ℂ // Real.exp (2*z.1.re) + Real.exp (2*z.2.re) = 1}

abbrev Radius := Set.Ioo (0 : ℝ) 1
abbrev G := Radius × ℝ × ℝ

noncomputable def K (p q : ℝ) : Set G := {x |
  ((x.1 : ℝ) ^ p = (1 - (x.1 : ℝ)) ^ q) ∧
    ∃ j : ℤ, p * x.2.1 - q * x.2.2 = 2 * Real.pi * j}

theorem main : (∃ chart : LogShell ≃ₜ G, ∀ z : LogShell, ∀ p q : ℝ,
    Complex.exp ((p:ℂ)*z.val.1) = Complex.exp ((q:ℂ)*z.val.2) ↔ chart z ∈ K p q) ∧
    Nonempty (G ≃ₜ (ℝ × ℝ × ℝ)) ∧
    Nonempty (OnePoint G ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
    ∀ p q : ℝ, ConnectedSpace (OnePoint (K p q)) ∧
      (p = 0 ∧ q = 0 → K p q = Set.univ) ∧
      (p*q ≤ 0 → ¬ (p = 0 ∧ q = 0) → K p q = ∅) ∧
      (0 < p*q → ∃ r : Radius, ∀ x : G,
        x ∈ K p q ↔ x.1 = r ∧
          ∃ j : ℤ, p*x.2.1 - q*x.2.2 = 2*Real.pi*j) := by
  sorry

end OMA.S_mo_508026

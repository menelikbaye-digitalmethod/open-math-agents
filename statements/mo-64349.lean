import Mathlib

/-! Source: https://mathoverflow.net/questions/64349 -/

namespace OMA.S_mo_64349

abbrev Particles (X : Type) := List (X × ℝ)

def mass {X : Type} [DecidableEq X] (P : Particles X) (x : X) : ℝ :=
  (P.map fun p => if p.1 = x then p.2 else 0).sum

def matchParticles {X : Type} [DecidableEq X] (P Q : Particles X) : Particles X :=
  P.flatMap fun p => ((Q.filter fun q => decide (q.1 = p.1)).map fun q => (p.1, p.2 * q.2))

noncomputable def total {X : Type} (P : Particles X) : ℝ :=
  (P.map Prod.snd).sum

noncomputable def normalize {X : Type} (P : Particles X) : Particles X :=
  P.map fun p => (p.1, p.2 / total P)

/-- Only particles at matching locations contribute to the pointwise product.
The output preserves this formula even when inputs contain repeated locations.
It can be normalized to a probability mass function exactly when the
positive supports intersect. -/
theorem main : ∀ (X : Type) [DecidableEq X] (P Q : Particles X),
    (∀ p ∈ P, 0 ≤ p.2) → (∀ q ∈ Q, 0 ≤ q.2) →
    let R := matchParticles P Q
    (∀ x, mass R x = mass P x * mass Q x) ∧
    (0 < total R ↔ ∃ x, 0 < mass P x ∧ 0 < mass Q x) ∧
    (0 < total R → total (normalize R) = 1 ∧
      ∀ x, mass (normalize R) x = mass P x * mass Q x / total R) := by sorry

end OMA.S_mo_64349

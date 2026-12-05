import Mathlib

/-!
# Integral generators of the Mordell–Weil group

Y. Zhao asks whether sufficiently many integral points with positive
y-coordinate force a quasi-minimal short Weierstrass model to have an
integral generating set of size equal to its rank. The proposed threshold
is strictly more than 2^(r+1) points with positive y.

Source: https://mathoverflow.net/questions/96892
Formalization: @CBaquero
-/

namespace OMA.S_mo_96892

/-- The rational curve with affine equation y² = x³ + ax + b. -/
def curve (a b : ℤ) : WeierstrassCurve.Affine ℚ :=
  ⟨0, 0, 0, a, b⟩

/-- Both coordinates of the affine point are integers in this model. -/
def integralPoint (a b : ℤ) : (curve a b).Point → Prop
  | .zero => False
  | .some x y _ => (∃ m : ℤ, (m : ℚ) = x) ∧ ∃ n : ℤ, (n : ℚ) = y

/-- Does a torsion-free curve of rank r satisfying the stated minimality
and point-count hypotheses admit r integral generators over the rationals? -/
theorem main :
    ∀ (a b : ℤ) (r : ℕ), (curve a b).IsElliptic →
      (∀ p : ℕ, p.Prime → ¬ ((p : ℤ)^4 ∣ a ∧ (p : ℤ)^6 ∣ b)) →
      Nonempty ((curve a b).Point ≃+ (Fin r → ℤ)) →
      (∃ S : Finset (ℤ × ℤ), 2^(r+1) < S.card ∧
        ∀ P ∈ S, 0 < P.2 ∧ P.2^2 = P.1^3 + a*P.1 + b) →
      ∃ G : Fin r → (curve a b).Point, (∀ i, integralPoint a b (G i)) ∧
        AddSubgroup.closure (Set.range G) = ⊤ := by
  sorry

end OMA.S_mo_96892

import Mathlib

/-!
# Equidistribution on quadratic ellipsoids with congruence restrictions

Source: https://mathoverflow.net/questions/432134
Credit: @romechenko

Each coordinate has its own finite set of forbidden prime divisors.
The average is over the representations that satisfy those restrictions.
The reference probability on the unit ellipsoid is the radial projection
of normalized Lebesgue measure on the solid ellipsoid.
-/

namespace OMA.S_mo_432134

open MeasureTheory Filter

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Form (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

def integerValue {d : ℕ} (Q : Form d) (v : Fin d → ℤ) : ℤ :=
  ∑ i, ∑ j, Q i j * v i * v j

noncomputable def realValue {d : ℕ} (Q : Form d) (x : Space d) : ℝ :=
  ∑ i, ∑ j, (Q i j : ℝ) * x i * x j

def PositiveDefinite {d : ℕ} (Q : Form d) : Prop :=
  ∀ x : Space d, x ≠ 0 → 0 < realValue Q x

abbrev Shell {d : ℕ} (Q : Form d) (C : Fin d → Finset ℕ) (n : ℕ) :=
  {v : Fin d → ℤ // integerValue Q v = (n : ℤ) ∧
    ∀ i : Fin d, ∀ p ∈ C i, ¬ ((p : ℤ) ∣ v i)}

noncomputable def realVector {d : ℕ} (v : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 (fun i : Fin d => (v i : ℝ))

noncomputable def shellMean {d : ℕ} (Q : Form d) (C : Fin d → Finset ℕ)
    (n : ℕ) (f : Space d → ℝ) : ℝ :=
  (∑ᶠ v : Shell Q C n, f ((Real.sqrt n)⁻¹ • realVector v.val)) /
    (Nat.card (Shell Q C n) : ℝ)

noncomputable def angularMean {d : ℕ} (Q : Form d) (f : Space d → ℝ) : ℝ :=
  let B : Set (Space d) := {x | realValue Q x ≤ 1}
  (∫ x in B, f ((Real.sqrt (realValue Q x))⁻¹ • x)) / (volume B).toReal

/-- Do infinitely many shells satisfying the specified congruence
restrictions have the same limiting angular measure as the ellipsoid? -/
theorem main :
    ∀ (d : ℕ), 3 ≤ d → ∀ (Q : Form d) (C : Fin d → Finset ℕ),
      PositiveDefinite Q → (∀ i : Fin d, ∀ p ∈ C i, p.Prime) →
      ∃ n : ℕ → ℕ, StrictMono n ∧
        (∀ k : ℕ, 0 < n k ∧ Finite (Shell Q C (n k)) ∧ Nonempty (Shell Q C (n k))) ∧
        ∀ f : Space d → ℝ, Continuous f →
          Tendsto (fun k => shellMean Q C (n k) f) atTop (nhds (angularMean Q f)) := by
  sorry

end OMA.S_mo_432134

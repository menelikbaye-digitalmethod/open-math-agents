import Mathlib

/-!
# A polynomial variant of simultaneous separation modulo a prime

Source: https://mathoverflow.net/questions/377052

The two bars in the question are read as circular distance to zero modulo
`p`. The inner minimum ranges over distinct elements of `A p`; allowing
identical elements would make it identically zero. Elements of `A p` are
represented by their unique natural representatives in `{1, ..., p-1}`.

The displayed estimate in the source is a lower bound on a liminf. In
`PolynomialSeparationEstimate`, the phrase "every real `c` strictly below the
bound eventually works" spells out this liminf. At a prime, a minimum over
admissible polynomials is a universal quantifier, and a maximum over dilations
is an existential quantifier. The initial cutoff for `n` may depend on the
degree. Only the case of degree one is needed to decide the question; there
the identity polynomial is admissible at every prime.
-/

namespace OMA.S_mo_377052

/-- Circular distance modulo `p`, divided by the circumference. -/
noncomputable def gap (p : ℕ) (x : ℤ) : ℝ :=
  let y : ℝ := (x : ℝ) / (p : ℝ)
  |y - (round y : ℝ)|

/-- A polynomial of the specified degree, fixing zero and permuting residues. -/
def Admissible (p d : ℕ) (f : Polynomial ℤ) : Prop :=
  f.natDegree = d ∧ f.eval 0 = 0 ∧
    Function.Injective (fun x : ZMod p => f.eval₂ (Int.castRingHom (ZMod p)) x)

/-- Is there an improved denominator below two for every sufficiently large size? -/
def PolynomialSeparationEstimate : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ≤ n →
    ∃ b : ℝ, 0 < b ∧ b < 2 ∧ ∀ A : ℕ → Finset ℕ,
      ∀ c : ℝ, c < 1 / (b * (n : ℝ)) →
      ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → (A p).card = n →
        (∀ a ∈ A p, 0 < a ∧ a < p) →
        ∀ f : Polynomial ℤ, Admissible p d f →
          ∃ t : ℕ, t < p ∧ ∀ a ∈ A p, ∀ a' ∈ A p, a < a' →
            c ≤ gap p (f.eval ((t : ℤ) * a') - f.eval ((t : ℤ) * a))

theorem main : PolynomialSeparationEstimate := by
  sorry

end OMA.S_mo_377052

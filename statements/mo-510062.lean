import Mathlib

/-!
# When the set of initial forms is already an ideal

Source: https://mathoverflow.net/questions/510062
Credit: @marcusbuffett
-/

namespace OMA.S_mo_510062

open scoped BigOperators

open MvPolynomial

/-- A real additive valuation, written multiplicatively in the reverse order
(`v(a)` encodes the negative of the additive value of `a`). -/
abbrev Value := WithZero (Multiplicative ℝ)

noncomputable def rescale {K : Type*} [Field K] {n : ℕ} (W : Fin n → Kˣ) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => C (W i : K) * X i

/-- After the weight substitution, scale a nonzero polynomial by the chosen
lift of the inverse of its Gauss value and reduce coefficientwise. The lift
`c` is characterized by having all scaled coefficients integral and at
least one of them of value one. -/
def initialForms {K : Type*} [Field K] {n : ℕ} (v : Valuation K Value)
    (s : Value → K) (W : Fin n → Kˣ) (I : Ideal (MvPolynomial (Fin n) K)) :
    Set (MvPolynomial (Fin n) (IsLocalRing.ResidueField v.valuationSubring)) :=
  { p | p = 0 ∨
    ∃ (f : MvPolynomial (Fin n) K) (_ : f ∈ I) (c : K)
      (F : MvPolynomial (Fin n) v.valuationSubring),
        c = s (v c) ∧
        map v.valuationSubring.subtype F = C c * rescale W f ∧
        (∃ m, v ((coeff m F : v.valuationSubring) : K) = 1) ∧
        map (IsLocalRing.residue _) F = p }

theorem main : ∀ (K : Type*) [Field K] (n : ℕ)
    (v : Valuation K Value) (s : Value → K),
    s 1 = 1 →
    (∀ x : K, x ≠ 0 → v (s (v x)) = v x) →
    (∀ x y : K, x ≠ 0 → y ≠ 0 → s (v (x * y)) = s (v x) * s (v y)) →
    ∀ (W : Fin n → Kˣ), (∀ i, s (v (W i : K)) = (W i : K)) →
    ∀ (I : Ideal (MvPolynomial (Fin n) K)),
      (Ideal.span (initialForms v s W I) : Set _) = initialForms v s W I := by
  sorry

end OMA.S_mo_510062

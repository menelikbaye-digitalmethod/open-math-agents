import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2403_20111

abbrev Exponent (d : ℕ) := Fin d → ℤ

abbrev Laurent (d : ℕ) := AddMonoidAlgebra ℤ (Exponent d)

/-- The equivalent convolution criterion for atorality in Theorem 1.4. -/
def HasQuasiInverse {d : ℕ} (f : Laurent d) : Prop :=
  ∃ (g : Exponent d → ℝ) (h : Laurent d),
    Summable (fun a => |g a|) ∧ ¬ f ∣ h ∧
      ∀ a : Exponent d, (∑ b ∈ f.coeff.support, (f.coeff b : ℝ) * g (a - b)) = (h.coeff a : ℝ)

def InSupportWithBound {d : ℕ} (p : Laurent d) (S : Set (Exponent d)) (H : ℕ) : Prop :=
  (↑p.coeff.support : Set (Exponent d)) ⊆ S ∧ ∀ a : Exponent d, (p.coeff a).natAbs ≤ H

/-- Theorem 1.5, the gap theorem for integral Laurent polynomials. -/
theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ f : Laurent d, Irreducible f → HasQuasiInverse f →
      ∀ H : ℕ, 1 ≤ H → ∃ M : ℕ, 1 ≤ M ∧
        ∀ (S T : Set (Exponent d)), S.Nonempty → T.Nonempty →
          (∀ a ∈ S, ∀ b ∈ T, ∃ i : Fin d, M ≤ (a i - b i).natAbs) →
          ∀ (p q : Laurent d), InSupportWithBound p S H → InSupportWithBound q T H →
            f ∣ p + q → f ∣ p ∧ f ∣ q := by
  sorry

end OMA.S_arxiv_2403_20111

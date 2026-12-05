import Mathlib

/-!
# Local factors and the order in Beilinson–Bloch

Source: https://mathoverflow.net/questions/482705
Credit: @romechenko

The relevant cohomological weight is 2i - 1. Every paired Hodge
type therefore contributes a complex Gamma factor at a positive
integer at s = i. The archimedean product preserves the order at
that point. The same conclusion for bad finite places is conditional
on nonvanishing of their local denominators.
-/

open scoped BigOperators

namespace OMA.S_mo_482705

noncomputable def infinityFactor (types : Finset (ℕ × ℕ))
    (multiplicity : ℕ × ℕ → ℕ) (s : ℂ) : ℂ :=
  ∏ a ∈ types,
    (Complex.Gammaℂ (s - ((min a.1 a.2 : ℕ) : ℂ))) ^ multiplicity a

noncomputable def finiteFactor {m : ℕ} (norm : Fin m → ℕ)
    (denominator : Fin m → Polynomial ℂ) (s : ℂ) : ℂ :=
  ∏ j : Fin m, ((denominator j).eval
    (Complex.exp (-s * ((Real.log (norm j : ℝ)) : ℂ))))⁻¹

theorem main :
    ∀ (i : ℕ) (types : Finset (ℕ × ℕ)) (multiplicity : ℕ × ℕ → ℕ),
      0 < i → (∀ a ∈ types, a.1 + a.2 + 1 = 2 * i) →
      let arch := infinityFactor types multiplicity
      AnalyticAt ℂ arch (i : ℂ) ∧ arch (i : ℂ) ≠ 0 ∧
      (∀ F : ℂ → ℂ, MeromorphicAt F (i : ℂ) →
        meromorphicOrderAt (fun s => F s * arch s) (i : ℂ) =
          meromorphicOrderAt F (i : ℂ)) ∧
      (∀ (m : ℕ) (norm : Fin m → ℕ) (denominator : Fin m → Polynomial ℂ),
        (∀ j, 2 ≤ norm j) →
        (∀ j, (denominator j).eval
          (Complex.exp (-(i : ℂ) * ((Real.log (norm j : ℝ)) : ℂ))) ≠ 0) →
        let bad := finiteFactor norm denominator
        AnalyticAt ℂ bad (i : ℂ) ∧ bad (i : ℂ) ≠ 0 ∧
        ∀ F : ℂ → ℂ, MeromorphicAt F (i : ℂ) →
          meromorphicOrderAt (fun s => F s * bad s * arch s) (i : ℂ) =
            meromorphicOrderAt F (i : ℂ)) := by
  sorry

end OMA.S_mo_482705

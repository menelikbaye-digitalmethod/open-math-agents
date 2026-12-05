import Mathlib

/-!
# Approximate identity in the Fourier algebra of SL(3,ℤ)

Source: https://mathoverflow.net/questions/159374

The Fourier algebra of a discrete group consists of coefficients of its left regular
representation on complex ℓ². Its norm is the infimum of products of the norms of the two
coefficient vectors. The approximation condition uses a single multiplier for each finite
family of coefficients and tolerance, which is equivalent to existence of an approximate
identity net. There is no bound required on the norms of the multipliers.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_159374

/-- A coefficient of the left regular representation, linear in the first vector. -/
noncomputable def coefficient {G : Type} [Group G]
    (ξ η : lp (fun _ : G => ℂ) 2) (g : G) : ℂ :=
  ∑' x : G, ξ (g⁻¹ * x) * star (η x)

/-- A bound witnessed by a coefficient representation. -/
def coefficientBound {G : Type} [Group G] (a : G → ℂ) (ε : ℝ) : Prop :=
  ∃ ξ η : lp (fun _ : G => ℂ) 2, a = coefficient ξ η ∧ ‖ξ‖ * ‖η‖ < ε

abbrev SL3Z := Matrix.SpecialLinearGroup (Fin 3) ℤ

theorem main :
    ∀ (s : Finset (SL3Z → ℂ)),
      (∀ a ∈ s, ∃ ξ η : lp (fun _ : SL3Z => ℂ) 2, a = coefficient ξ η) →
      ∀ ε : ℝ, 0 < ε →
        ∃ ξ η : lp (fun _ : SL3Z => ℂ) 2,
          ∀ a ∈ s, coefficientBound (fun g => a g * coefficient ξ η g - a g) ε := by
  sorry

end OMA.S_mo_159374

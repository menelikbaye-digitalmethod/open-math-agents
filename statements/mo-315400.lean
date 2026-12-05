import Mathlib

namespace OMA.S_mo_315400

/-- How to determine the unramified character corresponding to an unramified Langlands parameter?
The split-torus lattice formulation: `v` is the valuation quotient onto the
cocharacter lattice, `s` evaluates cocharacters at a uniformizer, and `z` is
evaluation of characters of the dual torus at the Frobenius image.
Source: https://mathoverflow.net/questions/315400 -/
theorem main : ∀ (L T : Type*) [AddCommGroup L] [CommGroup T]
    (v : T →* Multiplicative L) (s : Multiplicative L →* T)
    (hvs : ∀ x, v (s x) = x) (z : Multiplicative L →* ℂˣ),
    ∃! μ : T →* ℂˣ,
      (∀ t, v t = 1 → μ t = 1) ∧ (∀ x, μ (s x) = z x) := by sorry

end OMA.S_mo_315400

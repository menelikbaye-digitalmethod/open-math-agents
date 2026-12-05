import Mathlib

/-!
# Do these limits of convolution powers exist?

Source: https://mathoverflow.net/questions/303786
Credit: @petepp2

Let `G` be a torsion-free group and `α ∈ ℂ[G]` with support of at least two elements. Put
`α*(g) = conj(α(g⁻¹))` and `β = α* α`. Assume `β(e) = 1` and `|β(g)| < 1` for all `g ≠ e`. Does
the limit `lim_{n → ∞} |βⁿ(g)| / |βⁿ(e)|` exist for every `g ≠ e`? We state the positive answer
(the limit is taken in `ℝ`).
-/

namespace OMA.S_mo_303786

open Filter Topology

/-- The involution `α*(g) = conj(α(g⁻¹))` on `ℂ[G]`. -/
noncomputable def adj {G : Type} [Group G] (α : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  MonoidAlgebra.ofCoeff
    (Finsupp.mapRange star (star_zero ℂ) (Finsupp.mapDomain (fun g : G => g⁻¹) α.coeff))

/-- MathOverflow 303786: the ratios `|βⁿ(g)| / |βⁿ(e)|` converge. -/
theorem main : ∀ (G : Type) [Group G], (∀ g : G, g ≠ 1 → orderOf g = 0) →
    ∀ α : MonoidAlgebra ℂ G, 2 ≤ α.coeff.support.card → (adj α * α).coeff 1 = 1 →
    (∀ g : G, g ≠ 1 → ‖(adj α * α).coeff g‖ < 1) →
    ∀ g : G, g ≠ 1 → ∃ L : ℝ,
      Tendsto (fun n : ℕ => ‖((adj α * α) ^ n).coeff g‖ / ‖((adj α * α) ^ n).coeff 1‖)
        atTop (𝓝 L) := by
  sorry

end OMA.S_mo_303786

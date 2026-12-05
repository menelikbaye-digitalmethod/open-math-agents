import Mathlib

/-!
# Almost metrically projective complex Banach spaces are isometric to ℓ¹(Γ)

Source: https://mathoverflow.net/questions/132609
Credit: Sudharsan Rajendiran

A Banach space `E` is almost metrically projective if for every Banach space `X`, every closed
subspace `Y` of `X`, every bounded operator `T : E → X/Y` and every `ε > 0`, there is a bounded
operator `S : E → X` with `q ∘ S = T` (where `q : X → X/Y` is the quotient map) and
`‖S‖ ≤ (1 + ε) ‖T‖`. Grothendieck (Canadian J. Math., 1955) proved that a real almost metrically
projective Banach space is isometrically isomorphic to `ℓ¹(Γ)` for some set `Γ`, and remarked
that there is little doubt that the result holds for complex scalars as well. The question asks
whether a proof for complex scalars has appeared. We state the complex version that Grothendieck
expected.

Conventions: Banach spaces over `ℂ` in `Type`; `ℓ¹(Γ)` is `lp (fun _ : Γ => ℂ) 1`; the quotient is
Mathlib's `X ⧸ Y` with the quotient norm, and `Y.mkQ` is the quotient map.
-/

namespace OMA.S_mo_132609

/-- `E` is almost metrically projective (complex scalars). -/
def AlmostMetricallyProjective (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (Y : Submodule ℂ X),
    IsClosed (Y : Set X) → ∀ T : E →L[ℂ] X ⧸ Y, ∀ ε : ℝ, 0 < ε →
      ∃ S : E →L[ℂ] X, (∀ e : E, Y.mkQ (S e) = T e) ∧ ‖S‖ ≤ (1 + ε) * ‖T‖

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
      AlmostMetricallyProjective E → ∃ Γ : Type, Nonempty (E ≃ₗᵢ[ℂ] lp (fun _ : Γ => ℂ) 1) := by
  sorry

end OMA.S_mo_132609

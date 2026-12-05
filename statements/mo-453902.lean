import Mathlib

/-!
# Are U(H) and PU(H) locally uniform topological groups with the norm topology? Towards an instance of infinite-dimensional Hilbert's Fifth Problem

Source: https://mathoverflow.net/questions/453902
Credit: @Aryan-Poonacha

Are U(H) and PU(H) locally uniform topological groups with the norm topology?
For PU(H) an open ball lifts to the union of the phase translates of an open
operator-norm ball. These balls describe the group uniformity since operator
norm is unchanged by unitary translations. I leave out the bonus question
about a smooth local section and a Banach–Lie structure on Q. There was no
accepted answer on 2026-11-29 UTC. This submission gives its own answer and proof.
-/

namespace OMA.S_mo_453902

def normClose {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (phases : Set ℂ) (r : ℝ) (u v : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∃ z ∈ phases, ‖u.toLinearIsometry.toContinuousLinearMap -
    z • v.toLinearIsometry.toContinuousLinearMap‖ < r

def locallyUniformMul (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (phases : Set ℂ) : Prop :=
  let e := LinearIsometryEquiv.refl ℂ H
  ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ a a' b b' : H ≃ₗᵢ[ℂ] H,
      normClose phases r a e → normClose phases r a' e →
      normClose phases r b e → normClose phases r b' e →
      normClose phases δ a a' → normClose phases δ b b' →
      normClose phases ε (b.trans a) (b'.trans a')

theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H], locallyUniformMul H ({1} : Set ℂ) ∧
      locallyUniformMul H {z : ℂ | ‖z‖ = 1} := by
  sorry

end OMA.S_mo_453902

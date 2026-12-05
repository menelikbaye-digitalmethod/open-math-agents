import Mathlib

/-!
# A colon-ideal inclusion in `k[x, y, z]`

Source: https://mathoverflow.net/questions/322503
Credit: @petepp2

Let `S = k[x, y, z]`, `𝔪 = (x, y, z)` and `J, K ⊆ 𝔪` proper homogeneous ideals. Is it always true
that `[JK : (x)] · [JK : (y, z)] ⊆ JK`? It holds for monomial ideals and when `K ⊆ 𝔪²` is
integrally closed; the question is related to whether products of ideals are Golod (Dao–De
Stefani, Question 4.6). The poser guesses it is true in characteristic `0`.

We state the poser's guess: the inclusion holds for every field of characteristic `0`. An ideal is
homogeneous if it contains all homogeneous components of its elements; the colon ideal
`[I : (f₁, …, fᵣ)]` is Mathlib's `I.colon {f₁, …, fᵣ}`.
-/

namespace OMA.S_mo_322503

open MvPolynomial

/-- The ideal `I` of `k[x, y, z]` is homogeneous. -/
def IsHomog {k : Type} [Field k] (I : Ideal (MvPolynomial (Fin 3) k)) : Prop :=
  ∀ f ∈ I, ∀ d : ℕ, homogeneousComponent d f ∈ I

/-- MathOverflow 322503 (characteristic `0`): `[JK : (x)][JK : (y, z)] ⊆ JK` for homogeneous
`J, K ⊆ (x, y, z)` in `k[x, y, z]`. -/
theorem main : ∀ (k : Type) [Field k] [CharZero k] (J K : Ideal (MvPolynomial (Fin 3) k)),
    IsHomog J → IsHomog K →
    J ≤ Ideal.span {X 0, X 1, X 2} → K ≤ Ideal.span {X 0, X 1, X 2} →
    (J * K).colon {(X 0 : MvPolynomial (Fin 3) k)} *
      (J * K).colon {(X 1 : MvPolynomial (Fin 3) k), X 2} ≤ J * K := by
  sorry

end OMA.S_mo_322503

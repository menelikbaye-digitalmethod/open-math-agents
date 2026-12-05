import Mathlib

/-!
# Projective tensor square of the bidisk algebra

Source: https://mathoverflow.net/questions/258717

Question: let `A(𝔻)` be the disc algebra and `ι : A(𝔻) → C(𝕋)` its standard isometric embedding.
By Bourgain's version of Grothendieck's theorem for `A(𝔻)`, the map
`ι ⊗ ι : A(𝔻) ⊗̂ A(𝔻) → C(𝕋) ⊗̂ C(𝕋)` between projective tensor products has closed range, although
`A(𝔻)` is not complemented in `C(𝕋)`. For the polydisc and ball algebras in `n ≥ 2` variables it
was unknown whether the corresponding map into `C(K) ⊗̂ C(K)` has closed range, and the question
asks whether this is known by now to fail. `main` states that the analogue of Bourgain's result
holds for the bidisk algebra `A(𝔻²)` embedded in `C(𝕋²)`.

Conventions:
* `𝕋²` is `UnitAddCircle × UnitAddCircle`, the distinguished boundary of the bidisk. Through
  boundary values, `A(𝔻²)` is the closure in `C(𝕋², ℂ)` (supremum norm) of the polynomials in
  `z₁ = e^{2πis}` and `z₂ = e^{2πit}`, i.e. of the span of the functions
  `(s, t) ↦ e^{2πi(js + kt)}` with `j, k ≥ 0`; by the maximum principle this embedding of
  `A(𝔻²)` is isometric.
* `X ⊗̂ X` is the completion of the algebraic tensor product `X ⊗ X` (written `⨂[ℂ] _ : Fin 2, X`)
  for the projective norm, which is the norm Mathlib puts on it. The completed map `ι ⊗ ι` has
  closed range exactly when `‖u‖ ≤ C ‖(ι ⊗ ι) u‖` for some constant `C` and every `u` in the
  algebraic tensor product `A(𝔻²) ⊗ A(𝔻²)`: this inequality extends to the completion by density,
  and conversely the completed map is injective because `A(𝔻²)` has the approximation property.
  This inequality is what `main` states: `ι ⊗ ι` is `PiTensorProduct.mapLIncl` for the inclusion of
  `A(𝔻²)` in `C(𝕋², ℂ)`, and `u` ranges over its domain `⨂[ℂ] _ : Fin 2, A(𝔻²)`.
* The ball algebra and the polydisc algebras in more than two variables are not covered, nor is
  the second question (other uniform algebras for which the analogous result holds).
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_258717

open scoped TensorProduct

/-- The function `(s, t) ↦ e^{2πi(js + kt)}` on `𝕋²`, the boundary values of `z₁ʲ z₂ᵏ`. -/
noncomputable def monomial (p : ℕ × ℕ) : C(UnitAddCircle × UnitAddCircle, ℂ) :=
  (fourier (p.1 : ℤ)).comp ContinuousMap.fst * (fourier (p.2 : ℤ)).comp ContinuousMap.snd

/-- The bidisk algebra `A(𝔻²)`, as the closed subspace of `C(𝕋², ℂ)` spanned by the monomials. -/
noncomputable def bidiskAlgebra : Submodule ℂ C(UnitAddCircle × UnitAddCircle, ℂ) :=
  (Submodule.span ℂ (Set.range monomial)).topologicalClosure

theorem main :
    ∃ C : ℝ, ∀ u, ‖u‖ ≤ C * ‖PiTensorProduct.mapLIncl (fun _ : Fin 2 => bidiskAlgebra) u‖ := by
  sorry

end OMA.S_mo_258717

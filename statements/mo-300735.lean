import Mathlib

/-!
# Is this property an isomorphic characterization of ℓ₁(Γ)?

Source: https://mathoverflow.net/questions/300735 (M.González, CC BY-SA 4.0).
Credit: @jeremyfo

The source: let `Γ` be an infinite set. Every separable subspace `M` of `ℓ₁(Γ)` is contained
in an isometric copy of `ℓ₁` which is `1`-complemented in `ℓ₁(Γ)`. Question: suppose that `E`
is an infinite dimensional Banach space such that, for every `ε > 0`, each separable subspace
`M` of `E` is contained in a `(1+ε)`-isometric copy of `ℓ₁` in `E` which is
`(1+ε)`-complemented in `E`. Is `E` isomorphic to `ℓ₁(Γ)` for some `Γ`?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Banach spaces are over the real numbers.
* A `(1+ε)`-isometric copy of `ℓ₁` in `E` is a subspace `F` of `E` with a linear isomorphism
  `T : ℓ₁ → F` such that `‖T‖ · ‖T⁻¹‖ ≤ 1 + ε`. It is `(1+ε)`-complemented when there is a
  bounded linear projection of `E` onto `F` of norm at most `1 + ε`. Since the hypothesis is
  required for every `ε > 0`, other common normalisations of "`(1+ε)`-isometric" give the
  same hypothesis.
* Isomorphic means linearly homeomorphic (Mathlib's `≃L[ℝ]`). The index set `Γ` is taken in
  the universe of `E`; this loses nothing, as `Γ` can be taken of cardinality at most that
  of `E`.

Status, from the comments under the source (not part of the statement): a comment by Bill
Johnson says yes: `E` is an `L₁`-space with constant `1+ε` for all `ε > 0`, hence
isometrically isomorphic to `L₁(μ)` for some measure `μ`, and `μ` must be purely atomic
because the hypothesis implies that `E` has the Schur property. No answer was posted.

Not stated here: the variant asked in the comments with `1+ε` replaced by a fixed constant.
-/

namespace OMA.S_mo_300735

universe u

theorem main :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      ¬ FiniteDimensional ℝ E →
      (∀ ε : ℝ, 0 < ε → ∀ M : Submodule ℝ E, TopologicalSpace.IsSeparable (M : Set E) →
        ∃ F : Submodule ℝ E, M ≤ F ∧
          (∃ T : lp (fun _ : ℕ => ℝ) 1 ≃L[ℝ] F,
            ‖(T : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] F)‖ *
              ‖(T.symm : F →L[ℝ] lp (fun _ : ℕ => ℝ) 1)‖ ≤ 1 + ε) ∧
          (∃ P : E →L[ℝ] E, ‖P‖ ≤ 1 + ε ∧ (∀ x, P x ∈ F) ∧ ∀ x ∈ F, P x = x)) →
      ∃ Γ : Type u, Nonempty (E ≃L[ℝ] lp (fun _ : Γ => ℝ) 1) := by
  sorry

end OMA.S_mo_300735

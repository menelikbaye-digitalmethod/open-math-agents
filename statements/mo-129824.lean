import Mathlib

/-!
# Compatibility of connecting homomorphisms for Tor/Ext

Source: https://mathoverflow.net/questions/129824

Question (quoted): "Let $R$ be a commutative ring, and let $0 \to M' \to M \to M'' \to 0$ and
$0 \to N' \to N \to N'' \to 0$ be short exact sequences of $R$-modules. Then using the connecting
homomorphisms from the long exact sequences, we can build the following diagram:
$\operatorname{Tor}^R_i(M'',N'') \to \operatorname{Tor}^R_{i-1}(M',N'')$,
$\operatorname{Tor}^R_i(M'',N'') \to \operatorname{Tor}^R_{i-1}(M'',N')$,
$\operatorname{Tor}^R_{i-1}(M',N'') \to \operatorname{Tor}^R_{i-2}(M',N')$,
$\operatorname{Tor}^R_{i-1}(M'',N') \to \operatorname{Tor}^R_{i-2}(M',N')$.
Is this diagram commutative? A similar question can be asked about the Ext functor.
I think the answer might depend on the definitions used [...]"

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Model and reading choices:
* The asker says the Ext version is "a similar question", and the only MO answer addresses Ext,
  so the Ext version is modelled. The Tor square is NOT formalized (Mathlib has no
  two-variable connecting-map API for Tor).
* `Ext` is Mathlib's `CategoryTheory.Abelian.Ext` in `ModuleCat.{u} R`, `R : Type u`
  commutative, via the instance `HasExt.{u} (ModuleCat.{u} R)` (from `Small.{u} R`).
* `S : M' → M → M''` and `T : N' → N → N''` are short exact. The connecting maps are exactly
  the ones in Mathlib's long exact sequences: the contravariant one (in the first variable)
  is `hS.extClass.precomp Y h : Ext M' Y n₀ → Ext M'' Y n₁` (`Ext.contravariantSequence`),
  the covariant one (in the second variable) is
  `hT.extClass.postcomp X h : Ext X N'' n₀ → Ext X N' n₁` (`Ext.covariantSequence`).
* The square: starting from `x : Ext M' N'' n₀`, going first along the contravariant
  connecting map and then along the covariant one equals going first along the covariant
  one and then along the contravariant one; both land in `Ext M'' N' n₂` (`n₂ = n₀ + 2`).
  The degree bookkeeping is carried by the hypotheses `h₁ h₂ h₁' h₂'`.
* This uses Mathlib's connecting maps (Yoneda-product convention, no extra signs), which match
  the splice description in the MO answer. As the asker notes, the answer depends on
  conventions: with other sign conventions (e.g. from a double complex) one may get
  anticommutation instead.
-/

namespace OMA.S_mo_129824

open CategoryTheory Abelian

universe u

/-- The Ext analogue of the asker's square of connecting homomorphisms commutes:
`δ_T ∘ δ_S = δ_S ∘ δ_T` on `Ext M' N'' n₀`. -/
theorem main : ∀ {R : Type u} [CommRing R]
    {S T : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (hT : T.ShortExact)
    (n₀ n₁ n₁' n₂ : ℕ) (h₁ : 1 + n₀ = n₁) (h₂ : n₁ + 1 = n₂)
    (h₁' : n₀ + 1 = n₁') (h₂' : 1 + n₁' = n₂)
    (x : Ext.{u} S.X₁ T.X₃ n₀),
    hT.extClass.postcomp S.X₃ h₂ (hS.extClass.precomp T.X₃ h₁ x) =
      hS.extClass.precomp T.X₁ h₂' (hT.extClass.postcomp S.X₁ h₁' x) := by
  sorry

end OMA.S_mo_129824

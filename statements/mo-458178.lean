import Mathlib

namespace OMA.S_mo_458178

universe u v w x ℓ

/-- A pair of ordered, cumulative Tarski universes, each equipped with top and bottom. -/
structure OrderedTarskiPair (Level : Type ℓ) (lt : Level → Level → Prop) where
  /-- The two code types. -/
  C₀ : Type u
  C₁ : Type v
  /-- Decoding functions for the two Tarski universes. -/
  El₀ : C₀ → Type w
  El₁ : C₁ → Type x
  /-- The universe levels and their strict ordering. -/
  level₀ : Level
  level₁ : Level
  levels_ordered : lt level₀ level₁
  /-- Code inclusion and the induced ordering between the code universes. -/
  liftCode : C₀ → C₁
  codeLt : C₀ → C₁ → Prop
  lift_is_ordered : ∀ c, codeLt c (liftCode c)
  /-- Cumulativity along the inclusion of code universes. -/
  cumulative : ∀ c, El₀ c → El₁ (liftCode c)
  /-- Codes for top and bottom in each universe. -/
  topCode₀ : C₀
  botCode₀ : C₀
  topCode₁ : C₁
  botCode₁ : C₁
  /-- Top introduction and bottom elimination in each decoded universe. -/
  topIntro₀ : El₀ topCode₀
  topIntro₁ : El₁ topCode₁
  botElim₀ : El₀ botCode₀ → False
  botElim₁ : El₁ botCode₁ → False

/--
Title: Relation of top and bottom types given multiple universes
Source: https://mathoverflow.net/questions/458178

In an ordered cumulative pair of Tarski universes, the proposed identification
of the decoded lower-universe top with the decoded higher-universe bottom is
impossible, even up to equivalence.  The statement keeps universe codes and
 their decoding families distinct: `topCode₀` and `botCode₁` are codes, while
`El₀ topCode₀` and `El₁ botCode₁` are decoded types.  The hierarchy and its
cumulativity are included explicitly, although the contradiction only needs the
introduction rule for top and the elimination rule for bottom.
-/
theorem main :
    ∀ {Level : Type ℓ} {lt : Level → Level → Prop}
      (U : OrderedTarskiPair Level lt),
      ¬ Nonempty (U.El₀ U.topCode₀ ≃ U.El₁ U.botCode₁) := by
  sorry

end OMA.S_mo_458178

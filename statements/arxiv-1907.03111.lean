import Mathlib

/-!
# Everywhere and eventual dominating numbers

Jörg Brendle, *The higher Cichoń diagram in the degenerate case*, Proposition 12, Section 4.
https://arxiv.org/abs/1907.03111

On functions from the initial ordinal of λ to that of κ, the least size of an everywhere
dominating family equals the least size of an eventually dominating family. When the
cofinality of λ is at least κ, domination outside fewer than κ coordinates gives the
same cardinal as well.
-/

namespace OMA.S_arxiv_1907_03111

open Cardinal Set
open scoped Cardinal

universe u

abbrev Idx (c : Cardinal.{u}) := c.ord.ToType
abbrev Maps (κ lam : Cardinal.{u}) := Idx lam → Idx κ

def tailLE {κ lam : Cardinal.{u}} (f g : Maps κ lam) : Prop :=
  ∃ b, ∀ a, b ≤ a → f a ≤ g a

def smallLE {κ lam : Cardinal.{u}} (f g : Maps κ lam) : Prop :=
  #{a | g a < f a} < κ

noncomputable def dominatingNumber {κ lam : Cardinal.{u}}
    (r : Maps κ lam → Maps κ lam → Prop) : Cardinal.{u} :=
  sInf {c | ∃ F : Set (Maps κ lam), #F = c ∧ ∀ f, ∃ g ∈ F, r f g}

theorem main : ∀ (κ lam : Cardinal.{u}), κ.IsRegular → κ ≤ lam →
    dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) = dominatingNumber (tailLE (κ := κ) (lam := lam)) ∧
      (κ ≤ lam.ord.cof → dominatingNumber (smallLE (κ := κ) (lam := lam)) =
        dominatingNumber (tailLE (κ := κ) (lam := lam))) := by
  sorry

end OMA.S_arxiv_1907_03111

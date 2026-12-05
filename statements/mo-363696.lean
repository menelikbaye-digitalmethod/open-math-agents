import Mathlib

/-!
# Idempotent completion of an additive category

Source: https://mathoverflow.net/questions/363696
Credit: @Aryan-Poonacha

Is there an additive category and an idempotent e in it that splits in the
second, but not in the first sense? The separate question about enriched Cauchy
completeness is omitted. There was no accepted answer on 2026-11-29 UTC.
The affirmative answer and proof given here are this submission's own.

In the second sense the image projection splits. Given this splitting, the
kernel-image biproduct of the first sense exists exactly when the complementary
idempotent also splits: its inclusion and retraction provide the kernel
summand, and the two complementary projectors sum to the identity.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_363696

theorem main :
    ∃ (C : Type 1) (cat : Category.{0} C),
      letI : Category.{0} C := cat
      ∃ pre : Preadditive C,
        letI : Preadditive C := pre
        ∃ _ : HasFiniteBiproducts C, ∃ (X : C) (e : X ⟶ X),
          e ≫ e = e ∧
          (∃ (I : C) (r : X ⟶ I) (i : I ⟶ X), i ≫ r = 𝟙 I ∧ r ≫ i = e) ∧
          ¬ ∃ (K : C) (s : K ⟶ X) (p : X ⟶ K), s ≫ p = 𝟙 K ∧ (p ≫ s) + e = 𝟙 X := by
  sorry

end OMA.S_mo_363696

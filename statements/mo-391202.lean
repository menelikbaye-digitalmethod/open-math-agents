import Mathlib

/-!
# mo-391202: a finitely presented group with exactly two conjugacy classes

Source: https://mathoverflow.net/questions/391202

Question (MathOverflow): is there a **finitely presented** group with **exactly two
conjugacy classes**, other than `C₂`?

Background (why this is still open).
* A **finite** group with exactly two conjugacy classes is `C₂`: the identity is one class,
  the other class has `n - 1` elements, so `n - 1 ∣ n` by orbit-stabiliser, and
  `n = (n - 1) + 1` forces `n - 1 ∣ 1`, hence `n = 2`.  So a positive answer must be an
  **infinite** group, and excluding `C₂` is the same as excluding the finite case.
* Shpilrain's problem list contains two related questions:
  - **(FP19)** asks whether an **infinite finitely presented** group with finitely many
    conjugacy classes exists;
  - **(FP20)** asks whether a **finitely generated** group other than `C₂` with exactly two
    conjugacy classes exists.  This one was answered affirmatively by Osin
    (arXiv:math/0411039; preprint 2004, published 2010).
* Osin's construction settles the *finitely generated* version; it does not settle the
  *finitely presented* version asked here.  So the combination in the question — finitely
  presented **and** exactly two conjugacy classes — is not settled by that result.

Formalization notes.
* `C₂` is the **additive** group `ZMod 2`; its multiplicative structure is not a group.
  The exclusion below is therefore `¬ Nonempty (G ≃* Multiplicative (ZMod 2))`:
  `Multiplicative` turns the additive group `ZMod 2` into the multiplicative group `C₂`.
  Writing `G ≃* ZMod 2` instead would be wrong at the level of meaning: `ZMod 2` carries a
  ring multiplication under which `0` has no inverse, so the condition would speak about a
  monoid that is not isomorphic to any group (trivial groups included), and would hold for
  **every group** — failing to exclude `C₂` at all.  (This is checkable:
  `¬ Nonempty (G ≃* ZMod 2)` is provable for every `G` equipped with a `Group G` instance,
  without any additional hypotheses.  The group structure is essential to that statement:
  over a bare `Mul`, taking `G := ZMod 2` makes `MulEquiv.refl (ZMod 2)` a witness, so the
  negation fails.  This distinction is essential for correctly formalizing the exclusion of
  `C₂`.)
* "Exactly two conjugacy classes" is stated via two non-conjugate representatives covering
  `G`.  This avoids requiring a `Fintype` instance on `ConjClasses G`.
* For groups, Mathlib's `IsConj a b` is equivalent to `∃ g, g * a * g⁻¹ = b` via
  `isConj_iff`.  (`IsConj` itself is stated for a general monoid, using units.)
-/

namespace OMA.S_mo_391202

/-- "Exactly two conjugacy classes": two non-conjugate representatives covering `G`. -/
def TwoConjClasses (G : Type*) [Group G] : Prop :=
  ∃ a b : G, ¬ IsConj a b ∧ ∀ x : G, IsConj x a ∨ IsConj x b

/-- Is there a finitely presented group with exactly two conjugacy classes, other than `C₂`? -/
theorem main :
    ∃ (G : Type) (_ : Group G),
      Group.IsFinitelyPresented G ∧ TwoConjClasses G ∧
        ¬ Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  sorry

end OMA.S_mo_391202
import Mathlib.Order.Basic

/-!
# Intuitionistic countermodels in which `u ≤ v ⟹ M_u ≤ M_v`

Source: https://mathoverflow.net/questions/479648
Credit: @yhay81

The question reformulates a theorem of Fitting as: an intuitionistically unprovable formula
without universal quantifiers has a Kripke countermodel in which `u ≤ v` implies that `M_u` is
a substructure of `M_v`. A comment (by Emil Jeřábek) shows the reformulation is wrong: in the
usual Kripke semantics, the models with `u ≤ v ⟹ M_u ⊆ M_v` (substructure) are exactly those
that satisfy the law of excluded middle for atomic formulas, so `P(c) ∨ ¬P(c)` is unprovable but
valid in all such models.

This is stated here for a single atomic sentence `p` (such as `P(c)`), in Kripke semantics over
a preordered set `W` of worlds with a monotone valuation `V` (`V w` means `w ⊩ p`), where
`w ⊩ p ∨ ¬p` means `V w ∨ ∀ v ≥ w, ¬ V v`:

* the substructure condition for `p` (for `u ≤ v`, `p` holds at `v` only if it holds at `u`,
  i.e. `V u ↔ V v`) holds exactly when `p ∨ ¬p` is forced at every world;
* there is a Kripke model (two worlds) in which `p ∨ ¬p` is not forced, so by soundness of Kripke
  semantics `p ∨ ¬p` is not intuitionistically provable (soundness itself is not formalized).

Not stated here: first-order Kripke models with growing domains, Fitting's theorem, and the
constant-domain version suggested in another comment.
-/

namespace OMA.S_mo_479648

/-- Kripke semantics for one atom: substructure models are exactly the models of `p ∨ ¬p`, and
some Kripke model refutes `p ∨ ¬p`. -/
theorem main :
    (∀ (W : Type) [Preorder W] (V : W → Prop), (∀ u v, u ≤ v → V u → V v) →
      ((∀ u v, u ≤ v → (V u ↔ V v)) ↔ ∀ w, V w ∨ ∀ v, w ≤ v → ¬ V v)) ∧
    ∃ (W : Type) (_ : Preorder W) (V : W → Prop), (∀ u v, u ≤ v → V u → V v) ∧
      ∃ w, ¬ (V w ∨ ∀ v, w ≤ v → ¬ V v) := by
  sorry

end OMA.S_mo_479648

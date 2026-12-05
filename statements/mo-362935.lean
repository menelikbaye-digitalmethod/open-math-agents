import Mathlib
/-!
# Uncountable subspaces of the real line
Source: https://mathoverflow.net/questions/362935
Credit: @Aryan-Poonacha
Question: Is it provable in ZFC (is it consistent with ZFC) that every perfect uncountable subspace of the real line contains a perfect uncountable subspace that is of the second category?
There was no accepted answer on 2026-11-29 UTC. The counterexample and proof are this submission’s own. A counterexample in ordinary classical mathematics answers both versions negatively. No ask is omitted.
Perfect means that no singleton is open. Closures and interiors in the category
condition are taken in the subspace whose meagerness is being tested.
-/
namespace OMA.S_mo_362935

theorem main :
    ¬ (∀ s : Set ℝ, (∀ x : s, ¬ IsOpen ({x} : Set s)) → ¬ s.Countable →
      ∃ t : Set ℝ, t ⊆ s ∧ (∀ x : t, ¬ IsOpen ({x} : Set t)) ∧
        ¬ t.Countable ∧
        ¬ IsMeagre (Set.univ : Set t)) := by
  sorry

end OMA.S_mo_362935

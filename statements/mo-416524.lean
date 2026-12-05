import Mathlib

/-!
# Commuting probabilities for a conjugacy class of a finite simple group $G$ which generates $G$

Source: https://mathoverflow.net/questions/416524 (stupid_question_bot, 19 February 2022)
Credit: @sobrien032

Question (MathOverflow 416524). “Is there anything reasonable that can be said about this
commuting probability? (possibly in terms of $G,C$) Presumably it's no greater than
$\frac{1}{12}$ (the largest commuting probability of finite simple groups)?”

`main` states the conjectured universal upper bound of one twelfth.

Conventions:
* `G` is a finite group, with simplicity and noncommutativity expressed separately by
  `IsSimpleGroup G` and `¬ IsMulCommutative G`.
* `C` is a finset whose underlying set is `conjugatesOf g` for some `g : G`. Conjugation
  is internal to `G`. The subgroup closure of that set is required to be all of `G`.
* `commutingProbability` counts the ordered pairs in `C.product C` satisfying
  `c * d = d * c`, including the diagonal, and divides the count by `C.card ^ 2` in
  the rationals. The conjugacy-class hypothesis ensures that the denominator is positive.
* The opening request for anything reasonable does not specify a separate proposition.
  The parenthesis about the whole-group commuting probability motivates the bound.
-/

namespace OMA.S_mo_416524

open Classical in
/-- The proportion of ordered pairs in `C × C` that commute. -/
noncomputable def commutingProbability {G : Type*} [Group G] (C : Finset G) : ℚ :=
  (((C.product C).filter fun p => p.1 * p.2 = p.2 * p.1).card : ℚ) / (C.card : ℚ) ^ 2

/-- Every generating conjugacy class of a nonabelian finite simple group
has commuting probability at most one twelfth. -/
theorem main : ∀ (G : Type*) [Group G] [Finite G],
    IsSimpleGroup G → ¬ IsMulCommutative G →
    ∀ C : Finset G, (∃ g : G, (C : Set G) = conjugatesOf g) →
      Subgroup.closure (C : Set G) = ⊤ → commutingProbability C ≤ 1 / 12 := by
  sorry

end OMA.S_mo_416524

import Mathlib

/-!
# Is κ → [κ]²₃ the same as κ → [κ]²₂ for inaccessible κ

Source: https://mathoverflow.net/questions/461637
Credit: @leonidasbuechler

The question: the principle `κ → [κ]²_α` says that for every colouring `c : [κ]² → α` there is
`H ⊆ κ` of size `κ` with `|c''[H]²| < α`. If `κ` is inaccessible, does `κ → [κ]²₃` imply that
`κ` is weakly compact? (A comment on the question points to Question 8.1.14 in Todorcevic,
Walks on Countable Ordinals and their Characteristics.)

This file states the affirmative answer.

Conventions:
* A cardinal `κ` is represented by any type `α` with `#α = κ`; `[α]²` is the type of
  two-element subsets of `α`.
* For `α = 3` colours, `|c''[H]²| < 3` means that some colour is not taken by `c` on `[H]²`.
* Weakly compact is taken in its standard partition form: `κ` is uncountable and
  `κ → (κ)²₂`, i.e. every 2-colouring of `[κ]²` has a homogeneous set of size `κ`
  (for an inaccessible `κ` this is equivalent to the tree property).
-/

namespace OMA.S_mo_461637

open Cardinal

universe u

/-- The two-element subsets of `α`. -/
abbrev Pairs (α : Type u) := {s : Finset α // s.card = 2}

/-- `κ → [κ]²₃` for `κ = #α`: every colouring of `[α]²` with 3 colours omits some colour on
`[H]²` for some `H ⊆ α` of full size. -/
def SquareBracketThree (α : Type u) : Prop :=
  ∀ c : Pairs α → Fin 3, ∃ H : Set α, #H = #α ∧
    ∃ i : Fin 3, ∀ p : Pairs α, (↑p.1 : Set α) ⊆ H → c p ≠ i

/-- `κ → (κ)²₂` for `κ = #α`: every 2-colouring of `[α]²` is constant on `[H]²` for some
`H ⊆ α` of full size. -/
def ArrowTwo (α : Type u) : Prop :=
  ∀ c : Pairs α → Fin 2, ∃ H : Set α, #H = #α ∧
    ∃ i : Fin 2, ∀ p : Pairs α, (↑p.1 : Set α) ⊆ H → c p = i

/-- `#α` is weakly compact: uncountable and `#α → (#α)²₂`. -/
def IsWeaklyCompact (α : Type u) : Prop :=
  ℵ₀ < #α ∧ ArrowTwo α

theorem main :
    ∀ (α : Type u), (#α).IsInaccessible → SquareBracketThree α → IsWeaklyCompact α := by
  sorry

end OMA.S_mo_461637

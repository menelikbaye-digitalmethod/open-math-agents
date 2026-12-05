import Mathlib

/-!
# About the existence of a particular kind of splitting function on atomless complete Boolean algebras

Source: https://mathoverflow.net/questions/311559
Credit: @joaonevess

The question: Let `𝔹 = ⟨B, ∧, ∨, ≤, ¬, 0, 1⟩` be an atomless complete Boolean algebra.
We call `f` a splitting function on `𝔹` iff `f : B - {1} ⟶ B × B` (`b ↦ (b₀, b₁)`),
`bᵢ ≤ b` for all `b ∈ B - {1}` and `i ∈ {0, 1}`, and `b₀ ∧ b₁ = 0` for all `b ∈ B - {1}`.
A splitting function on `𝔹` is monotone iff `b ≤ b'` implies `bᵢ ≤ b'ᵢ`, for all
`{b, b'} ⊂ B - {1}` and `i ∈ {0, 1}`. [...] In particular, is there always a monotone
splitting function on `𝔹` satisfying `sup {b'ᵢ : b ≤ b'} = ¬ b₁₋ᵢ` for all `b ∈ B - {1}` and
`i ∈ {0, 1}`? If not, what additional conditions on `𝔹` can guarantee its existence, and in
what cases does it fail to exist?

The main question (is there always such a function) is stated. The follow-up questions are
asked only for the case that the answer is no; the answer is yes, so they do not arise.

Which answer settles it: neither of the two answers in the thread does. The first one
(I think you are asking too much) only shows that certain sets are dense, and the second one
claims that every such map has the form `z₀ = z ∧ y`, `z₁ = z ∧ x` for a partition `{x, y}`
of `1`, a form that cannot satisfy the sup condition at `b = 0` in a nontrivial algebra.
The answer is in fact yes, by the following short argument, which the proof file
formalizes. Take a maximal chain `C` of `B` (Hausdorff maximality), and put
`b₀ = sup {c ∈ C : c ≤ b}` and `b₁ = sup {¬c : c ∈ C, ¬c ≤ b}`. Both are below `b` and
monotone in `b`; they are disjoint because `c ≤ b` and `¬c' ≤ b` with `c' ≤ c` would give
`b = 1`. The sup condition holds because a maximal chain of an atomless algebra has no gaps:
if `l = sup {c ∈ C : ¬c ≰ b}` were strictly below `m = inf {c ∈ C : ¬c ≤ b}`, then `l ∨ e`
for any `0 < e < m ∧ ¬l` could be added to the chain. Then `b ∨ c` (for `c ∈ C` with
`¬c ≰ b`) is an element `b' ≠ 1` with `b ≤ b'` and `c ≤ b'₀`, so the sup is at least
`l = m = ¬b₁`; the other inequality holds for every monotone splitting function. The case
`i = 1` is the same argument for the maximal chain `{¬c : c ∈ C}`.

Reading of the notions:
* an atomless complete Boolean algebra is a type `B` with `CompleteBooleanAlgebra B` in which
  no element is an atom (`∀ a : B, ¬ IsAtom a`, with Mathlib's `IsAtom`); `0, 1, ∧, ¬, sup`
  are `⊥, ⊤, ⊓, ᶜ, ⨆`;
* `B - {1}` is the subtype `{b : B // b ≠ ⊤}`, and `f b = (b₀, b₁)` is a pair, so `b₀` is
  `(f b).1` and `b₁` is `(f b).2`;
* in `sup {b'ᵢ : b ≤ b'}` the element `b'` ranges over the domain `B - {1}` of `f`, subject to
  `b ≤ b'`; for `i = 0` the condition reads `sup {b'₀ : b ≤ b'} = ¬b₁`, for `i = 1` it reads
  `sup {b'₁ : b ≤ b'} = ¬b₀`.
-/

namespace OMA.S_mo_311559

universe u

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- `f : B - {1} → B × B`, `b ↦ (b₀, b₁)`, is a splitting function: `bᵢ ≤ b` and
`b₀ ∧ b₁ = 0`. -/
def IsSplittingFunction (f : {b : B // b ≠ ⊤} → B × B) : Prop :=
  (∀ b, (f b).1 ≤ b ∧ (f b).2 ≤ b) ∧ ∀ b, (f b).1 ⊓ (f b).2 = ⊥

/-- The splitting function `f` is monotone: `b ≤ b'` implies `bᵢ ≤ b'ᵢ` for `i ∈ {0, 1}`. -/
def IsMonotoneSplitting (f : {b : B // b ≠ ⊤} → B × B) : Prop :=
  ∀ b b' : {b : B // b ≠ ⊤}, (b : B) ≤ b' → (f b).1 ≤ (f b').1 ∧ (f b).2 ≤ (f b').2

/-- `sup {b'ᵢ : b ≤ b'} = ¬ b₁₋ᵢ` for all `b ∈ B - {1}` and `i ∈ {0, 1}`. -/
def SupCondition (f : {b : B // b ≠ ⊤} → B × B) : Prop :=
  ∀ b : {b : B // b ≠ ⊤},
    (⨆ (b' : {b : B // b ≠ ⊤}) (_ : (b : B) ≤ b'), (f b').1) = ((f b).2)ᶜ ∧
    (⨆ (b' : {b : B // b ≠ ⊤}) (_ : (b : B) ≤ b'), (f b').2) = ((f b).1)ᶜ

/-- Every atomless complete Boolean algebra has a monotone splitting function satisfying the
sup condition. -/
theorem main :
    ∀ (B : Type u) [CompleteBooleanAlgebra B], (∀ a : B, ¬ IsAtom a) →
      ∃ f : {b : B // b ≠ ⊤} → B × B,
        IsSplittingFunction f ∧ IsMonotoneSplitting f ∧ SupCondition f := by
  sorry

end OMA.S_mo_311559

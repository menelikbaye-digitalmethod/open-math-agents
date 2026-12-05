import Mathlib

/-!
https://mathoverflow.net/questions/487090

Does every rooted tree of height ω₁ with only countable branches admit a
real-valued function strictly increasing along the tree? The ranks are the
ordinals below ω₁. Each node has exactly one predecessor at each smaller rank,
and its predecessors form a chain. Every level is inhabited, with no width
restriction. Countability of every chain expresses countability of branches.
MathOverflow comments give a sufficient condition and discuss Suslin trees,
but leave the unrestricted assertion in ZFC unresolved.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_487090

open Set

abbrev Level := (Cardinal.aleph.{0} 1).ord.ToType

def HasTreeLevels {T : Type*} [PartialOrder T] (height : T → Level) : Prop :=
  Function.Surjective height ∧ StrictMono height ∧
    (∀ x : T, IsChain (· ≤ ·) (Iio x)) ∧
    ∀ (x : T) (i : Level), i < height x → ∃! y : T, y < x ∧ height y = i

theorem main : ∀ (T : Type) [PartialOrder T] [OrderBot T] (height : T → Level),
    HasTreeLevels height → (∀ C : Set T, IsChain (· ≤ ·) C → C.Countable) →
    ∃ f : T → ℝ, StrictMono f := by
  sorry

end OMA.S_mo_487090

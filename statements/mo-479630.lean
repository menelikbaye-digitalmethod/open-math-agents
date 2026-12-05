import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.WithBot

/-!
# Left shift of transfinite sequences

Source: https://mathoverflow.net/questions/479630

For a partial order `D` and `ℕ`-indexed sequences ordered pointwise, the left shift
`(△ a) n = a (n + 1)` satisfies: `a` is an ascending chain iff `a ≤ △ a`. The question asks
for a shift-like operator `□` on transfinite sequences such that `a` is an ascending
(transfinite) chain iff `a ≤ □ a`.

The answer (https://mathoverflow.net/a/479633) proposes `(□ a) α = min {a β | α < β}`, and
claims (1) `a` is ascending iff `a ≤ □ a`, and (2) on ascending `ω`-sequences `□ a` is exactly
the left shift. The minimum is formalized as the infimum, so `D` is taken to be a complete
lattice (any partial order embeds in one, its Dedekind-MacNeille completion, with the same
order; when the minimum exists it equals the infimum; and the empty infimum at a last index
is `⊤`, which makes the condition vacuous there, as it should be).

A transfinite sequence of length `l` (an ordinal) is a map `Set.Iio l → D`; an ascending chain
is a monotone map; sequences are compared pointwise (the `Pi` order).

The third conjunct records why a genuinely new operator is needed: on sequences of length
`ω + 1` (indexed by `WithTop ℕ`) no operator of the plain index-substitution form
`(□ a) i = a (f i)`, the form of the left shift, has the required property, already for
`D = Bool`.
-/

namespace OMA.S_mo_479630

universe u v

/-- The suffix-infimum operator: `(box a) i = ⨅ {a j | i < j}`. -/
noncomputable def box {I : Type u} {D : Type v} [LT I] [CompleteLattice D] (a : I → D) :
    I → D :=
  fun i => ⨅ j : {j : I // i < j}, a j.1

/-- (1) For every ordinal length `l`, a transfinite sequence `a` is ascending iff `a ≤ box a`;
(2) on ascending `ω`-sequences `box` is the left shift; (3) no index-substitution operator
works on sequences of length `ω + 1`. -/
theorem main :
    (∀ (l : Ordinal.{u}) (D : Type v) [CompleteLattice D] (a : Set.Iio l → D),
        Monotone a ↔ a ≤ box a) ∧
      (∀ (D : Type v) [CompleteLattice D] (a : ℕ → D),
        Monotone a → box a = fun n => a (n + 1)) ∧
      ¬ ∃ f : WithTop ℕ → WithTop ℕ,
        ∀ a : WithTop ℕ → Bool, Monotone a ↔ ∀ i, a i ≤ a (f i) := by
  sorry

end OMA.S_mo_479630

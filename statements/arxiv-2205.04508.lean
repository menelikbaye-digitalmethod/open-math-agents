import Mathlib

namespace OMA.S_arxiv_2205_04508

/-- Value of the length-n prefix of the infinite repetition of a finite word. -/
def prefixValue {C G : Type} [Monoid G] (val : C → G) (word : List C) (n : ℕ) : G :=
  (word.map val).prod ^ (n / word.length) * ((word.take (n % word.length)).map val).prod

/--
Alexander Kozachinskiy, *Energy Games over Totally Ordered Groups*,
arXiv:2205.04508v2, Proposition 5 (https://arxiv.org/abs/2205.04508).

A nonempty period belongs to the energy condition exactly when its value is
negative. Group multiplication and one encode the paper's ordered group
operation and zero, without assuming commutativity.
-/
theorem main : ∀ (C G : Type) [Group G] [LinearOrder G]
    [MulLeftStrictMono G] [MulRightMono G] (val : C → G) (word : List C),
    word ≠ [] →
    ((∃ f : ℕ → ℕ, StrictMono f ∧ StrictAnti (fun n => prefixValue val word (f n))) ↔
      (word.map val).prod < 1) := by sorry

end OMA.S_arxiv_2205_04508

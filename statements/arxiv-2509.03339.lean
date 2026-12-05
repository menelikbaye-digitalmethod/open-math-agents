import Mathlib

/-!
# Line Graphs of Non-Word-Representable Graphs are Not Always Non-Word-Representable

Source: https://arxiv.org/abs/2509.03339 (Khyodeno Mozhui, Tithi Dwary, K. V. Krishna)
Credit: @marcusbuffett

Open problem quoted in the source: is the line graph of a non-word-representable graph always
non-word-representable? The source answers it in the negative: the Mycielski graphs of odd
cycles of length at least five are non-word-representable, while their line graphs are
word-representable. The statement below is that negative answer: some finite simple graph is
non-word-representable while its line graph is word-representable.

Source definitions: a graph `G` with vertex set `V` is word-representable if there is a word `w`
over the alphabet `V` such that letters `a` and `b` alternate in `w` if and only if `ab` is an
edge of `G`; `a` and `b` alternate in `w` if, after removing from `w` all letters but the copies
of `a` and `b`, one obtains a word `abab...` or `baba...`.

Conventions:
* graphs are finite simple graphs; the line graph is Mathlib's `SimpleGraph.lineGraph`
  (vertices are the edges of `G`, adjacent when distinct and sharing an endpoint);
* a word is a `List V`, and, as in Kitaev's definition, a representing word contains every
  vertex (letter) at least once;
* `a` and `b` (distinct) alternate in `w` when the subword of `w` formed by the copies of `a` and
  `b` has no two equal consecutive letters (equivalently it is `abab...` or `baba...`); the
  condition is required only for distinct `a`, `b`, since simple graphs have no loops.
-/

namespace OMA.S_arxiv_2509_03339

/-- Letters `a` and `b` alternate in the word `w`: deleting every other letter leaves a word with
no two equal consecutive letters. -/
def Alternate {V : Type} [DecidableEq V] (w : List V) (a b : V) : Prop :=
  List.IsChain (· ≠ ·) (w.filter fun z => decide (z = a ∨ z = b))

/-- `G` is word-representable: some word containing every vertex has `a`, `b` alternating exactly
when `a` and `b` are adjacent. -/
def IsWordRepresentable {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ w : List V, (∀ v : V, v ∈ w) ∧ ∀ a b : V, a ≠ b → (G.Adj a b ↔ Alternate w a b)

theorem main : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
    ¬ IsWordRepresentable G ∧ IsWordRepresentable G.lineGraph := by
  sorry

end OMA.S_arxiv_2509_03339

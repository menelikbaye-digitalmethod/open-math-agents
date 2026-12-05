import Mathlib

/-!
# Logarithmic speed walks on trees

Source: https://mathoverflow.net/questions/432145
Credit: @MBMMurad

The question: "Let T be the infinite 3-regular tree, equipped with the shortest path metric d_T.
An infinite walk on T is a map f : ℕ → T such that d_T(f(a), f(a+1)) ≤ 1 for all a. An infinite
walk f has logarithmic speed if there is a constant C such that
d_T(f(a), f(b)) ≤ C (1 + ln(1 + |a - b|)) for all a, b ∈ ℕ. … Is there an infinite walk f with
logarithmic speed which only meets each vertex a bounded number of times, i.e.
max_{v ∈ V(T)} |f⁻¹(v)| < +∞?" (No answer has been posted. The question's follow-up, about the
growth of a counting function if the answer is no, asks for an estimate and is not stated here.)

Formalization notes:
* `main` is the proposition asked about; a proof answers yes, a disproof answers no.
* The infinite 3-regular tree is realized as the words over three letters with no letter twice in
  a row (the Cayley graph of the free product of three groups of order 2), two words being
  adjacent when one is the other with one letter appended. The empty word has the three
  neighbours `[0]`, `[1]`, `[2]`; a word ending in `x` has its parent and the two words obtained
  by appending a letter `≠ x`. Every word is joined to the empty word by deleting letters, and
  there are no cycles, so this graph is the 3-regular tree.
* `d_T` is `SimpleGraph.dist` (length of a shortest path).
* "Meets each vertex a bounded number of times" is `∃ M, ∀ v, (f ⁻¹' {v}).encard ≤ M` (`encard`
  is the cardinality in `ℕ∞`, so infinitely many visits are not allowed).
-/

namespace OMA.S_mo_432145

/-- Vertices of the infinite 3-regular tree: words over `Fin 3` with no letter twice in a row. -/
def Vtx : Type :=
  {w : List (Fin 3) // w.IsChain (· ≠ ·)}

/-- Two words are adjacent when one is the other with one letter appended (`fromRel` makes the
relation symmetric; a word is never related to itself, since the lengths differ). -/
def tree : SimpleGraph Vtx :=
  SimpleGraph.fromRel fun u v => ∃ x, v.1 = u.1 ++ [x]

/-- Is there a walk of logarithmic speed meeting every vertex a bounded number of times? -/
theorem main :
    ∃ f : ℕ → Vtx,
      (∀ a : ℕ, tree.dist (f a) (f (a + 1)) ≤ 1) ∧
      (∃ C : ℝ, ∀ a b : ℕ,
        (tree.dist (f a) (f b) : ℝ) ≤ C * (1 + Real.log (1 + |(a : ℝ) - b|))) ∧
      ∃ M : ℕ, ∀ v : Vtx, (f ⁻¹' {v}).encard ≤ M := by
  sorry

end OMA.S_mo_432145

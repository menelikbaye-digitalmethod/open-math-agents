import Mathlib

/-!
# $V$-like actions of $V$

Source: https://mathoverflow.net/questions/361649
Credit: @lucataco

The question (asked by Ville Salo). Let `A` be a finite alphabet, `L ⊂ A^*` a language and `G` a
group. For an action of `G` on `L` write `gu` for the image of the word `u` under `g`. The action
is called veelike if for all `g ∈ G` there exists `n ∈ ℕ` such that for all `u ∈ A^*` with
`|u| = n` there exists `u' ∈ A^*` such that `g(uv) = u'v` for all `uv ∈ L`.

Thompson's group `V` acts on `{0,1}^ω` (the boundary of the infinite binary tree): its elements
are presented by picking two maximal prefix codes, bijecting them, and rewriting the prefix of the
input word according to that bijection. The set

  `X = {x ∈ {0,1}^ω | ∃ m, ∀ i ≥ m, x_i = 0}`

of eventually zero sequences is invariant under this action. The question observes that `V` acts
veelike on the language of the empty word and all words ending in `1` (by conjugating the action
on `X` along the obvious bijection), and then asks:

  On which alphabets `A` and languages `L ⊂ A^*` does Thompson's `V` admit a veelike action?
  In particular: does Thompson's `V` act veelike on the set of binary words `{0,1}^*`?
  One possible way to prove this would be to find a bijection `φ : X → {0,1}^*` such that
  conjugating the action of `V` from `X` to `{0,1}^*` gives you a veelike action.
  Does such a bijection exist?

Status on the page: the question has no answer and no comments.

What `main` states: the last displayed question, in the affirmative reading. There exists a
bijection `φ : X → {0,1}^*` such that the action of `V` on `{0,1}^*` obtained by conjugating the
action on `X` with `φ`, namely `g · w = φ (g (φ⁻¹ w))`, is veelike in the sense defined in the
question (with `L = {0,1}^*`, so that the condition is required for all words `v`).

Encoding.
* The letters `0` and `1` are `false` and `true`. A finite word is a `List Bool`, the word `uv` is
  `u ++ v`, and `|u|` is `u.length`. An infinite word is a function `ℕ → Bool`.
* `prepend u x` is the infinite word `ux` obtained by writing the finite word `u` in front of the
  infinite word `x`.
* `thompsonV` is Thompson's group `V`, as a set of permutations of `{0,1}^ω`: the permutations `g`
  for which there is `n` such that for every word `u` of length `n` there is a word `u'` with
  `g(ux) = u'x` for all infinite words `x`. This is the description by prefix codes quoted above:
  an element given by a bijection `p ↦ q` between two maximal prefix codes satisfies the condition
  with `n` the largest length of a word in the first code, and conversely, for a permutation
  satisfying the condition, the words of length `n` and the words `u'` form two maximal prefix
  codes and `u ↦ u'` is a bijection between them.
* `eventuallyZero` is the set `X`.
* `φ` is a bijection between `X` and the set of all finite words (`eventuallyZero ≃ List Bool`).
* The conjugated action is not defined as a separate object, so that no proof of the invariance of
  `X` is needed inside the statement: the condition `g · (uv) = u'v` is written as: there is a
  point `y` of `X` which equals `g (φ⁻¹ (uv))` as an infinite word and satisfies `φ y = u'v`.

Not stated here: the first two displayed questions (for which alphabets and languages `V` admits a
veelike action, and whether `V` acts veelike on `{0,1}^*` in some other way than by conjugating
its action on `X` along a bijection). Only the existence of a bijection `φ` as in the last
displayed question is stated.
-/

namespace OMA.S_mo_361649

/-- The infinite word `ux`: the finite word `u` followed by the infinite word `x`. -/
def prepend (u : List Bool) (x : ℕ → Bool) : ℕ → Bool :=
  fun i => if h : i < u.length then u[i] else x (i - u.length)

/-- Thompson's group `V`, as a set of permutations of `{0,1}^ω`: the permutations that rewrite
prefixes. For some `n`, every word `u` of length `n` has a word `u'` with `g(ux) = u'x` for all
infinite words `x`. -/
def thompsonV : Set (Equiv.Perm (ℕ → Bool)) :=
  {g | ∃ n : ℕ, ∀ u : List Bool, u.length = n →
    ∃ u' : List Bool, ∀ x : ℕ → Bool, g (prepend u x) = prepend u' x}

/-- The set `X` of eventually zero infinite words. -/
def eventuallyZero : Set (ℕ → Bool) :=
  {x | ∃ m : ℕ, ∀ i : ℕ, m ≤ i → x i = false}

theorem main : ∃ φ : eventuallyZero ≃ List Bool,
    ∀ g ∈ thompsonV, ∃ n : ℕ, ∀ u : List Bool, u.length = n →
      ∃ u' : List Bool, ∀ v : List Bool,
        ∃ y : eventuallyZero,
          (y : ℕ → Bool) = g (φ.symm (u ++ v) : ℕ → Bool) ∧ φ y = u' ++ v := by
  sorry

end OMA.S_mo_361649

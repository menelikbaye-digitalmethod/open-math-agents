import Mathlib

/-!
# Almost Dunford-Pettis operators

Source: https://mathoverflow.net/questions/327626
Credit: @lucataco

The question (asked by Dongyang Chen) recalls that an operator `T` from a Banach lattice `X` to a
Banach space `E` is called almost Dunford-Pettis (W. Wnuk, 1994) if `‖T x_n‖ → 0` for every weakly
null disjoint sequence `(x_n)` in `X`, and introduces: `T` is positive completely continuous if
`‖T x_n‖ → 0` for every weakly null sequence `(x_n)` in the positive cone `X_+`. It says that, by a
remark of Wnuk, every positive completely continuous operator is almost Dunford-Pettis, asks
whether the converse holds, and ends with:

  Question. Do positive completely continuous operators and almost Dunford-Pettis operators
  coincide?

Status on the page: no answer (the only comment, by Jochen Glueck, is about a downvote). The proof
submitted with this statement is ours; it shows that the answer is yes.

What `main` states: the two classes coincide. For every Banach lattice `X`, every Banach space `E`
and every bounded linear operator `T : X → E`, `T` is almost Dunford-Pettis if and only if `T` is
positive completely continuous. Both inclusions are part of the statement (the one the question
calls clear as well as the converse it asks about).

Encoding.
* A Banach lattice is a complete real normed space `X` with a lattice order such that the order is
  translation invariant (`IsOrderedAddMonoid X`), compatible with multiplication by positive
  scalars (`IsOrderedModule ℝ X`), and the norm is a lattice norm: `|x| ≤ |y|` implies `‖x‖ ≤ ‖y‖`
  (`HasSolidNorm X`). Here `|x| = x ⊔ -x`.
* `E` is a real Banach space. The question does not name the scalar field; Banach lattices are
  real, so real scalars are used throughout.
* An operator is a bounded linear operator, `T : X →L[ℝ] E`.
* `WeaklyNull x`: `φ (x n) → 0` for every continuous linear functional `φ` on `X`.
* A disjoint sequence is a sequence of pairwise disjoint elements: `|x m| ⊓ |x n| = 0` for
  `m ≠ n`.
* `X_+` is the set of `x` with `0 ≤ x`.

Nothing in the question is left out.
-/

namespace OMA.S_mo_327626

universe u v

open Filter Topology

/-- A sequence in a real normed space is weakly null if every continuous linear functional tends
to `0` along it. -/
def WeaklyNull {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : ℕ → X) : Prop :=
  ∀ φ : X →L[ℝ] ℝ, Tendsto (fun n => φ (x n)) atTop (𝓝 0)

/-- `T` is almost Dunford-Pettis: `‖T x_n‖ → 0` for every weakly null sequence of pairwise
disjoint elements (`|x_m| ⊓ |x_n| = 0` for `m ≠ n`). -/
def AlmostDunfordPettis {X : Type u} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : X →L[ℝ] E) : Prop :=
  ∀ x : ℕ → X, (∀ m n, m ≠ n → |x m| ⊓ |x n| = 0) → WeaklyNull x →
    Tendsto (fun n => ‖T (x n)‖) atTop (𝓝 0)

/-- `T` is positive completely continuous: `‖T x_n‖ → 0` for every weakly null sequence of
positive elements. -/
def PositiveCompletelyContinuous {X : Type u} [NormedAddCommGroup X] [Lattice X]
    [NormedSpace ℝ X] {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : X →L[ℝ] E) :
    Prop :=
  ∀ x : ℕ → X, (∀ n, 0 ≤ x n) → WeaklyNull x → Tendsto (fun n => ‖T (x n)‖) atTop (𝓝 0)

theorem main : ∀ (X : Type u) [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X]
    [IsOrderedAddMonoid X] [NormedSpace ℝ X] [IsOrderedModule ℝ X] [CompleteSpace X]
    (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (T : X →L[ℝ] E),
    AlmostDunfordPettis T ↔ PositiveCompletelyContinuous T := by
  sorry

end OMA.S_mo_327626

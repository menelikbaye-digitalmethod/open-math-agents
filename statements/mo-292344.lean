import Mathlib

/-!
# Is a retract of contractible augmented simplicial complex contractible?

Source: https://mathoverflow.net/questions/292344
Credit: @xor2k

The question (MathOverflow 292344) reads, in full:
  Suppose the augmented simplicial complex $X$ is a retract of the augmented simplicial complex $Y$
  and that $Y$ is contractible. Is $X$ contractible? There is an obvious candidate for a
  contraction, call it $t$ and it satisfies all the required identities except $tt=s^0t$ which I
  just cannot derive. On the other hand, it is utterly trivial to see that a retract of a
  contractible topological space is contractible.

What is stated: `main` is the claim that the question asks about, a retract of a contractible
augmented simplicial set is contractible. The answer is NO, so `main` is false and the proof file
is a disproof.

Reading choices.
* Augmented simplicial complex is read as augmented simplicial set (the post speaks of the
  degeneracy s^0): `SSet.Augmented`, which is Mathlib's `SimplicialObject.Augmented (Type)`, a
  simplicial set `X.left` with a set `X.right` (written X_(-1) below) and the augmentation
  `X.hom.app (op ⦋0⦌) : X_0 → X_(-1)`. Nothing is claimed about simplicial objects of other
  categories (for instance of an abelian category), where the answer may be different.
* Contractible. The post does not list the required identities, it names only t t = s^0 t. That
  relation fixes the convention: t is an extra degeneracy in front of s^0 (it is the simplicial
  identity s^i s^j = s^(j+1) s^i for i = j = -1), with t : X_n → X_(n+1) for all n ≥ -1. The
  required identities are taken to be the ones that the simplicial identities give for such an
  s^(-1), with d^0 : X_0 → X_(-1) the augmentation:
    d^0 t = 1,   d^i t = t d^(i-1) for i ≥ 1,   s^i t = t s^(i-1) for i ≥ 1,   t t = s^0 t.
  In `Contraction` they are written on elements, so `t (t x) = s^0 (t x)` is literally
  t t = s^0 t; `t'` is t on X_(-1) and `t n` is t on X_n. The fields `d0_t'`, `d1_t`, `d0_t`,
  `di_t`, `si_t` are exactly the fields of Mathlib's
  `SimplicialObject.Augmented.ExtraDegeneracy` (the proof file checks this in both directions);
  `t_t'` and `t_t` are the relation of the post, on X_(-1) and on X_n.
  Mathlib's notion alone does NOT contain t t = s^0 t, and for it the claim is true: if t is an
  extra degeneracy of Y then r t i is one of X (the obvious candidate of the post). The whole
  question is the relation t t = s^0 t.
* Retract: in the category of augmented simplicial sets, that is maps i : X → Y and r : Y → X of
  simplicial sets compatible with the augmentations, with r i = 1 (written `i ≫ r = 𝟙 X`).
* Universe: sets in `Type` (universe 0).

The counterexample of the proof file. Let M = {1, e} with e e = e, a category with one object,
and let Y be M with one freely added initial object 0 (one new arrow u from 0 to the object of M).
The functor from Y to M that sends u to e restricts to the identity on M, so the nerve of M is a
retract of the nerve of Y (both augmented to a point). Putting the initial object in front,
t (x_0 → ... → x_n) = (0 → x_0 → ... → x_n) and t (point) = 0, is a contraction of the nerve of Y
with all the relations above. The nerve of M has none: d^0 t = 1 and d^1 t = t d^0 on the
1-simplex e force t (vertex) = e, then t t = s^0 t gives t (e) = (1, e), whose face d^2 is 1, but
d^2 t (e) = t d^1 (e) = t (vertex) = e. The disproof uses only d^0 t = 1 and d^i t = t d^(i-1) on
1-simplices and t t = s^0 t on vertices, so the answer is also NO if the instance of t t = s^0 t
on X_(-1) or the relations with the degeneracies are not required. The nerve of M does have an
extra degeneracy in the sense of Mathlib (put e in front), and it fails only t t = s^0 t, as the
post describes.

The page had no answers in the data dump of April 2024; later answers and edits were not seen.
Mathlib's file on extra degeneracies cites M. Barr, J. Kennison, R. Raphael, Contractible
simplicial objects, Comment. Math. Univ. Carolin. 60 (2019); that paper was not consulted, so it
is not known here whether it treats this question. Before formalizing, the two nerves were
computed up to degree 4 (python): the retraction is simplicial, the contraction of the nerve of Y
satisfies every relation, and an exhaustive search finds no contraction of the nerve of M.
-/

namespace OMA.S_mo_292344

open CategoryTheory Opposite Simplicial

/-- A contraction `t` of the augmented simplicial set `X` (with `X_(-1) = X.right`):
maps `t : X_n → X_(n+1)` for all `n ≥ -1` that satisfy the identities of an extra degeneracy in
front, including the relation `t t = s^0 t` of the post. -/
structure Contraction (X : SSet.Augmented.{0}) where
  /-- `t : X_(-1) → X_0` -/
  t' : X.right → X.left _⦋0⦌
  /-- `t : X_n → X_(n+1)` for `n ≥ 0` -/
  t : ∀ n : ℕ, X.left _⦋n⦌ → X.left _⦋n + 1⦌
  /-- `d^0 t = 1` on `X_(-1)`, where `d^0 : X_0 → X_(-1)` is the augmentation -/
  d0_t' : ∀ x, X.hom.app (op ⦋0⦌) (t' x) = x
  /-- `d^0 t = 1` on `X_n` -/
  d0_t : ∀ n x, X.left.δ 0 (t n x) = x
  /-- `d^1 t = t d^0` on `X_0`, where `d^0 : X_0 → X_(-1)` is the augmentation -/
  d1_t : ∀ x, X.left.δ 1 (t 0 x) = t' (X.hom.app (op ⦋0⦌) x)
  /-- `d^(i+1) t = t d^i` on `X_(n+1)`, for `0 ≤ i ≤ n + 1` -/
  di_t : ∀ n (i : Fin (n + 2)) x, X.left.δ i.succ (t (n + 1) x) = t n (X.left.δ i x)
  /-- `s^(i+1) t = t s^i` on `X_n`, for `0 ≤ i ≤ n` -/
  si_t : ∀ n (i : Fin (n + 1)) x, X.left.σ i.succ (t n x) = t (n + 1) (X.left.σ i x)
  /-- `t t = s^0 t` on `X_(-1)` -/
  t_t' : ∀ x, t 0 (t' x) = X.left.σ 0 (t' x)
  /-- `t t = s^0 t` on `X_n` -/
  t_t : ∀ n x, t (n + 1) (t n x) = X.left.σ 0 (t n x)

/-- If the augmented simplicial set `X` is a retract of the augmented simplicial set `Y` and `Y`
is contractible, then `X` is contractible. (False: see the proof file.) -/
theorem main : ∀ X Y : SSet.Augmented.{0},
    (∃ (i : X ⟶ Y) (r : Y ⟶ X), i ≫ r = 𝟙 X) →
      Nonempty (Contraction Y) → Nonempty (Contraction X) := by
  sorry

end OMA.S_mo_292344

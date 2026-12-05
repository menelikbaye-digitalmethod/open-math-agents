import Mathlib

namespace OMA.S_mo_346440

/-!
MathOverflow 346440, "Invertibility of a group matrix (group determinant) of the symmetric group"
(https://mathoverflow.net/questions/346440).

"Let G be a finite group. Given complex numbers x = {x_g : g ∈ G}, one can define a |G| × |G|
matrix X, with entries X_{g,h} = x_{gh^{-1}}. Let's consider G being the symmetric group S_n. ...
T_{k,n} ∈ S_n is the cyclic shift on the last n−k+1 elements that moves the kth element to the
last position. ... My question is whether there is a cheaper way to prove det X is non-zero.
Specifically, I am considering the following situation: x_g = n−k, if g = T_{k,n}"
(and x_g = 0 otherwise, as in the Zagier example quoted in the question).

Formalization: positions are `Fin n` (0-indexed, so the question's `k` is `k + 1`); `T n k` (the action of the permutation) moves
position `k` to the last position `n - 1` and shifts positions `k+1, …, n-1` down by one, fixing the
positions before `k`. `x n g = n − (k+1)` if `g` acts as `T n k` and `0` otherwise. `main` is the claim
that det X ≠ 0 for every `n ≥ 1`, as the question is written (for every n). As written it fails at
n = 1: then S_1 is trivial, T_{1,1} is the identity with weight x = 1 − 1 = 0, and X = [0]. For
n ≥ 2 the determinant is numerically nonzero for n ≤ 6, and the question for n ≥ 2 stays open.
-/

/-- The action of the cyclic shift `T_{k+1,n}`: position `k` goes to the last position, the later
positions move down by one, the earlier positions are fixed. -/
def T (n : ℕ) (k : Fin n) (j : Fin n) : Fin n :=
  if j.val < k.val then j
  else if j = k then ⟨n - 1, by have := j.isLt; omega⟩
  else ⟨j.val - 1, by have := j.isLt; omega⟩

/-- The weights `x_g`: `n − (k+1)` on `T n k`, `0` elsewhere. -/
def x (n : ℕ) (g : Equiv.Perm (Fin n)) : ℂ :=
  ∑ k : Fin n, if ⇑g = T n k then ((n - (k.val + 1) : ℕ) : ℂ) else 0

theorem main : ∀ n : ℕ, 1 ≤ n →
    (Matrix.of fun g h : Equiv.Perm (Fin n) => x n (g * h⁻¹)).det ≠ 0 := by
  sorry

end OMA.S_mo_346440

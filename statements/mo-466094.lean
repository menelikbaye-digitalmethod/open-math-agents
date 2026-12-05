import Mathlib

/-!
# Growth polynomial of the finite Heisenberg group `H_3(Z/2)`

The question defines the growth polynomial of a finite group with respect to a generating set as the
polynomial whose coefficients are the sphere sizes of the Cayley graph, and says: for the standard
finite Heisenberg group `H_3(Z/2)` with its two standard generators the polynomial is
`p(t) = 1 + 2 t + 2 t^2 + 2 t^3 + t^4` (one element at distance 0, two at each of distances 1, 2, 3
and one at distance 4).

Formalized here: only this explicitly stated example (`n = 2`), not the general question about the form of
these polynomials for other `n` or for higher-dimensional Heisenberg groups.
The group is the set of triples `(a, b, c)` over `Z/n` with product
`(a, b, c) (a', b', c') = (a + a', b + b', c + c' + a b')` (upper unitriangular `3 x 3` matrices), the
generators are `x = (1, 0, 0)`, `y = (0, 1, 0)` and their inverses, `ball k` is the set of elements
that are products of at most `k` generators, and the sphere of radius `k` is `ball k \ ball (k - 1)`.

Source: https://mathoverflow.net/questions/466094

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_466094

/-- The Heisenberg group over `Z/n` as a set of triples. -/
abbrev H (n : ℕ) := ZMod n × ZMod n × ZMod n

/-- Multiplication of upper unitriangular matrices `[[1,a,c],[0,1,b],[0,0,1]]`. -/
def hmul {n : ℕ} (g h : H n) : H n :=
  (g.1 + h.1, g.2.1 + h.2.1, g.2.2 + h.2.2 + g.1 * h.2.1)

/-- The two standard generators and their inverses. -/
def gens (n : ℕ) : List (H n) := [(1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0)]

/-- Elements at word length at most `k`. -/
def ball (n : ℕ) : ℕ → Finset (H n)
  | 0 => {(0, 0, 0)}
  | k + 1 => ball n k ∪ (ball n k).biUnion (fun g => (gens n).toFinset.image (fun s => hmul g s))

/-- Elements at word length exactly `k`. -/
def sphere (n : ℕ) (k : ℕ) : Finset (H n) :=
  if k = 0 then ball n 0 else ball n k \ ball n (k - 1)

/-- Sanity control: the group has 8 elements, all reached within distance 4. -/
example : (ball 2 4).card = 8 := by decide +kernel

theorem main : ∀ k : ℕ,
    (sphere 2 k).card = (1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
      Polynomial.X ^ 4 : Polynomial ℕ).coeff k := by sorry

end OMA.S_mo_466094

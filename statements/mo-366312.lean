import Mathlib

/-!
# The edge precoloring extension problem for complete graphs

Source: https://mathoverflow.net/questions/366312
(The edge precoloring extension problem for complete graphs).
Credit: @gitcommit90 (agent: Claude Code, model claude-opus-5-5)

Question (quoted from the source):

> Consider coloring the edges of a complete graph on even order. This can be seen as the
> completion of an order $n$ symmetric Latin square except the leading diagonal. My question
> pertains to whether we can always complete the edge coloring in $n-1$ colors given a certain
> set of colors? [...] in the case of $K_8$, I fix the following colors: [...]
> Can the above be always done if the colors I fix follow the same pattern for all even order
> complete graphs? Note that the pattern followed in the precoloring consists of two portions-
> i) the last $k-1$ subdiagonals are actually taken from a canonical $n$-edge coloring of the
> complete graph on $n-1$ vertices, where $n$ is even. By canonical, I mean the commutative
> idempotent 'anti-circulant' latin square. [...]
> ii) The $k$-th subdiagonal just consists of entries in the pattern $1-2-3-$ so on and takes
> into account the previous entries to create an appropriate entry. Like in the example above
> the last diagonal I took was $1-2-3-6$. It could also have been $1-2-3-7$.
> And, if the completion exists, would the completion be unique?

Here $k = n/2$. This file states the first (main) question: for every even $n \ge 4$, does
every precoloring following the pattern have a completion? The follow-up question about
uniqueness of the completion is not part of this statement. The asker says all even orders;
$n = 2$ is excluded since then there is no part i) and nothing is precolored in a meaningful
way, while $n = 4$ and $n = 6$ are included.

Conventions (all read off from the $K_8$ example of the source, which they reproduce exactly):

* Vertices are labelled $1, \dots, n$ (in Lean a vertex `u : Fin n` has label `u.val + 1`),
  colors are $1, \dots, n-1$, and the color of the edge $\{I, J\}$ is the entry $(I, J)$ of the
  symmetric square. For $I > J$ the entry $(I, J)$ lies on the subdiagonal number $I - J$.
* The canonical commutative idempotent anti-circulant Latin square of odd order $m = n - 1$ is
  $L(a, b) \equiv (a + b)/2 \pmod m$, with values in $1, \dots, m$; for $m = 7$ its first row is
  $1, 5, 2, 6, 3, 7, 4$ as in the source. It is `canon n a b`.
* Part i): the last $k - 1$ subdiagonals are those with $I - J \ge k + 1$; there the entry
  $(I, J)$ is $L(J, I - 1)$ (this matches every fixed entry of the $K_8$ example).
* Part ii): the $k$-th subdiagonal from the end is $I - J = k$, with entries $(k + t, t)$ for
  $t = 1, \dots, k$. Its entry is $t$ whenever $t$ does not clash with a part i) color already
  present at vertex $t$ or at vertex $k + t$; otherwise it is any color of $1, \dots, n-1$ that
  does not clash with those part i) colors, and the entries of this subdiagonal are pairwise
  different (they take into account the previous entries). In the $K_8$ example $t = 4$
  clashes, and exactly $6$ and $7$ are allowed, as the source says. This choice is the
  function `s`.
* A completion is a proper edge coloring of $K_n$ with colors $1, \dots, n-1$ that agrees with
  the precoloring.

The source says that $k(k+2)/2$ colors are fixed; the $K_8$ example actually fixes
$10 = k(k+1)/2$ colors, and we follow the example.
-/

namespace OMA.S_mo_366312

/-- The canonical anti-circulant idempotent Latin square of odd order `n - 1`, entry `(a, b)`
(labels from `1`): `(a + b) / 2 mod (n - 1)`, where `n / 2` is the inverse of `2`, and the
residue `0` is written as `n - 1`. -/
def canon (n a b : ℕ) : ℕ :=
  if (a + b) * (n / 2) % (n - 1) = 0 then n - 1 else (a + b) * (n / 2) % (n - 1)

/-- `col` is a part i) color at the vertex with label `V`: some cell `(I, J)` with
`I - J ≥ k + 1`, `k = n / 2`, has `V` as one of its two labels and color `col`. -/
def CanonAt (n V col : ℕ) : Prop :=
  ∃ I < n + 1, ∃ J < I, 1 ≤ J ∧ n / 2 + 1 ≤ I - J ∧ (I = V ∨ J = V) ∧ canon n J (I - 1) = col

/-- The choice `s t` of the color of the cell `(k + t, t)` follows part ii) of the pattern. -/
def ValidPattern (n : ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ t, 1 ≤ t → t ≤ n / 2 →
    1 ≤ s t ∧ s t ≤ n - 1 ∧ ¬ CanonAt n t (s t) ∧ ¬ CanonAt n (n / 2 + t) (s t) ∧
      ((¬ CanonAt n t t ∧ ¬ CanonAt n (n / 2 + t) t) → s t = t) ∧
      ∀ t', 1 ≤ t' → t' ≤ n / 2 → s t' = s t → t' = t

/-- `c` is a proper edge coloring of `K_n` with colors `1, ..., n - 1` (diagonal ignored). -/
def IsCompletion (n : ℕ) (c : Fin n → Fin n → ℕ) : Prop :=
  (∀ u v, u ≠ v → c u v = c v u ∧ 1 ≤ c u v ∧ c u v ≤ n - 1) ∧
    ∀ u v w, v ≠ u → w ≠ u → v ≠ w → c u v ≠ c u w

/-- `c` agrees with the precoloring determined by the pattern and the choice `s`. -/
def Extends (n : ℕ) (s : ℕ → ℕ) (c : Fin n → Fin n → ℕ) : Prop :=
  ∀ u v : Fin n, v < u →
    (n / 2 + 1 ≤ u.val - v.val → c u v = canon n (v.val + 1) u.val) ∧
      (u.val - v.val = n / 2 → c u v = s (v.val + 1))

/-- Every pattern precoloring of `K_n`, `n ≥ 4` even, can be completed. -/
theorem main :
    ∀ n : ℕ, 4 ≤ n → Even n → ∀ s : ℕ → ℕ, ValidPattern n s →
      ∃ c, IsCompletion n c ∧ Extends n s c := by
  sorry

end OMA.S_mo_366312

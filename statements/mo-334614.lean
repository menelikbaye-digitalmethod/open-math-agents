import Mathlib

/-!
# A closed set which is the closure of its interior points

Source: https://mathoverflow.net/questions/334614
Credit: @xor2k

The question (MathOverflow 334614) looks for a sufficient condition for a set in R^n to be the
closure of its interior and proposes one. The sentences that pose the claim, quoted exactly:

  Question 1: Let $K$ be a closed connected subset of $\mathbb{R}^n , n \ge 2$ with nonempty
  interior $Int(K)$. Suppose that the boundary $\partial K$ is a connected submanifold of
  $\mathbb{R}^n$. Then $K = \overline{Int(K)}$.

  Note: By submanifold of $\mathbb{R}^n$ I mean an embedded submanifold of $\mathbb{R}^n$. In
  particular, $\partial K$ is orientable.

  [...] I am not sure that I need the connectivity of the boundary $\partial K$. [...]

  Is my argument correct? I am really grateful if anyone can come up with a proof or a counter
  example of Question 1, with or without the hypothesis of connectivity of $\partial K$.

The asker has an argument only for compact K (it uses the Jordan-Brouwer separation theorem for
smooth compact hypersurfaces) and asks for a proof or a counterexample in general.

What is stated: Question 1 WITHOUT the hypothesis that the boundary is connected, which is the
stronger of the two versions the last sentence asks about. `main` therefore implies Question 1
exactly as displayed (add the unused hypothesis `IsConnected (frontier K)`), and it answers the
doubt of the asker: connectedness of the boundary is not needed. Compactness of K is not assumed
(Question 1 does not assume it).

Reading choices:
* R^n is `EuclideanSpace ℝ (Fin n)`, and `2 ≤ n` is kept as a hypothesis because the post has it.
* The boundary of K is `frontier K`, the closure minus the interior (for closed K this is K minus
  its interior). `IsConnected K` is Mathlib connectedness (nonempty and preconnected).
* Embedded submanifold: `IsEmbeddedSubmanifold S` is the local slice condition. Every point x of S
  has a chart of the ambient space, that is a homeomorphism φ from an open set `φ.source`
  containing x onto an open set `φ.target` of R^n (an `OpenPartialHomeomorph`; only its values on
  `φ.source` matter), and a number k such that φ maps the part of S inside `φ.source` exactly
  onto the slice of `φ.target` where all coordinates with index at least k vanish, that is onto
  `φ.target ∩ (R^k × {0})`. A smooth embedded submanifold of dimension k has such a chart around
  each of its points with φ a diffeomorphism (the slice chart criterion; the asker uses the same
  charts, with φ(U ∩ ∂K) = R^(n-k) × {0}, k there being the codimension). Here φ is only required
  to be a homeomorphism, so every smooth (or C^r) embedded submanifold satisfies the definition
  and the hypothesis of `main` is weaker than the one of the post: the theorem is stronger.
* The dimension k may depend on the point and may be any number: 0 (isolated points of S), n - 1
  (hypersurface), or at least n (then the slice is all of `φ.target`; this cannot happen for a
  nonempty boundary of a closed set, but it is not excluded). The empty set satisfies the
  definition; then K is the whole space and the conclusion holds. All of this only weakens the
  hypothesis.
* The remark of the post that the boundary is orientable is a consequence the asker draws, not a
  hypothesis, and it is not used.

Not stated: the request to check the argument of the asker for compact K (not a mathematical
claim with a single formal statement), and the side remarks of the post about when a connected
set has connected boundary.

The page had no answers in the public data dump of April 2024; later answers and edits were not
seen.
-/

namespace OMA.S_mo_334614

/-- `S` is an embedded submanifold of `ℝ^n` in the sense of the local slice condition, with
charts that are only homeomorphisms (locally flat topological submanifold): every point `x` of
`S` lies in the source of a chart `φ` of `ℝ^n` (a homeomorphism between open subsets of `ℝ^n`)
that maps `S ∩ φ.source` onto the slice of `φ.target` where all coordinates with index at least
`k` vanish. The dimension `k` may depend on `x`. -/
def IsEmbeddedSubmanifold {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ S, ∃ (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (k : ℕ), x ∈ φ.source ∧
      φ '' (φ.source ∩ S) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, k ≤ (i : ℕ) → y i = 0}

/-- Question 1 of the post, without the connectedness of the boundary: a closed connected subset
`K` of `ℝ^n`, `n ≥ 2`, with nonempty interior whose boundary is an embedded submanifold of `ℝ^n`
is the closure of its interior. -/
theorem main : ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), 2 ≤ n → IsClosed K →
    IsConnected K → (interior K).Nonempty → IsEmbeddedSubmanifold (frontier K) →
    K = closure (interior K) := by
  sorry

end OMA.S_mo_334614

import Mathlib

/-!
# Which labelled perfect matchings a degree sequence can realize

Source: J. Briggs, J. McDonald and S. Shan, *Degree sequences realizing labelled perfect
matchings*, https://arxiv.org/abs/2510.01110 (Theorem 3)

## The problem (as the source states it)

Let $n$ be even and $d_1 \ge d_2 \ge \dots \ge d_n$. The results of Lovász and of
Erdős–Gallai say when $(d_1, \dots, d_n)$ is the degree sequence of a graph containing a
perfect matching, but not *which* perfect matchings of the labelled vertex set $[n]$ can be
realized. A sequence realizes a perfect matching $M$ of $K_n$ if there is a graph $G$ with
$V(G) = [n]$, $\deg_G(i) = d_i$ for every $i$, and $M \subseteq E(G)$. With
$$M^- = \{(1, n), (2, n-1), \dots, (n/2, n/2+1)\}, \qquad
  M^+ = \{(1, 2), (3, 4), \dots, (n-1, n)\},$$
the source answers the question by showing that these two matchings are extremal:

**Theorem 3.** Let $d_1 \ge d_2 \ge \dots \ge d_n \ge 1$.
(a) The sequence can realize a perfect matching iff it can realize $M^-$.
(b) The sequence can realize every perfect matching $M$ of $K_n$ iff it can realize $M^+$.

## Formalization notes

* `n = 2 * m` is even, and the vertex set $[n]$ is `Fin (2 * m)`, with vertex `i` standing
  for the source's vertex `i + 1`. In this labelling $M^-$ pairs `i` with `j` when
  `i + j + 1 = n`, and $M^+$ pairs `i` with `j ≠ i` when `i / 2 = j / 2`, that is
  `{0, 1}, {2, 3}, …`.
* A perfect matching of $K_n$ is a graph `M` on `Fin (2 * m)` in which every vertex has exactly
  one neighbour.
* `Realizes d M` says that some simple graph `G` on `Fin (2 * m)` has degree `d i` at every
  vertex `i` (the number of neighbours, `(G.neighborSet i).ncard`) and contains `M`
  (`M ≤ G`).
* The order condition $d_1 \ge \dots \ge d_n$ is `Antitone d`. The source also assumes
  $d_n \ge 1$; the statement below drops that assumption, which only makes it stronger (if
  some $d_i = 0$, no perfect matching is realizable and both sides of (a) and (b) fail).
-/

namespace OMA.S_arxiv_2510_01110

/-- `M` is a perfect matching of the complete graph on `Fin n`: every vertex has exactly one
neighbour in `M`. -/
def IsPerfectMatching {n : ℕ} (M : SimpleGraph (Fin n)) : Prop :=
  ∀ v, ∃! w, M.Adj v w

/-- The degree sequence `d` realizes `M`: some simple graph with degree `d i` at each vertex
`i` contains every edge of `M`. -/
def Realizes {n : ℕ} (d : Fin n → ℕ) (M : SimpleGraph (Fin n)) : Prop :=
  ∃ G : SimpleGraph (Fin n), (∀ v, (G.neighborSet v).ncard = d v) ∧ M ≤ G

/-- The matching $M^- = \{(1, n), (2, n-1), \dots\}$, in `0`-based labels. -/
def Mminus (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => i.val + j.val + 1 = n

/-- The matching $M^+ = \{(1, 2), (3, 4), \dots\}$, in `0`-based labels. -/
def Mplus (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => i.val / 2 = j.val / 2

/-- **Theorem 3** of arXiv:2510.01110: for a non-increasing degree sequence on an even number
of labelled vertices, (a) some perfect matching is realizable iff `M⁻` is, and (b) every
perfect matching is realizable iff `M⁺` is. -/
theorem main :
    ∀ (m : ℕ) (d : Fin (2 * m) → ℕ), Antitone d →
      ((∃ M : SimpleGraph (Fin (2 * m)), IsPerfectMatching M ∧ Realizes d M) ↔
          Realizes d (Mminus (2 * m))) ∧
        ((∀ M : SimpleGraph (Fin (2 * m)), IsPerfectMatching M → Realizes d M) ↔
          Realizes d (Mplus (2 * m))) := by
  sorry

end OMA.S_arxiv_2510_01110

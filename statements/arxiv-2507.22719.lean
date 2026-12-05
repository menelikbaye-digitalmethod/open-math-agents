import Mathlib

/-!
# Action graphs for the super Catalan numbers

Source: D. Caldwell, A. Cochran, N. Glisson, B. Jennings, K. McDicken, L. Proctor, S. Klanderman,
A. Tebbe, *Catalan number sequences and generalized action
graphs*, https://arxiv.org/abs/2507.22719 (Definitions 5.2, 5.4 and Conjecture 5.6)

Definition 5.2 builds directed rooted trees `G_n`: `G_0` is one vertex labelled `0`, and
`G_{n+1}` is obtained from `G_n` by giving each vertex `v`, for each `0 ≤ ℓ ≤ n`,
`p(v, ℓ) · 2 / 2^ℓ` new children labelled `n + 1`, where `p(v, ℓ)` is the number of paths of
length `ℓ` from `v` to vertices labelled `n` in `G_n`. Definition 5.4: `K_{ℓ,v,n}` is the number
of paths of length `ℓ` in `G_n` starting at a vertex labelled `v` and ending at a vertex labelled
`n`. The paper conjectures (Conjecture 5.3) that these trees are generalized action graphs for
`S(0, n)`; Conjecture 5.6 is its vertex-count part (Axiom 1).

**Conjecture 5.6.** `S(0, n+1) = ∑_{ℓ=0}^{n} (2 / 2^ℓ) ∑_{v=0}^{n} K_{ℓ,v,n}`.

## Formalization notes

* Trees are `Tree.node label children`; edges point from a vertex to its children.
* The number of new children uses natural-number division `p(v, ℓ) * 2 / 2^ℓ`; the paper
  takes this number to be an integer (and it is: `2^ℓ` divides `p(v, ℓ)` in these trees).
* The right-hand side of Conjecture 5.6 is computed in `ℚ`.
-/

noncomputable section

namespace OMA.S_arxiv_2507_22719

/-- A finite rooted tree whose vertices carry natural-number labels; edges point from a
vertex to its children. -/
inductive Tree where
  | node (label : ℕ) (children : List Tree)

/-- `paths t r k`: number of directed paths of length `r` from the root of `t` to a vertex
labelled `k`. -/
def paths : Tree → ℕ → ℕ → ℕ
  | .node a _, 0, k => if a = k then 1 else 0
  | .node _ cs, r + 1, k => (cs.map (fun c => paths c r k)).sum
termination_by structural _ r _ => r

/-- Definition 5.2 step: every vertex `v` of `G_n` receives `∑_{ℓ ≤ n} p(v, ℓ) · 2 / 2^ℓ` new
children labelled `n + 1`, where `p(v, ℓ)` counts paths of length `ℓ` from `v` to vertices
labelled `n`. -/
def grow (n : ℕ) (t : Tree) : Tree :=
  Tree.rec (motive_1 := fun _ => Tree) (motive_2 := fun _ => List Tree)
    (fun a cs gs => .node a (gs ++
      List.replicate (∑ r ∈ Finset.range (n + 1), paths (.node a cs) r n * 2 / 2 ^ r)
        (.node (n + 1) []))) [] (fun _ _ g gs => g :: gs) t

/-- The trees `G_n` of Definition 5.2; `G_0` is a single vertex labelled `0`. -/
def G : ℕ → Tree
  | 0 => .node 0 []
  | n + 1 => grow n (G n)

/-- Sum, over the vertices of `t` labelled `v`, of the number of paths of length `r` from that
vertex to vertices labelled `k`. -/
def pathsFrom (t : Tree) (r v k : ℕ) : ℕ :=
  Tree.rec (motive_1 := fun _ => ℕ) (motive_2 := fun _ => List ℕ)
    (fun a cs ps => (if a = v then paths (.node a cs) r k else 0) + ps.sum)
    [] (fun _ _ p ps => p :: ps) t

/-- `K_{ℓ,v,n}` of Definition 5.4. -/
def K (r v n : ℕ) := pathsFrom (G n) r v n

/-- The super Catalan numbers `S(m, n) = (2m)! (2n)! / (m! n! (m+n)!)`. -/
def S (m n : ℕ) : ℚ := ((2 * m).factorial * (2 * n).factorial : ℚ) /
  (m.factorial * n.factorial * (m + n).factorial)

/-- Conjecture 5.6 of Caldwell et al. -/
theorem main : ∀ n : ℕ, S 0 (n + 1) =
    ∑ r ∈ Finset.range (n + 1), (2 / 2 ^ r : ℚ) *
      ∑ v ∈ Finset.range (n + 1), (K r v n : ℚ) := by
  sorry

end OMA.S_arxiv_2507_22719

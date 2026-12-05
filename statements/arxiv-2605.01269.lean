import Mathlib

/-!
# arXiv:2605.01269 — Extremal Problems for the Family of $k$-Strongly Connected Digraphs

Authors: Qinglin Wang and Yingzhi Tian.

We formalize the main results proved in this paper for finite strict digraphs and the family
`D_k` of `k`-strongly connected digraphs:
1. **Theorem 3.9 (`sat(n, D_k)`)**: For all `k ≥ 1` and `n ≥ k`,
   the minimum number of arcs among all `n`-vertex `D_k`-saturated strict digraphs is
   `(k - 1) * (2 * n - k) + (n - k + 1).choose 2`.
2. **Theorem 4.4 (`ex(n, D_k)` upper bound)**: For all `k ≥ 2` and `n ≥ 3 * (k - 1)`,
   every `n`-vertex strict digraph containing no `k`-strongly connected subdigraph has at most
   `((n - k + 1).choose 2 : ℚ) + (17 / 6 : ℚ) * (k - 1) * (n - k + 1)` arcs
   (equivalently, `6 * |A(D)| ≤ 6 * (n - k + 1).choose 2 + 17 * (k - 1) * (n - k + 1)`).
3. **Theorem 4.2 (`D_U(n, k)` lower bound construction)**: For all `k ≥ 2` and `n ≥ 2 * (k - 1)`,
   there exists an `n`-vertex `D_k`-saturated strict digraph `D` whose arc count satisfies
   `2 * |A(D)| ≤ 3 * (k - 1) * (n - k + 1) - (n - k + 1) + n * (n - 1)` (i.e.
   `|A(D)| ≤ (3/2)(k - 4/3)(n - k + 1) + C(n, 2)`), with equality whenever `(k - 1) ∣ n`.
-/

namespace OMA.S_arxiv_2605_01269

/-- A strict (loopless, simple) digraph on vertex type `V`. -/
structure StrictDigraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v, ¬ adj v v

/-- The set of directed arcs `(u, v)` of a strict digraph on a finite vertex type `V`. -/
noncomputable def arcSet {V : Type*} [Fintype V] (D : StrictDigraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => D.adj e.1 e.2

/-- Directed reachability in `D` restricted to a subset `U : Finset V` of vertices. -/
def ReachIn {V : Type*} (D : StrictDigraph V) (U : Finset V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ D.adj x y) u v

/-- A vertex subset `U : Finset V` induces a strongly connected subdigraph of `D` if `U` is
    nonempty and every `u, v ∈ U` are mutually reachable within `U`. -/
def IsStronglyConnectedOn {V : Type*} (D : StrictDigraph V) (U : Finset V) : Prop :=
  U.Nonempty ∧ ∀ u ∈ U, ∀ v ∈ U, ReachIn D U u v

/-- A strict digraph `D` on `U : Finset V` is `k`-strongly connected (`κ(D[U]) ≥ k`) if
    `|U| ≥ k + 1` and removing any subset `S ⊆ U` of size `< k` leaves `U \ S` strongly connected. -/
def IsKStronglyConnectedOn {V : Type*} [DecidableEq V] (D : StrictDigraph V) (k : ℕ)
    (U : Finset V) : Prop :=
  k + 1 ≤ U.card ∧ ∀ S : Finset V, S ⊆ U → S.card < k → IsStronglyConnectedOn D (U \ S)

/-- A strict digraph `D` contains a `k`-strongly connected subdigraph iff some induced subdigraph
    on a vertex subset `U` is `k`-strongly connected (adding arcs on `U` only preserves `k`-strong
    connectivity, so containing any `k`-strongly connected subdigraph is equivalent to having a
    vertex subset `U` whose induced subdigraph is `k`-strongly connected). -/
def HasKStrongSub {V : Type*} [Fintype V] [DecidableEq V] (D : StrictDigraph V) (k : ℕ) : Prop :=
  ∃ U : Finset V, IsKStronglyConnectedOn D k U

/-- Adding a single arc `(a, b)` (with `a ≠ b`) to a strict digraph `D`. -/
def addArc {V : Type*} (D : StrictDigraph V) (a b : V) (hab : a ≠ b) : StrictDigraph V where
  adj x y := D.adj x y ∨ (x = a ∧ y = b)
  loopless v hv := by
    rcases hv with h | ⟨rfl, rfl⟩
    · exact D.loopless v h
    · exact hab rfl

/-- `D` is `D_k`-saturated if it contains no `k`-strongly connected subdigraph, and adding any
    missing non-loop arc `(a, b)` creates a `k`-strongly connected subdigraph. -/
def IsDkSaturated {V : Type*} [Fintype V] [DecidableEq V] (D : StrictDigraph V) (k : ℕ) : Prop :=
  ¬ HasKStrongSub D k ∧
    ∀ (a b : V) (hab : a ≠ b), ¬ D.adj a b → HasKStrongSub (addArc D a b hab) k

theorem main :
    (∀ (k n : ℕ), 1 ≤ k → k ≤ n →
      (∀ D : StrictDigraph (Fin n), IsDkSaturated D k →
        (k - 1) * (2 * n - k) + (n - k + 1).choose 2 ≤ (arcSet D).card) ∧
      (∃ D : StrictDigraph (Fin n), IsDkSaturated D k ∧
        (arcSet D).card = (k - 1) * (2 * n - k) + (n - k + 1).choose 2)) ∧
    (∀ (k n : ℕ), 2 ≤ k → 3 * (k - 1) ≤ n →
      ∀ D : StrictDigraph (Fin n), ¬ HasKStrongSub D k →
        6 * (arcSet D).card ≤ 6 * (n - k + 1).choose 2 + 17 * (k - 1) * (n - k + 1)) ∧
    (∀ (k n : ℕ), 2 ≤ k → 2 * (k - 1) ≤ n →
      ∃ D : StrictDigraph (Fin n), IsDkSaturated D k ∧
        2 * (arcSet D).card ≤ (3 * k - 4) * (n - k + 1) + n * (n - 1) ∧
        ((k - 1) ∣ n → 2 * (arcSet D).card = (3 * k - 4) * (n - k + 1) + n * (n - 1))) := by
  sorry

end OMA.S_arxiv_2605_01269

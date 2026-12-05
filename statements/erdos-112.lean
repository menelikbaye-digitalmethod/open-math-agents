import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

/-!
# Erdős Problem 112

Source: https://www.erdosproblems.com/112 ([ErRa67])
Credit: @ThomasRbr

## The problem

Let k = k(n, m) be minimal such that any directed graph on k vertices must contain either an
independent set of size n or a transitive tournament of size m. Determine k(n, m).

The source page records: Erdős and Rado [ErRa67] showed k(n, m) ≪_m n^(m-1), more precisely
k(n, m) ≤ (2^(m-1) (n-1)^m + n - 2) / (2n - 3). Larson and Mitchell [LaMi97] improved the
dependence on m, establishing in particular k(n, 3) ≤ n^2. Zach Hunter observed
R(n, m) ≤ k(n, m) ≤ R(n, m, m) (Ramsey numbers; not stated below).

## Formalization notes

* A directed graph is Mathlib's `Digraph` on `Fin k`: an arbitrary relation, so loops and pairs of
  opposite arcs are allowed. Neither changes k(n, m): loops play no role below (both notions only
  concern distinct vertices), and an extremal digraph never needs a pair of opposite arcs, since
  such a pair can only create transitive tournaments. A brute-force search with this reading gives
  k(2, 2) = 2, k(2, 3) = 4, k(3, 2) = 3, k(2, 4) = 8 (for n = 2 these are the classical numbers
  of transitive subtournaments of tournaments, and the Erdős–Rado bound is attained).
* An independent set of size n is an n-element set of vertices with no arc between two distinct
  members. A transitive tournament of size m is an injective sequence v_0, …, v_(m-1) of vertices
  with an arc v_i → v_j whenever i < j (other arcs may also be present, as for subgraphs).
* `k n m` is the least k for which every digraph on k vertices has one of the two structures,
  written as `sInf`. The first conjunct of `main` states that this least k exists, i.e. that
  `k n m` itself has the forcing property (finite Ramsey theorem), so `k n m` is not the junk value
  `sInf ∅ = 0`; the property is monotone in k (pass to a subdigraph).
* The source asks to determine k(n, m), an open-ended question. As for other open-ended problems,
  `main` states the recorded bounds: Erdős–Rado, written without division as
  (2n - 3) · k(n, m) ≤ 2^(m-1) (n-1)^m + n - 2 for n ≥ 2 and m ≥ 1 (all subtractions are exact in
  this range), and Larson–Mitchell k(n, 3) ≤ n^2 for n ≥ 1.
-/

namespace OMA.S_erdos_112

/-- `G` has an independent set of size `n`. -/
def HasIndependentSet {V : Type*} (G : Digraph V) (n : ℕ) : Prop :=
  ∃ S : Finset V, S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v

/-- `G` contains a transitive tournament of size `m`. -/
def HasTransitiveTournament {V : Type*} (G : Digraph V) (m : ℕ) : Prop :=
  ∃ f : Fin m ↪ V, ∀ i j : Fin m, i < j → G.Adj (f i) (f j)

/-- Every digraph on `K` vertices has an independent set of size `n` or a transitive tournament
of size `m`. -/
def Forces (n m K : ℕ) : Prop :=
  ∀ G : Digraph (Fin K), HasIndependentSet G n ∨ HasTransitiveTournament G m

/-- k(n, m): the least number of vertices that forces one of the two structures. -/
noncomputable def k (n m : ℕ) : ℕ := sInf {K : ℕ | Forces n m K}

theorem main :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → Forces n m (k n m)) ∧
    (∀ n m : ℕ, 2 ≤ n → 1 ≤ m →
      (2 * n - 3) * k n m ≤ 2 ^ (m - 1) * (n - 1) ^ m + n - 2) ∧
    (∀ n : ℕ, 1 ≤ n → k n 3 ≤ n ^ 2) := by
  sorry

end OMA.S_erdos_112

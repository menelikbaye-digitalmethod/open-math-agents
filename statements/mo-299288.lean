import Mathlib

/-!
# Hamiltonian cycle polytope versus subtour elimination polytope of the hypercube graph

Source: https://mathoverflow.net/questions/299288
Credit: @xor2k

The question (MathOverflow 299288, 'Hamiltonian cycle polytope for the hypercube graph')
defines, with Q_n the n-dimensional hypercube graph with edge set E_n and vertex set V_n:
  We denote by ${H}_n$ the convex hull of the edge incidence vectors of the hamiltonian
  cycles of $Q_n$.
  For any $S\subset V$ denote by $\delta(S)$ the set of edges with one end-vertex in $S$.
  Similarly, denote by $E(S)$ the set of edges with both end-vertices in $S$.
  Consider the associated subtour elimination polytope $P_n=\{x \in \mathbb{R}^{|E_n|} |
  0\leq x\leq 1,~ x(\delta(i))=2 ~\mbox{$\forall i\in V_n$, }  x(E(S))\leq |S|-1,
  \forall S\subset V\}$.
and asks:
  Is it the case that $P_n = H_n$?
The follow-up question (a simple set of inequalities defining H_n if not) is not a precise
claim and is NOT covered by this file.

What is stated: the positive claim as asked, for every n: P_n = H_n.

Reading choices:
* Q_n is the graph on `Fin n → Bool` (the 2^n binary words of length n), two words being
  adjacent iff they differ in exactly one coordinate.
* R^{|E_n|} is the space of real functions on the edge set `(Q n).edgeSet`.
* A Hamiltonian cycle is a Mathlib closed walk `p` with `p.IsHamiltonianCycle` (a cycle
  through every vertex exactly once); its incidence vector is 1 on the edges of `p` and 0
  elsewhere; H n is the convex hull of all these vectors.
* delta(i) for a vertex i is the set of edges containing i.
* The subtour inequalities x(E(S)) <= |S| - 1 are imposed for the nonempty proper subsets S
  of V_n: for S empty or S = V_n they would read 0 <= -1, resp. |V_n| <= |V_n| - 1 (by the
  degree equations), making P_n empty, which is clearly not intended. Imposing them only for
  some of these S (e.g. 2 <= |S| <= |V_n| - 2) gives a larger P_n; the vector that refutes the
  claim satisfies all of them, so the answer does not depend on this choice.
* The claim is stated for all n; for n = 0, 1, 2 both sides coincide (empty, empty, the single
  vector of the 4-cycle), n = 3 is the first nontrivial case. The post does not restrict n.

Numerics: python check (exact rationals) at n = 3: Q_3 has 6 Hamiltonian cycles; the vector
x = 1 on the perfect matching {000-010, 001-101, 011-111, 100-110} and 1/2 on the other 8
edges satisfies the degree equations and all 254 subtour inequalities, and the linear
functional x(000-010) + x(011-111) - x(100-101) is 3/2 at x but at most 1 on every
Hamiltonian cycle.

Disclosure: no answer is contained in the dump of the page (the dump ends in April 2024;
later answers were not available).
-/

namespace OMA.S_mo_299288

/-- Adjacency in the hypercube: the two words differ in exactly one coordinate. -/
def cubeAdj (n : ℕ) (u v : Fin n → Bool) : Prop :=
  (Finset.univ.filter fun i => u i ≠ v i).card = 1

instance (n : ℕ) : DecidableRel (cubeAdj n) := fun u v =>
  inferInstanceAs (Decidable ((Finset.univ.filter fun i => u i ≠ v i).card = 1))

/-- The n-dimensional hypercube graph on binary words of length n. -/
def Q (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj := cubeAdj n
  symm := ⟨fun u v h => by
    unfold cubeAdj at h ⊢
    simpa only [ne_comm] using h⟩
  loopless := ⟨fun u h => by simp [cubeAdj] at h⟩

instance (n : ℕ) : DecidableRel (Q n).Adj := fun u v =>
  inferInstanceAs (Decidable (cubeAdj n u v))

/-- Incidence vector of the edge set of a closed walk. -/
noncomputable def incidence {n : ℕ} {a : Fin n → Bool} (p : (Q n).Walk a a) :
    (Q n).edgeSet → ℝ :=
  fun e => if (e : Sym2 (Fin n → Bool)) ∈ p.edges then 1 else 0

/-- The Hamiltonian cycle polytope H_n. -/
def H (n : ℕ) : Set ((Q n).edgeSet → ℝ) :=
  convexHull ℝ {x | ∃ (a : Fin n → Bool) (p : (Q n).Walk a a),
    p.IsHamiltonianCycle ∧ x = incidence p}

/-- The subtour elimination polytope P_n. -/
def P (n : ℕ) : Set ((Q n).edgeSet → ℝ) :=
  {x | (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
    (∀ v : Fin n → Bool,
      ∑ e ∈ Finset.univ.filter (fun e : (Q n).edgeSet => v ∈ (e : Sym2 (Fin n → Bool))),
        x e = 2) ∧
    ∀ S : Finset (Fin n → Bool), S.Nonempty → S ≠ Finset.univ →
      ∑ e ∈ Finset.univ.filter (fun e : (Q n).edgeSet => (e : Sym2 (Fin n → Bool)) ∈ S.sym2),
        x e ≤ (S.card : ℝ) - 1}

theorem main : ∀ n : ℕ, P n = H n := by
  sorry

end OMA.S_mo_299288

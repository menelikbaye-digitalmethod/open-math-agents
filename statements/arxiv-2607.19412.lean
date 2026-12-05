import Mathlib

/-!
# A correction to the zero forcing number of the generalized Petersen graphs P(n, 3)

Source: https://arxiv.org/abs/2607.19412 (Arnav Krishnan), Theorem 1 and Proposition 4.

Abstract of the source: Rashidi, Shajareh Poursalavati, and Tavakkoli [J. Algebra Comb.
Discrete Struct. Appl. 7 (2020), no. 2, 183-193, Theorem 3.6] claim $Z(P(n,3)) = 8$ for all
$n \ge 12$, but this fails at $n = 12$, where $Z(P(12,3)) = 7$. We give an explicit 7-vertex zero
forcing set for $P(12,3)$ and its forcing sequence, and verify by exhaustive search that no
6-vertex set forces $P(12,3)$. We prove $Z(P(n,3)) \le 8$ for $n \ge 9$ using an explicit forcing
set and rotational symmetry. [...] We conjecture $Z(P(n,3)) = 8$ for $n \ge 13$, requiring a
matching lower bound for all large $n$.

Formalization notes:
* Section 1 of the source: the generalized Petersen graph $P(n,k)$ has the outer vertices
  $u_0, \ldots, u_{n-1}$ and the inner vertices $v_0, \ldots, v_{n-1}$, with the outer cycle
  $u_i \sim u_{i+1}$, the spokes $u_i \sim v_i$ and the inner edges $v_i \sim v_{i+k}$, indices
  taken mod $n$. Here $u_i$ is `(false, i)` and $v_i$ is `(true, i)` with `i : ZMod n`.
* The color change rule: a black vertex with exactly one white neighbour forces that neighbour
  black; the closure of a set $S$ is what is black once no force remains. `Forced G S` is that
  closure, the least set containing $S$ in which a vertex $w$ is added as soon as some vertex
  $u$ of the set is adjacent to $w$ and all neighbours of $u$ other than $w$ are in the set.
  $S$ is a zero forcing set when its closure is every vertex, and the zero forcing number
  $Z(G)$ is the least size of a zero forcing set.
* `main` is Theorem 1 ($Z(P(12,3)) = 7$, so the published claim fails at $n = 12$) together
  with Proposition 4 ($Z(P(n,3)) \le 8$ for every $n \ge 9$). The conjecture $Z(P(n,3)) = 8$ for
  $n \ge 13$ is not asserted here.
-/

namespace OMA.S_arxiv_2607_19412

/-- The generalized Petersen graph `P(n, k)`: `(false, i)` is the outer vertex `u_i` and
`(true, i)` the inner vertex `v_i`. -/
def petersen (n k : ℕ) : SimpleGraph (Bool × ZMod n) :=
  SimpleGraph.fromRel fun a b =>
    (a.1 = false ∧ b.1 = false ∧ b.2 = a.2 + 1) ∨
    (a.1 = false ∧ b.1 = true ∧ b.2 = a.2) ∨
    (a.1 = true ∧ b.1 = true ∧ b.2 = a.2 + k)

/-- The vertices that the color change rule turns black starting from the black set `S`. -/
inductive Forced {V : Type*} (G : SimpleGraph V) (S : Set V) : V → Prop
  | base {v : V} : v ∈ S → Forced G S v
  | force {u w : V} : Forced G S u → G.Adj u w →
      (∀ x, G.Adj u x → x ≠ w → Forced G S x) → Forced G S w

/-- `S` is a zero forcing set of `G`: starting from `S`, every vertex is eventually forced. -/
def IsZeroForcingSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v, Forced G S v

/-- The zero forcing number: the least size of a zero forcing set. -/
noncomputable def zeroForcingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ IsZeroForcingSet G (S : Set V)}

theorem main :
    zeroForcingNumber (petersen 12 3) = 7 ∧
      ∀ n, 9 ≤ n → zeroForcingNumber (petersen n 3) ≤ 8 := by
  sorry

end OMA.S_arxiv_2607_19412

import Mathlib

/-!
# On 132-avoiding permutations with an adjacency constraint

Source: https://arxiv.org/abs/2604.22135 (Nathaniel Nadler), abstract and Section 4.

Abstract of the source: We study the class of permutations in $S_n$ that simultaneously avoid
the pattern $132$ and satisfy the adjacency bound $|\pi_{i+1} - \pi_i| \le m$ for all $i$,
denoting its cardinality $A_n^{(m)}$. This combination of a global pattern restriction and a
local bounded-difference condition produces a dramatic structural collapse: whereas
unrestricted 132-avoiding permutations are counted by the Catalan numbers with exponential
growth rate 4, the adjacency constraint forces the maximum element $n$ to occupy only positions
in $\{1, 2, \ldots, m\} \cup \{n\}$. We give a complete solution for $m = 2$ [...]. We conjecture
that for every fixed $m$ the class $A_n^{(m)}$ admits a finite-state structural decomposition,
a linear recurrence with constant coefficients, and a rational generating function [...].

Formalization notes:
* A permutation of length $n$ is a permutation `π` of `Fin n`; positions and values are
  `0, …, n - 1` instead of `1, …, n`, so the maximum is the value `n - 1` and the positions
  $1, \ldots, m$ and $n$ of the source are the indices `0, …, m - 1` and `n - 1`.
* `π` avoids $132$ when there are no indices $i < j < k$ with $\pi_i < \pi_k < \pi_j$; it
  satisfies the adjacency bound for `m` when $|\pi_{i+1} - \pi_i| \le m$ for all consecutive
  indices.
* `main` is the structural statement of the abstract: for every `m`, in such a permutation the
  maximum stands in one of the first `m` positions or in the last one. The enumeration for
  `m = 2` and the conjecture for general `m` are not asserted here.
-/

namespace OMA.S_arxiv_2604_22135

/-- `π` avoids the pattern `132`: no indices `i < j < k` with `π i < π k < π j`. -/
def Avoids132 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ π i < π k ∧ π k < π j

/-- The adjacency bound `|π (i + 1) - π i| ≤ m` for all consecutive indices. -/
def AdjacencyBound {n : ℕ} (m : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < n),
    |((π ⟨i + 1, h⟩ : ℕ) : ℤ) - ((π ⟨i, Nat.lt_of_succ_lt h⟩ : ℕ) : ℤ)| ≤ m

theorem main :
    ∀ (m n : ℕ) (π : Equiv.Perm (Fin n)), Avoids132 π → AdjacencyBound m π →
      ∀ i : Fin n, (π i : ℕ) + 1 = n → (i : ℕ) < m ∨ (i : ℕ) + 1 = n := by
  sorry

end OMA.S_arxiv_2604_22135

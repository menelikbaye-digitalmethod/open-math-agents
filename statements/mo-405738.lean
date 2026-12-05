import Mathlib

/-!
# Infinite reflection subgroups of affine Coxeter groups

Source: https://mathoverflow.net/questions/405738 (P. Wegener, 2021-10-08; CC BY-SA).
Credit: @Toolbloxindex

The question assumes an irreducible affine Coxeter system of rank $n \geq 3$ and a set
of $n$ reflections $t_1,\ldots,t_n$ generating $W$ with $\langle t_1,\ldots,t_{n-2}\rangle$ finite.
Does there exist a reflection $r \in \langle t_{n-1}, t_n \rangle $ such that $\langle t_1, \ldots, t_{n-2},r \rangle$ is finite as well?

Conventions: The rank $n$ is a natural number. Mathlib's `CoxeterSystem` for a
`CoxeterMatrix` on `Fin n` gives the simple generators, and `CoxeterSystem.IsReflection`
means conjugate to a simple generator in $W$. Irreducibility is connectedness of
the simple graph of Coxeter labels other than $2$ between distinct vertices.
For a connected Coxeter graph, affine type is the positive semidefinite and
singular condition on the real Coxeter Gram matrix with entries
$-\cos(\pi/m_{ij})$, using $-1$ for an infinite label, encoded as $0$ in Mathlib.
The generating set is indexed by an embedding from `Fin n` into $W$, with
index $i$ representing $t_{i+1}$. The first $n-2$ indices satisfy $i+2<n$,
and the last two satisfy $n\le i+2$. Generated subgroups are given by
`Subgroup.closure`, and finiteness is `Finite` of the subgroup's carrier type.

Not stated here: The type $\widetilde{A}_2$ example, the infinite-dihedral criterion,
and the reformulation in terms of excluding infinite dihedral subgroups.
-/

namespace OMA.S_mo_405738

universe u

/-- The simple graph underlying the Coxeter diagram. -/
def coxeterGraph {n : ℕ} (M : CoxeterMatrix (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j => M i j ≠ 2)

/-- The real Gram matrix of the standard geometric representation of a Coxeter system. -/
noncomputable def coxeterGram {n : ℕ} (M : CoxeterMatrix (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if M i j = 0 then -1 else -Real.cos (Real.pi / (M i j : ℝ))

theorem main :
    ∀ (n : ℕ) (_ : 3 ≤ n) (W : Type u) [Group W]
      (M : CoxeterMatrix (Fin n)) (cs : CoxeterSystem M W)
      (_ : (coxeterGraph M).Connected)
      (_ : (coxeterGram M).PosSemidef ∧ (coxeterGram M).det = 0)
      (t : Fin n ↪ W) (_ : ∀ i, cs.IsReflection (t i))
      (_ : Subgroup.closure (Set.range t) = ⊤)
      (_ : Finite (Subgroup.closure (t '' {i | (i : ℕ) + 2 < n}))),
      ∃ r : W, cs.IsReflection r ∧
        r ∈ Subgroup.closure (t '' {i | n ≤ (i : ℕ) + 2}) ∧
        Finite (Subgroup.closure (insert r (t '' {i | (i : ℕ) + 2 < n}))) := by
  sorry

end OMA.S_mo_405738

import Mathlib

/-!
# A digraph on permutations: Hamiltonian paths of P_4 close up

Source: https://mathoverflow.net/questions/203562
Credit: @marcusbuffett

Question (MathOverflow 203562, 2015). A finite sequence of distinct reals of length `n`
determines a linear order of `{1, …, n}` by mapping position to rank. The digraph `P_n` has the
linear orders of `{1, …, n}` as vertices, with an arrow from `v` to `w` exactly when the
permutation (pattern) of the terminal length `n - 1` subsequence of `v` equals the permutation of
the initial length `n - 1` subsequence of `w`. The asker verified by exhaustive computation that
every Hamiltonian path of `P_4` starting at `v = (1, 2, 3, 4)` extends to a Hamiltonian cycle,
and asks whether this observation follows from a known theorem.

`main` states the observation: in `P_4`, the last vertex of every Hamiltonian path starting at
`(1, 2, 3, 4)` has an arrow back to `(1, 2, 3, 4)`.

Conventions:
* Positions and ranks are `Fin 4`; a vertex is a permutation `v : Equiv.Perm (Fin 4)` sending a
  position to its rank, so `(1, 2, 3, 4)` is the identity `1`.
* Two subsequences have the same permutation exactly when corresponding entries compare the
  same way, so `Arrow v w` says that `v` at positions `1, 2, 3` is order-isomorphic to `w` at
  positions `0, 1, 2`.
* A Hamiltonian path is a duplicate-free list of all `24` vertices in which consecutive vertices
  are joined by arrows.
-/

namespace OMA.S_mo_203562

/-- The arrow relation of `P_4`: the terminal length-3 pattern of `v` equals the initial
length-3 pattern of `w`. -/
def Arrow (v w : Equiv.Perm (Fin 4)) : Prop :=
  ∀ i j : Fin 3, v i.succ < v j.succ ↔ w i.castSucc < w j.castSucc

/-- Every Hamiltonian path of `P_4` starting at `(1, 2, 3, 4)` extends to a Hamiltonian cycle. -/
theorem main : ∀ p : List (Equiv.Perm (Fin 4)), p.Nodup →
    p.length = Fintype.card (Equiv.Perm (Fin 4)) → p.head? = some 1 → p.IsChain Arrow →
    ∀ v ∈ p.getLast?, Arrow v 1 := by
  sorry

end OMA.S_mo_203562

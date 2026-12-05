import Mathlib

/-!
# Largest rank-selected Möbius function of a product of chains

Source: https://mathoverflow.net/questions/448180
Credit: @zarnab222-dev

The question recalls, for the boolean algebra B_n (equivalently, permutations of an n-element set): the answer goes
back to Niven and de Bruijn, who showed that the maximum (of the number of permutations with descent set S, over
S inside {1, ..., n-1}) is achieved by S = {1,3,5,...} and by S = {2,4,6,...} (intersected with {1, ..., n-1}).
This states the case 1 <= n <= 6 of that result: for every S inside {1, ..., n-1}, the number of permutations with
descent set S is at most the number with descent set the odd positions, and at most the number with descent set
the even positions. Permutations of {0, ..., n-1} are the lists (List.range n).permutations' (Mathlib's structurally recursive list of all permutations, each exactly once); position i (1-indexed,
1 <= i <= n-1) is a descent of a list l when l_(i-1) > l_i in 0-indexed entries.
-/

namespace OMA.S_mo_448180

/-- The descent set of a list, as a set of positions in `1, ..., n-1`. -/
def descSet (n : ℕ) (l : List ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n - 1)).filter (fun i => l.getD i 0 < l.getD (i - 1) 0)

/-- The number of permutations of `{0, ..., n-1}` with descent set `S`. -/
def beta (n : ℕ) (S : Finset ℕ) : ℕ :=
  ((List.range n).permutations'.filter (fun l => decide (descSet n l = S))).length

theorem main : ∀ n ∈ Finset.Icc 1 6, ∀ S ∈ (Finset.Icc 1 (n - 1)).powerset,
    beta n S ≤ beta n ((Finset.Icc 1 (n - 1)).filter Odd) ∧
      beta n S ≤ beta n ((Finset.Icc 1 (n - 1)).filter Even) := by
  sorry

end OMA.S_mo_448180

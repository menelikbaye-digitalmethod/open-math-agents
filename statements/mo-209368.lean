import Mathlib

/-!
# Counting vertex-permutations of a finite tree which rip all edges

Source: https://mathoverflow.net/questions/209368
Credit: @zarnab222-dev

This states the cases 1 <= n <= 7 of an identity asserted in the question. For the path
(Dynkin diagram of type A) on n vertices with edges {i, i+1}, the ripping polynomial
R(n) = sum_k alpha_k t^k counts permutations preserving exactly k edges, and the question says:
Interestingly, we have R'(n) = 2(n-1)(n-1)!, so that the mean number of non-ripped edges is 2 - 2/n.
R'(n) is the derivative evaluated at t = 1, that is sum_k k alpha_k, which is the total over all
permutations sigma of the number of path edges {i, i+1} whose image {sigma i, sigma (i+1)} is again
an edge. Stated here: that total equals 2(n-1)(n-1)! for every n with 1 <= n <= 7. Vertices are
0, ..., n-1 (as Fin n), so the path edges are the pairs of values differing by one.
-/

namespace OMA.S_mo_209368

/-- The number of edges `{i, i+1}` of the path on `Fin n` that `σ` maps onto an edge. -/
def preserved {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p =>
    p.1.val + 1 = p.2.val ∧
      ((σ p.1).val + 1 = (σ p.2).val ∨ (σ p.2).val + 1 = (σ p.1).val))).card

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 7 →
    ∑ σ : Equiv.Perm (Fin n), preserved σ = 2 * (n - 1) * Nat.factorial (n - 1) := by
  sorry

end OMA.S_mo_209368

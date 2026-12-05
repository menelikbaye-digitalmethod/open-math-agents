import Mathlib

/-!
# Hyper-degree sequences: How to count them and how to construct hyper-graphs from them?

Source: https://mathoverflow.net/questions/369051
Credit: @yhay81

Consider a `k`-uniform hypergraph on `n` nodes, a family of `k`-subsets of `[n]` (the
hyperedges), and let `a_i` be the number of hyperedges that contain node `i`. The question says
that obviously `a_i ≤ (n-1 choose k-1)`, and that, as the handshaking lemma gives
`∑ a_i ≡ 0 (mod 2)` for `k = 2`, the asker assumes that `∑ a_i ≡ 0 (mod k)` for all `k`. It then
asks for algorithms to recognise hyper-degree sequences and for their asymptotic proportion.

Stated here are the two claims about degrees: for every `k`-uniform hypergraph on the nodes
`Fin n`, each degree is at most `(n-1 choose k-1)`, and `k` divides the sum of the degrees. The
algorithmic and counting questions are not stated.
-/

namespace OMA.S_mo_369051

theorem main :
    ∀ (n k : ℕ) (E : Finset (Finset (Fin n))), (∀ e ∈ E, e.card = k) →
      (∀ i : Fin n, (E.filter (fun e => i ∈ e)).card ≤ (n - 1).choose (k - 1)) ∧
      k ∣ ∑ i : Fin n, (E.filter (fun e => i ∈ e)).card := by
  sorry

end OMA.S_mo_369051

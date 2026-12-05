import Mathlib

/-!
# Ramsey numbers R(H, K_n) for connected H with few excess edges

Source: https://arxiv.org/abs/2202.10388

Credit: @max-otc

Conjecture: for every k ≥ 1, if H is a connected graph with e(H) - v(H) ≤ C(k+1,2) - 2,
then R(H, K_n) = O(n^k) as n → ∞.
Conventions: H is a simple graph on Fin m. R(H,K_n) is the least N such that every graph G on
Fin N contains H as a (not necessarily induced) subgraph or has an independent set of size n.
The difference e(H) - v(H) is computed in ℤ. The claim is stated for all k ≥ 1.
-/

namespace OMA.S_arxiv_2202_10388

/-- The Ramsey number R(H, K_n): least N such that every graph on Fin N contains a copy of H
(injective homomorphism) or its complement contains an n-clique. -/
noncomputable def ramsey {m : ℕ} (H : SimpleGraph (Fin m)) (n : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ G : SimpleGraph (Fin N),
    (∃ f : Fin m → Fin N, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
    ∃ s : Finset (Fin N), Gᶜ.IsNClique n s}

theorem main : ∀ k : ℕ, 1 ≤ k → ∀ (m : ℕ) (H : SimpleGraph (Fin m)), H.Connected →
    ((H.edgeSet.ncard : ℤ) - (m : ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2) →
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (ramsey H n : ℝ)) (fun n : ℕ => (n : ℝ) ^ k) := by
  sorry

end OMA.S_arxiv_2202_10388

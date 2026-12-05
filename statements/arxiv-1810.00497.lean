import Mathlib

namespace OMA.S_arxiv_1810_00497

/-- An IN-tuple admits arbitrarily large finite sets of times on which any
choice of coordinate neighborhoods can be realized by one orbit. -/
def IsINTuple {X : Type*} [TopologicalSpace X] {n : ℕ}
    (T : X → X) (x : Fin n → X) : Prop :=
  ∀ U : Fin n → Set X, (∀ i, IsOpen (U i)) → (∀ i, x i ∈ U i) →
    ∀ k : ℕ, ∃ J : Finset ℕ, k ≤ J.card ∧
      ∀ f : ℕ → Fin n, ∃ y : X, ∀ t ∈ J, T^[t] y ∈ U (f t)

/-- Proposition 2.6(d), IN case, of Ľubomír Snoha, Xiangdong Ye and Ruifeng
Zhang, *Topology and topological sequence entropy*
(https://arxiv.org/abs/1810.00497). A dynamical map and each positive power
have the same IN-tuples. -/
theorem main :
    ∀ (X : Type*) [TopologicalSpace X] (n : ℕ) (T : X → X) (x : Fin n → X)
      (m : ℕ), 0 < m → (IsINTuple T x ↔ IsINTuple (T^[m]) x) := by
  sorry

end OMA.S_arxiv_1810_00497

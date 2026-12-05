import OMAStatements.S_erdos_585
import Mathlib

/-!
In a layered bipartite graph, each left vertex chooses one right vertex per
layer. A pair of twin cycles gives a balanced 4-regular bipartite subgraph.
Its right vertices must all be fourfold collisions. At a suitable middle
layer, the low-layer collision bound, the one-choice condition in the middle,
and the small high-layer capacity together exclude such a subgraph.
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_585_R2
open OMA.S_erdos_585 Filter Asymptotics

/-- A finite certificate excluding twin cycles, in terms of bucket assignments. -/
def H1 : Prop := ∀ (n N M t : ℕ) (u : Fin N ↪ Fin n) (v : Fin M ↪ Fin n),
  (∀ a b, u a ≠ v b) → ∀ (f : Fin N → Fin t → Fin M) (ℓ : Fin M → Fin t),
  (∀ a i, ℓ (f a i) = i) →
  (∀ A : Finset (Fin N), A.Nonempty → ∃ j : ℕ,
    2 * (Finset.univ.filter (fun b : Fin M => (ℓ b).val < j ∧
      4 ≤ (A.filter fun a => f a (ℓ b) = b).card)).card ≤ A.card ∧
    8 * (Finset.univ.filter (fun b : Fin M => j < (ℓ b).val)).card ≤ A.card) →
  N * t ≤ maxEdges n

/-- Finite incidence tables of logarithmic-logarithmic depth, with the collision/capacity
bounds. This is a statement about assignments to buckets, not graph cycles. -/
def H2 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
  ∃ (N M t : ℕ) (u : Fin N ↪ Fin n) (v : Fin M ↪ Fin n),
    (∀ a b, u a ≠ v b) ∧ ∃ (f : Fin N → Fin t → Fin M) (ℓ : Fin M → Fin t),
    (∀ a i, ℓ (f a i) = i) ∧
    (∀ A : Finset (Fin N), A.Nonempty → ∃ j : ℕ,
      2 * (Finset.univ.filter (fun b : Fin M => (ℓ b).val < j ∧
        4 ≤ (A.filter fun a => f a (ℓ b) = b).card)).card ≤ A.card ∧
      8 * (Finset.univ.filter (fun b : Fin M => j < (ℓ b).val)).card ≤ A.card) ∧
    c * n * Real.log (Real.log n) ≤ (N : ℝ) * t

/-- The conjecture's recorded upper bound. -/
def H3 : Prop := ∃ C : ℝ, (fun n : ℕ => (maxEdges n : ℝ)) =O[atTop]
  (fun n : ℕ => (n : ℝ) * Real.log n ^ C)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_585.main := by
  intro h ⟨c, hc, ht⟩ hh
  refine ⟨⟨c, hc, ?_⟩, hh⟩
  filter_upwards [ht] with n hn
  obtain ⟨N,M,t,u,v,hu,f,ℓ,hℓ,hcol,hn⟩ := hn
  exact hn.trans (by exact_mod_cast h n N M t u v hu f ℓ hℓ hcol)

end OMA.R_erdos_585_R2

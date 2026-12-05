import Mathlib

/-!
# A relabeling-invariant distance for finite simple graphs

Source: https://mathoverflow.net/questions/156501
Credit: @romechenko

The Bunke–Shearer distance uses the maximum order of a common induced
subgraph. The separate equivariance question asks whether an isomorphism
can be selected naturally under independent relabelings.
-/

namespace OMA.S_mo_156501

def HasCommonInducedGraph {m n : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∃ (g : Fin r ↪ Fin m) (h : Fin r ↪ Fin n),
    ∀ i j : Fin r, G.Adj (g i) (g j) ↔ H.Adj (h i) (h j)

noncomputable def largestCommonOrder {m n : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((Finset.Iic (min m n)).filter (HasCommonInducedGraph G H)).sup id

noncomputable def graphDistance {m n : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) : ℝ :=
  if max m n = 0 then 0 else 1 - (largestCommonOrder G H : ℝ) / (max m n : ℝ)

/-- A choice natural under independent relabelings has to commute with every
pair of automorphisms of the input graphs. -/
def HasNaturalIsoChoice (n : ℕ) : Prop :=
  ∃ choose : (G H : SimpleGraph (Fin n)) → Nonempty (G ≃g H) → (G ≃g H),
    ∀ (G H : SimpleGraph (Fin n)) (w : Nonempty (G ≃g H))
      (a : G ≃g G) (b : H ≃g H) (v : Fin n),
      choose G H w (a v) = b (choose G H w v)

/-- The common induced subgraph formula gives a parameter-free distance on
isomorphism classes. Symmetric inputs obstruct a uniformly natural choice
of a specific isomorphism. -/
theorem main :
    (∀ {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      0 ≤ graphDistance G H ∧ graphDistance G H ≤ 1 ∧
      graphDistance G H = graphDistance H G ∧
      (graphDistance G H = 0 ↔ Nonempty (G ≃g H))) ∧
    (∀ {m n k : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
      (J : SimpleGraph (Fin k)),
      graphDistance G J ≤ graphDistance G H + graphDistance H J) ∧
    (∀ {m m' n n' : ℕ} (G : SimpleGraph (Fin m)) (G' : SimpleGraph (Fin m'))
      (H : SimpleGraph (Fin n)) (H' : SimpleGraph (Fin n')),
      (G ≃g G') → (H ≃g H') → graphDistance G H = graphDistance G' H') ∧
    (∀ n : ℕ, 2 ≤ n → ¬ HasNaturalIsoChoice n) := by
  sorry

end OMA.S_mo_156501

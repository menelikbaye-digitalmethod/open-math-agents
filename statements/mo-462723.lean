import Mathlib

namespace OMA.S_mo_462723

/-- Cluster graphs: the relation of being equal or joined by an edge is transitive. -/
def Cluster {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ x y z, x = y ∨ G.Adj x y → y = z ∨ G.Adj y z → x = z ∨ G.Adj x z

/-- A graph is rigid if every graph automorphism fixes all vertices. -/
def Rigid {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ e : G ≃g G, ∀ x, e x = x

noncomputable def rigidShare (n : ℕ) : ℝ :=
  (({G : SimpleGraph (Fin n) | Cluster G ∧ Rigid G}).ncard : ℝ) /
    (({G : SimpleGraph (Fin n) | Cluster G}).ncard : ℝ)

noncomputable def classCount (n : ℕ) : ℕ :=
  ({G : SimpleGraph (Fin n) | Cluster G}).ncard

/-- A natural graph class in which asymmetry is not typical: the labeled
cluster graphs (equivalently, the graphs of set partitions). Their precise
limiting proportion of asymmetric members is zero. -/
theorem main : (∀ n, ∃ G : SimpleGraph (Fin n), Cluster G) ∧
    Filter.Tendsto rigidShare Filter.atTop (nhds 0) ∧
    (∀ k, k.factorial ≤ classCount (k + k)) := by
  sorry

end OMA.S_mo_462723

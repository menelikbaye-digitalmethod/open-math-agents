import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_356093

/-- An undirected multigraph is specified by the endpoints of each labelled
edge. Distinct labels can join the same pair of vertices. -/
def ConnectedBy {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (S : Finset (Fin m)) (a b : Fin n) : Prop :=
  Relation.ReflTransGen (fun u v =>
    ∃ e ∈ S, ends e = (u, v) ∨ ends e = (v, u)) a b

noncomputable def bridgeCount {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (S : Finset (Fin m)) (a b : Fin n) : ℕ := by
  classical
  exact (S.filter fun e => ConnectedBy ends S a b ∧
    ¬ ConnectedBy ends (S.erase e) a b).card

/-- Independent sampling with probability one half is uniform on edge subsets. -/
noncomputable def expectedBridgeCount {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (a b : Fin n) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
    (bridgeCount ends S a b : ℝ)) / (2 : ℝ) ^ m

/-- MathOverflow 356093. Is there a uniform sublinear bound, in the number of
vertices, on the expected number of bridges separating the given pair? -/
theorem main :
    ∃ g : ℕ → ℝ, Tendsto (fun n : ℕ => g n / (n : ℝ)) atTop (𝓝 0) ∧
      ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n) (a b : Fin n),
        expectedBridgeCount ends a b ≤ g n := by
  sorry

end OMA.S_mo_356093

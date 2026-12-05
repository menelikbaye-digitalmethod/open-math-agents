import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1

/-! A smooth structure on a manifold homeomorphic to the sphere can be
transported to an atlas on the underlying topological sphere. The two inputs
classify such atlases in the odd and even dimensions of the parent statement.
Wang and Xu treat the odd-dimensional list. The even-dimensional list appears
in Behrens, Hill, Hopkins and Mahowald, Corollary 1.3. -/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H3_R1

open Metric PoincareConjecture Set
open scoped Manifold ContDiff ContinuousMap

def H1 : Prop :=
  ∀ n ∈ ({1, 3, 5, 61} : Set ℕ),
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    let standard : ChartedSpace (EuclideanSpace ℝ (Fin n)) S := inferInstance
    ∀ c : ChartedSpace (EuclideanSpace ℝ (Fin n)) S,
      (letI := c; IsManifold (𝓡 n) ∞ S) →
      Nonempty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 n) (𝓡 n) S _ c S _ standard ∞)

def H2 : Prop :=
  ∀ n ∈ ({2, 6, 12, 56} : Set ℕ),
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    let standard : ChartedSpace (EuclideanSpace ℝ (Fin n)) S := inferInstance
    ∀ c : ChartedSpace (EuclideanSpace ℝ (Fin n)) S,
      (letI := c; IsManifold (𝓡 n) ∞ S) →
      Nonempty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 n) (𝓡 n) S _ c S _ standard ∞)

/-- Use an explicit intermediate atlas, since its carrier can also appear
as the target with a different atlas. -/
lemma via_common_atlas {n : ℕ} {P M N : Type*}
    [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [targetChart : ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (c : ChartedSpace (EuclideanSpace ℝ (Fin n)) P)
    (f : letI := c; P ≃ₘ⟮𝓡 n, 𝓡 n⟯ M)
    (g : Nonempty (letI := c; P ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)) :
    Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) := by
  let _ := c
  exact g.map fun d => f.symm.trans d

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1.H3 := by
  intro odd even n hn M _ _ _ _ _ _ S h
  obtain ⟨e⟩ := h
  let standard : ChartedSpace (EuclideanSpace ℝ (Fin n)) S := inferInstance
  apply (OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1.sphere_diffeomorph_iff_local_section
    (OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1.positive_of_known_dimension hn)).mp
  obtain ⟨c, hc, ⟨f⟩⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1.transport_smooth_atlas (n := n) e.symm
  refine via_common_atlas (n := n) (N := S) (targetChart := standard) c f ?_
  have cases_n : n ∈ ({1, 3, 5, 61} : Set ℕ) ∨ n ∈ ({2, 6, 12, 56} : Set ℕ) := by
    simp only [SmoothTrueValues, Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢
    tauto
  exact cases_n.elim (fun hodd => odd n hodd c hc) (fun heven => even n heven c hc)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H3_R1

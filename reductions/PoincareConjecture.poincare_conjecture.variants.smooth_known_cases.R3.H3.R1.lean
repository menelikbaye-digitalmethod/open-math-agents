import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3

/-! Split angular isotopy into a statement on a sphere and a radial extension
lemma in Euclidean space. In H1 the maps f and g and their isotopies are
ambient representatives, with inverse and norm conditions only on the sphere.
The mapping class theorem of Cerf and the vanishing of the homotopy sphere
groups in Wang and Xu, Corollary 1.15, concern this first step. H2 is
independent of the dimension list and has no classification hypothesis. -/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1

open Set
open scoped ContDiff

def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({6, 12, 56, 61} : Set ℕ) →
    let E := EuclideanSpace ℝ (Fin n)
    ∀ f g : E → E,
      (∀ u, ‖u‖ = 1 →
        ‖f u‖ = 1 ∧ ‖g u‖ = 1 ∧ g (f u) = u ∧ f (g u) = u ∧
        ContDiffAt ℝ ∞ f u ∧ ContDiffAt ℝ ∞ g u) →
      ∃ (a : E ≃ₗᵢ[ℝ] E) (F G : ℝ × E → E),
        (∀ u, ‖u‖ = 1 → F (0,u) = a u ∧ F (1,u) = f u) ∧
        (∀ s u, ‖u‖ = 1 →
          ‖F (s,u)‖ = 1 ∧ ‖G (s,u)‖ = 1 ∧
          G (s,F (s,u)) = u ∧ F (s,G (s,u)) = u) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ u, ‖u‖ = 1 →
          ContDiffAt ℝ ∞ F (s,u) ∧ ContDiffAt ℝ ∞ G (s,u))

def H2 : Prop :=
  ∀ n : ℕ,
    let E := EuclideanSpace ℝ (Fin n)
    ∀ F G : ℝ × E → E,
      (∀ s u, ‖u‖ = 1 →
        ‖F (s,u)‖ = 1 ∧ ‖G (s,u)‖ = 1 ∧
        G (s,F (s,u)) = u ∧ F (s,G (s,u)) = u) →
      (∀ s ∈ Icc (0:ℝ) 1, ∀ u, ‖u‖ = 1 →
        ContDiffAt ℝ ∞ F (s,u) ∧ ContDiffAt ℝ ∞ G (s,u)) →
      ∃ A : ℝ → E ≃ E,
        (∀ s (r : ℝ), 0 ≤ r → ∀ x, A s (r • x) = r • A s x) ∧
        (∀ s u, ‖u‖ = 1 → A s u = F (s,u)) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ u, ‖u‖ = 1 →
          ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s,u) ∧
          ContDiffAt ℝ ∞ (fun z : ℝ × E => (A z.1).symm z.2) (s,u))

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3.H3 := by
  intro sphereIsotopy radialExtension n hn E t _ norm_t smooth_t _
  have norm_inv (x : EuclideanSpace ℝ (Fin n)) : ‖t.symm x‖ = ‖x‖ := by
    simpa only [t.apply_symm_apply] using (norm_t (t.symm x)).symm
  obtain ⟨a, F, G, endpoints, inv, smooth⟩ :=
    sphereIsotopy n hn t t.symm (fun u hu =>
      ⟨(norm_t u).trans hu, (norm_inv u).trans hu,
       t.symm_apply_apply u, t.apply_symm_apply u, smooth_t u hu⟩)
  obtain ⟨A, hom, onSphere, regular⟩ := radialExtension n F G inv smooth
  refine ⟨a, A, hom, ?_, ?_, regular⟩
  · intro s _ u hu
    rw [onSphere s u hu]
    exact (inv s u hu).1
  · intro u hu
    exact ⟨(onSphere 0 u hu).trans (endpoints u hu).1,
           (onSphere 1 u hu).trans (endpoints u hu).2⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1

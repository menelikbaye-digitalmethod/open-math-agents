import Mathlib
/-! # Correspondence between Riemannian metrics and Euclidean embeddings
https://mathoverflow.net/questions/374097

For the real line, a metric is given by its positive coefficient in front of dx².
Use the compact-open C¹ topology on smooth embeddings and the compact-open C⁰
topology on smooth metrics. -/
namespace OMA.S_mo_374097
noncomputable section
open scoped ContDiff
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
structure Emb (n : ℕ) where
  f : ℝ → E n
  smooth : ContDiff ℝ ∞ f
  emb : Topology.IsEmbedding f
  regular : ∀ x, deriv f x ≠ 0
structure Metric where
  coeff : ℝ → ℝ
  smooth : ContDiff ℝ ∞ coeff
  pos : ∀ x, 0 < coeff x

def jet {n} (e : Emb n) : C(ℝ, E n) × C(ℝ, E n) :=
  (⟨e.f, e.smooth.continuous⟩, ⟨deriv e.f, e.smooth.continuous_deriv (by simp)⟩)
def field (g : Metric) : C(ℝ, ℝ) := ⟨g.coeff, g.smooth.continuous⟩
instance {n} : TopologicalSpace (Emb n) := .induced jet inferInstance
instance : TopologicalSpace Metric := .induced field inferInstance

theorem main : ∀ n : ℕ, 0 < n → ∃ P : Emb n → Metric, Continuous P ∧
    ∀ e x, (P e).coeff x = inner ℝ (deriv e.f x) (deriv e.f x) := by sorry
end
end OMA.S_mo_374097

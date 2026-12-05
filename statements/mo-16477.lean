import Mathlib

namespace OMA.S_mo_16477

open Bundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

theorem main : ∀ (cov : CovariantDerivative I E (fun x : M => TangentSpace I x)),
    cov.IsMetricCompatible → cov.torsion = 0 →
    ∀ (ι : Type*) (e : ∀ x : M, Module.Basis ι ℝ (TangentSpace I x)) (x : M),
    (∀ i, MDiffAt (T% (fun y : M => e y i)) x) →
    (∀ i j, (fun y => inner ℝ (e y i) (e y j)) =ᶠ[𝓝 x]
      (fun _ => inner ℝ (e x i) (e x j))) →
    ∀ i j k,
    let C := fun a b c : ι => inner ℝ
      (VectorField.mlieBracket I (fun y => e y a) (fun y => e y b) x) (e x c)
    inner ℝ (cov (fun y => e y j) x (e x i)) (e x k) =
      (C i j k - C i k j - C j k i) / 2 := by
  sorry

end OMA.S_mo_16477

import Mathlib
/-! # Embeddings of the configuration space into the phase space of integrable systems
https://mathoverflow.net/questions/273402

In local cotangent coordinates, the tangent of the zero section is the horizontal subspace;
at a regular point the tangent to an integral fiber is the kernel of the differential.
Their transversality is precisely regularity of the restricted integral map.
It is not forced: in the canonical angle-action cylinder T*(ℝ/ℤ) = (ℝ/ℤ) × ℝ,
with form dq ∧ dp, the entire zero section can itself be a regular Liouville torus.
Smoothness and derivatives on this cylinder are expressed on its angle cover, a local
diffeomorphism. In one degree of freedom involution imposes no pairwise conditions. -/
namespace OMA.S_mo_273402
open scoped ContDiff
abbrev V (n : ℕ) := Fin n → ℝ
def z (q : UnitAddCircle) : UnitAddCircle × ℝ := (q, 0)
def liftH (H : UnitAddCircle × ℝ → ℝ) (x : ℝ × ℝ) := H ((x.1 : UnitAddCircle), x.2)
theorem main : (∀ (n : ℕ) (F : V n × V n → V n) (q : V n), DifferentiableAt ℝ F (q,0) →
    Function.Surjective (fderiv ℝ F (q,0)) →
    ((LinearMap.range (LinearMap.inl ℝ (V n) (V n)) ⊔ LinearMap.ker (fderiv ℝ F (q,0)).toLinearMap = ⊤) ↔
      Function.Surjective (fderiv ℝ (fun u => F (u,0)) q))) ∧
    ∃ H : UnitAddCircle × ℝ → ℝ, ContDiff ℝ ∞ (liftH H) ∧
    (∀ x, Function.Surjective (fderiv ℝ (liftH H) x)) ∧
    H ⁻¹' ({0} : Set ℝ) = Set.range z ∧
    (∀ q : ℝ, ¬ Function.Surjective (deriv (fun u : ℝ => H (z (u : UnitAddCircle))) q • (id : ℝ → ℝ))) := by sorry
end OMA.S_mo_273402

import Mathlib
/-! # Riemannian and symplectic musical maps on a cotangent bundle
Source: https://mathoverflow.net/questions/371128

Pointwise formulation in the Levi-Civita horizontal/vertical splitting of the
cotangent bundle, identifying covectors with vectors by the base metric.
The Sasaki metric is the product metric; the canonical symplectic form has
convention ω((v,w),(a,b)) = <v,b> - <w,a>.
The identities give both flat and sharp relations (the latter expressed by
unique representing vectors), and the Hamiltonian/gradient relation.
-/
namespace OMA.S_mo_371128
 theorem main : ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V],
  let G : V × V → V × V → ℝ := fun x y => inner ℝ x.1 y.1 + inner ℝ x.2 y.2
  let ω : V × V → V × V → ℝ := fun x y => inner ℝ x.1 y.2 - inner ℝ x.2 y.1
  let J : V × V → V × V := fun x => (-x.2, x.1)
  (∀ x, J (J x) = -x) ∧
  (∀ x y, ω x y = G (J x) y) ∧
  (∀ x y, G x y = ω (-J x) y) ∧
  (∀ x y, G (J x) (J y) = G x y) ∧
  (∀ (α : V × V → ℝ) (g : V × V), (∀ y, α y = G g y) →
    (∀ y, ω (-J g) y = α y) ∧ (∀ X, (∀ y, ω X y = α y) → X = -J g)) := by sorry
end OMA.S_mo_371128

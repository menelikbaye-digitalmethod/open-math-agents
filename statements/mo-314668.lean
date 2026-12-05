import Mathlib

/-! Third cohomology of Lie algebras and obstructions — https://mathoverflow.net/questions/314668 -/
namespace OMA.S_mo_314668

variable {K G : Type*} [Field K] [LieRing G] [LieAlgebra K G]

def Closed (w : G →ₗ[K] G →ₗ[K] K) : Prop :=
  ∀ x y z, w x ⁅y,z⁆ + w y ⁅z,x⁆ + w z ⁅x,y⁆ = 0

def extBracket (w : G →ₗ[K] G →ₗ[K] K) (x y : G × K) : G × K :=
  (⁅x.1,y.1⁆, w x.1 y.1)

def IsExtension (b : (G × K) →ₗ[K] (G × K) →ₗ[K] (G × K)) : Prop :=
  (∀ x y, (b x y).1 = ⁅x.1,y.1⁆) ∧ (∀ a y, b (0,a) y = 0) ∧
  (∀ a y, b y (0,a) = 0) ∧ (∀ x, b x x = 0) ∧
  (∀ x y z, b x (b y z) + b y (b z x) + b z (b x y) = 0)
def shear (f : G →ₗ[K] K) (x : G × K) : G × K := (x.1, x.2 + f x.1)

/-- Every scalar-valued 2-cocycle integrates to a central extension; consequently
there is no obstruction here supplied by degree-three scalar cohomology. -/
theorem main :
    ∀ (K G : Type*) [Field K] [LieRing G] [LieAlgebra K G],
    (∀ w : G →ₗ[K] G →ₗ[K] K, (∀ x, w x x = 0) → Closed w →
      ∃ b, IsExtension b ∧ ∀ x y, b x y = extBracket w x y) ∧
    (∀ b : (G × K) →ₗ[K] (G × K) →ₗ[K] (G × K), IsExtension b →
      ∃! w : G →ₗ[K] G →ₗ[K] K,
        (∀ x, w x x = 0) ∧ Closed w ∧ ∀ x y, b x y = extBracket w x y) ∧
    (∀ (w v : G →ₗ[K] G →ₗ[K] K) (f : G →ₗ[K] K),
      (∀ x y, shear f (extBracket w x y) = extBracket v (shear f x) (shear f y)) ↔
      ∀ x y, v x y = w x y + f ⁅x,y⁆) ∧
    (∀ (w : G →ₗ[K] G →ₗ[K] K), (∀ x, w x x = 0) → Closed w →
      ¬ (¬ ∃ b, IsExtension b ∧ ∀ x y, b x y = extBracket w x y)) := by sorry

end OMA.S_mo_314668

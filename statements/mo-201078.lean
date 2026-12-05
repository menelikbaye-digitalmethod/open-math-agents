import Mathlib

/-! # Deformations of associative algebras and Hochschild cohomology
Source: https://mathoverflow.net/questions/201078

The proposed classification by Hochschild classes, when equivalence means
isomorphism of the resulting deformed algebras (not a fixed identification
with the given lower-order deformation). This formulation asks whether two
extensions are equivalent exactly when their last coefficients differ by a
Hochschild coboundary. It is false, already for a one-dimensional algebra
with zero original multiplication. All changes of variables below reduce to
the identity modulo h; they are invertible over the truncated polynomial ring
because their constant coefficient is the identity.
-/
namespace OMA.S_mo_201078

abbrev Cochain (F A : Type*) [Field F] [AddCommGroup A] [Module F A] :=
  A →ₗ[F] A →ₗ[F] A

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A]

/-- Coefficientwise associativity modulo h^(n+1). -/
def AssocThrough (n : ℕ) (m : ℕ → Cochain F A) : Prop :=
  ∀ d ≤ n, ∀ a b c : A,
    ∑ i ∈ Finset.range (d+1), (m i) ((m (d-i)) a b) c =
    ∑ i ∈ Finset.range (d+1), (m i) a ((m (d-i)) b c)

/-- The image of the Hochschild differential on one-cochains (sign immaterial). -/
def Coboundary (m z : Cochain F A) : Prop :=
  ∃ f : A →ₗ[F] A, ∀ a b, z a b = f (m a b) - m (f a) b - m a (f b)

/-- The coefficient equations g(m(a,b)) = p(g(a),g(b)), modulo h^(n+1). -/
def Intertwines (n : ℕ) (m p : ℕ → Cochain F A) (g : ℕ → A →ₗ[F] A) : Prop :=
  ∀ d ≤ n, ∀ a b : A,
    ∑ i ∈ Finset.range (d+1), g i ((m (d-i)) a b) =
    ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d-i+1),
      (p (d-i-j)) (g i a) (g j b)

/-- Isomorphisms inducing the identity on the original algebra. -/
def Equivalent (n : ℕ) (m p : ℕ → Cochain F A) : Prop :=
  ∃ g : ℕ → A →ₗ[F] A, g 0 = LinearMap.id ∧ Intertwines n m p g

/-- Proposed extension of the first-order classification to arbitrary order,
under equivalence of the resulting deformed algebras. -/
theorem main :
    ∀ (F A : Type) [Field F] [AddCommGroup A] [Module F A]
      (k : ℕ) (m p : ℕ → Cochain F A),
      (∀ a b, m 0 a b = m 0 b a) →
      AssocThrough (k+1) m → AssocThrough (k+1) p →
      (∀ i, i ≤ k → m i = p i) →
      (Equivalent (k+1) m p ↔ Coboundary (m 0) (p (k+1) - m (k+1))) := by sorry

end OMA.S_mo_201078

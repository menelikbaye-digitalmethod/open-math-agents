import Mathlib

/-!
# Odd complex K-theory using the circle

Source: https://mathoverflow.net/questions/378699 (geometricK, 2020-12-11; CC BY-SA).
Credit: @Toolbloxindex

For each compact Hausdorff space, characterize the image of reduced degree-zero complex K-theory of the one-point compactification of the product with the real line under pullback to the product with the unit circle. “Question: Can we say that an element of $\tilde{K}^0((X\times\mathbb{R})^+)$ is a difference of vector bundles $E$ and $F$ over $X\times S^1$ such that $E$ and $F$ are trivial over $X\times\{1\}$ and the virtual vector bundle $E-F$ has virtual dimension $0$ over $X\times\{1\}$?”

Conventions: The base space has arbitrary type universe and may be empty. Mathlib's real and complex fields, complex unit Circle, product topology and OnePoint are used. The map from the product with the circle sends the slice at 1 to infinity and uses stereographic projection with real coordinate im(z)/(1 - re(z)) off the slice. Finite-dimensional complex bundles on the compact Hausdorff bases are represented by images of continuous idempotent matrix fields, with natural numbers indexing matrix sizes. Bundle isomorphisms are continuous matrices inducing inverse linear maps on the images. Virtual classes are represented by differences modulo stable isomorphism of the cross sums. Reduced classes are the differences with equal fiber dimensions at infinity. Triviality on the slice means isomorphism to a constant identity matrix field of some fixed finite rank. Virtual dimension zero means equality of the natural-number fiber dimensions at every point of the slice.

Not stated here: The comments' relative K-theory description with a chosen isomorphism between the two restrictions.
-/

namespace OMA.S_mo_378699

universe u v

/-- A field of square complex matrices of a common finite size over a base. -/
structure MatrixField (B : Type u) where
  /-- Dimension of the ambient trivial bundle. -/
  size : ℕ
  /-- Matrix in the ambient space at a given base point. -/
  matrix : B → Matrix (Fin size) (Fin size) ℂ

/-- A finite-dimensional complex vector bundle presented as the image of a continuous idempotent. -/
def ComplexBundle (B : Type u) [TopologicalSpace B] :=
  {E : MatrixField B // Continuous E.matrix ∧ ∀ b, E.matrix b * E.matrix b = E.matrix b}

/-- Precomposition of a matrix field by a map of base spaces. -/
def MatrixField.pullback {A : Type u} {B : Type v} (E : MatrixField B) (f : A → B) :
    MatrixField A :=
  ⟨E.size, E.matrix ∘ f⟩

/-- The direct sum of two fields, with the first block preceding the second. -/
def MatrixField.sum {B : Type u} (E F : MatrixField B) : MatrixField B :=
  ⟨E.size + F.size, fun b =>
    (Matrix.fromBlocks (E.matrix b) 0 0 (F.matrix b)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm⟩

/-- The complex dimension of the image of the matrix at a base point. -/
noncomputable def MatrixField.fiberDimension {B : Type u} (E : MatrixField B) (b : B) : ℕ :=
  Module.finrank ℂ (LinearMap.range (Matrix.toLin' (E.matrix b)))

/-- Isomorphism of image bundles via continuous mutually inverse maps on the images. -/
def MatrixField.Isomorphic {B : Type u} [TopologicalSpace B] (E F : MatrixField B) : Prop :=
  ∃ (forward : B → Matrix (Fin F.size) (Fin E.size) ℂ)
    (backward : B → Matrix (Fin E.size) (Fin F.size) ℂ),
    Continuous forward ∧ Continuous backward ∧
      ∀ b, forward b = F.matrix b * forward b * E.matrix b ∧
        backward b = E.matrix b * backward b * F.matrix b ∧
        backward b * forward b = E.matrix b ∧
        forward b * backward b = F.matrix b

/-- The image bundle is isomorphic to a trivial complex bundle of fixed finite rank. -/
def MatrixField.IsTrivial {B : Type u} [TopologicalSpace B] (E : MatrixField B) : Prop :=
  ∃ n : ℕ, E.Isomorphic ⟨n, fun _ => 1⟩

/-- A representative of a virtual class in degree-zero complex K-theory. -/
structure BundleDifference (B : Type u) [TopologicalSpace B] where
  /-- Bundle with positive sign. -/
  positive : ComplexBundle B
  /-- Bundle with negative sign. -/
  negative : ComplexBundle B

/-- The difference of the two supplied image bundles represents the same K-theory class. -/
def BundleDifference.represents {B : Type u} [TopologicalSpace B] (D : BundleDifference B)
    (E F : MatrixField B) : Prop :=
  ∃ H : ComplexBundle B,
    ((D.positive.val.sum F).sum H.val).Isomorphic ((E.sum D.negative.val).sum H.val)

/-- The virtual class lies in reduced K-theory at the specified base point. -/
def BundleDifference.IsReducedAt {B : Type u} [TopologicalSpace B] (D : BundleDifference B)
    (b : B) : Prop :=
  D.positive.val.fiberDimension b = D.negative.val.fiberDimension b

open Classical in
/-- The circle collapse map into the one-point compactification, using stereographic projection. -/
noncomputable def circleCollapse {X : Type u} (p : X × Circle) : OnePoint (X × ℝ) :=
  if p.2 = 1 then OnePoint.infty
  else OnePoint.some (p.1, (p.2 : ℂ).im / (1 - (p.2 : ℂ).re))

theorem main : ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∀ D : BundleDifference (X × Circle),
      ((∃ V : BundleDifference (OnePoint (X × ℝ)),
        V.IsReducedAt OnePoint.infty ∧
        D.represents (V.positive.val.pullback circleCollapse)
          (V.negative.val.pullback circleCollapse)) ↔
      (∃ E F : ComplexBundle (X × Circle),
        (E.val.pullback (fun x : X => (x, (1 : Circle)))).IsTrivial ∧
        (F.val.pullback (fun x : X => (x, (1 : Circle)))).IsTrivial ∧
        (∀ x : X, E.val.fiberDimension (x, 1) = F.val.fiberDimension (x, 1)) ∧
        D.represents E.val F.val)) := by
  sorry

end OMA.S_mo_378699

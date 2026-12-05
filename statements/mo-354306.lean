import Mathlib

/-!
# Tensor-indecomposable modules

Source: https://mathoverflow.net/questions/354306
Credit: @Aryan-Poonacha

The question: let A be a finite dimensional algebra over a field K. An A-bimodule M is
tensor-indecomposable if M is not isomorphic to X ⊗_K Y for a left A-module X and a right
A-module Y. Question 1: in case A is a connected (acyclic) quiver algebra, is it true that the
bimodules A and D(A) = Hom_K(A, K) are tensor-indecomposable?
`main` states that the answer to Question 1 as asked is no. The answer on the source points
out that A = K (one vertex, no arrows) is a counterexample and that the claim holds once
A ≠ K; the statement is the question as asked, without that exclusion. The edit (whether the asker's
sketched argument is a correct proof) and Question 2 (a homological criterion) are not stated.

Readings. A quiver algebra is K Q / I for a finite quiver Q on the vertices `Fin n` and an
admissible ideal I; for an acyclic quiver this means I is contained in the ideal of paths of
length at least 2 (the zero ideal is allowed). `presented K A n` says A is such a quotient:
a surjective linear map from the formal combinations of paths that multiplies paths by
concatenation, kills products of non-composable paths, and whose kernel only involves paths
of length at least 2. Connected means the underlying graph is connected; acyclic means every
path from a vertex to itself has length 0. The bimodule structures are the usual ones:
a · z · b = a z b on A and (a · f · b)(c) = f(b c a) on D(A). `tensorForm K A W action` says W
is isomorphic, as a bimodule, to X ⊗_K Y for a left A-module X and a right A-module Y.
-/

namespace OMA.S_mo_354306

/-- All paths of a quiver on `Fin n`. -/
def Paths (n : ℕ) [Quiver.{0} (Fin n)] : Type :=
  Σ i : Fin n, Σ j : Fin n, Quiver.Path i j

/-- `A` is the path algebra of the quiver on `Fin n` modulo an admissible ideal. -/
def presented (K A : Type) [Field K] [Ring A] [Algebra K A]
    (n : ℕ) [Quiver.{0} (Fin n)] : Prop :=
  ∃ q : (Paths n →₀ K) →ₗ[K] A, Function.Surjective q ∧
    (∀ (i j k : Fin n) (p : Quiver.Path i j) (r : Quiver.Path j k),
      q (Finsupp.single ⟨i, j, p⟩ 1) * q (Finsupp.single ⟨j, k, r⟩ 1) =
        q (Finsupp.single ⟨i, k, p.comp r⟩ 1)) ∧
    (∀ (i j k l : Fin n) (p : Quiver.Path i j) (r : Quiver.Path k l), j ≠ k →
      q (Finsupp.single ⟨i, j, p⟩ 1) * q (Finsupp.single ⟨k, l, r⟩ 1) = 0) ∧
    (∀ c : Paths n →₀ K, q c = 0 → ∀ p : Paths n, p.2.2.length < 2 → c p = 0)

/-- The bimodule `W` (with action `action a b z w` meaning `w = a · z · b`) is isomorphic to
`X ⊗_K Y` for a left `A`-module `X` and a right `A`-module `Y`. -/
def tensorForm (K A W : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup W] [Module K W] (action : A → A → W → W → Prop) : Prop :=
  ∃ (X Y : ModuleCat.{0} K) (l : A →ₐ[K] Module.End K X)
    (r : Aᵐᵒᵖ →ₐ[K] Module.End K Y) (e : TensorProduct K X Y ≃ₗ[K] W),
    ∀ (a b : A) (x : X) (y : Y),
      action a b (e (TensorProduct.tmul K x y))
        (e (TensorProduct.tmul K ((l a) x) ((r (MulOpposite.op b)) y)))

theorem main :
    ¬ (∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
        (n : ℕ) [Quiver.{0} (Fin n)], 0 < n →
      (∀ i j : Fin n, Relation.EqvGen (fun a b : Fin n => Nonempty (Quiver.Hom a b)) i j) →
      (∀ (i : Fin n) (p : Quiver.Path i i), p.length = 0) → presented K A n →
      (¬ tensorForm K A A (fun a b z w => w = a * z * b)) ∧
      (¬ tensorForm K A (Module.Dual K A) (fun a b z w => ∀ c : A, w c = z (b * c * a)))) := by
  sorry

end OMA.S_mo_354306

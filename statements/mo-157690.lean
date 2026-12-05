import Mathlib

/-! # Why should the Laplacian in ℂⁿ act on a specific line bundle over the quadric?
https://mathoverflow.net/questions/157690
-/

namespace OMA.S_mo_157690

noncomputable def quadric {n : ℕ} {A : Type*} [CommRing A] (x : Fin n → A) : A :=
  ∑ i, x i * x i

noncomputable def euler {n : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    (x : Fin n → A) (D : Fin n → Derivation ℂ A A) (f : A) : A :=
  ∑ i, x i * D i f

noncomputable def laplacian {n : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    (D : Fin n → Derivation ℂ A A) (f : A) : A :=
  ∑ i, D i (D i f)

/-- Ambient algebra formulation: Euler eigenspaces encode homogeneous local sections.
The commutator gives the general obstruction and its cancellation at the critical
weight. A regular quadric equation suffices to descend on homogeneous classes. -/
theorem main :
    ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
      (x : Fin n → A) (D : Fin n → Derivation ℂ A A),
    (∀ i j, D i (x j) = if i = j then 1 else 0) →
    (∀ i j f, D i (D j f) = D j (D i f)) →
    (∀ g, quadric x * g = 0 → g = 0) →
    (∀ g, laplacian D (quadric x * g) - quadric x * laplacian D g =
      2 * (n : A) * g + 4 * euler x D g) ∧
    (∀ w : ℂ, ∀ f, euler x D f = w • f →
      euler x D (laplacian D f) = (w - 2) • laplacian D f) ∧
    (∀ f h, euler x D f = (2 - (n : ℂ) / 2) • f →
      euler x D h = (2 - (n : ℂ) / 2) • h →
      (∃ g, f - h = quadric x * g) →
      ∃ k, laplacian D f - laplacian D h = quadric x * k) := by sorry

end OMA.S_mo_157690

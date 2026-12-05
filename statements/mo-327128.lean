import Mathlib

/-!
# Compatibility of SL₂ representations, bilinear forms and isotropic flags
Source: https://mathoverflow.net/questions/327128
Credit: @Aryan-Poonacha
If we denote by $s = \begin{pmatrix}0 & 1 \\ -1 & 0
 \end{pmatrix}$ the simple reflection, do we have a Hodge-like
 decomposition with involution $s$ in the sense that the quotient map
 $V^i\to V^i/V^{i+1}$ induces an isomorphism $s(V^{-i-1})\cap V^i\to
 V^i/V^{i+1}$ for each $i$?
No. The trivial representation on the symplectic plane gives a counterexample.
I read the question on 2026-11-29 UTC. There was no accepted answer and
no comments were displayed. This answer and proof are this submission's
own. Question 2 on isotypic components and the symmetric-form variants
are left out.

Regular matrix coefficients on the affine group SL₂ are polynomials in its four entries.
The upper and lower root subgroups differentiate to e and f, with h acting by their commutator.
-/

namespace OMA.S_mo_327128

open Matrix

def upperRoot (t : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

def lowerRoot (t : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

def reflection : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0], by norm_num [Matrix.det_fin_two]⟩

theorem main :
    ¬ (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ω : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
        (ρ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* (V ≃ₗ[ℂ] V))
        (e f : V →ₗ[ℂ] V) (n : ℕ) (F : ℤ → Submodule ℂ V),
      (∀ x y : V, ω x y = -(ω y x)) →
      (∀ x : V, (∀ y : V, ω x y = 0) → x = 0) →
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x y : V),
        ω (ρ g x) (ρ g y) = ω x y) →
      (∀ (v : V) (l : V →ₗ[ℂ] ℂ), ∃ P : MvPolynomial (Fin 2 × Fin 2) ℂ,
        ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
          l (ρ g v) = MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => g.1 ij.1 ij.2) P) →
      (∀ (v : V) (l : V →ₗ[ℂ] ℂ),
        HasDerivAt (fun t : ℂ => l (ρ (upperRoot t) v)) (l (e v)) 0 ∧
        HasDerivAt (fun t : ℂ => l (ρ (lowerRoot t) v)) (l (f v)) 0) →
      F (-(n : ℤ)) = ⊤ → F (n : ℤ) = ⊥ →
      (∀ i : ℤ, -(n : ℤ) ≤ i → i < (n : ℤ) → F (i + 1) ≤ F i) →
      (∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ (n : ℤ) → ∀ v : V,
        v ∈ F (-i) ↔ ∀ w ∈ F i, ω w v = 0) →
      (∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ (n : ℤ) →
        ∀ v ∈ F i, e (f v) - f (e v) ∈ F i) →
      (∀ i : ℤ, -(n : ℤ) ≤ i → i < (n : ℤ) →
        ∀ v ∈ F i, e v ∈ F (i + 1)) →
      ∀ i : ℤ, -(n : ℤ) ≤ i → i < (n : ℤ) →
        Function.Bijective
          (fun z : ↥(F i ⊓ (F (-i - 1)).map (ρ reflection).toLinearMap) =>
            ((F (i + 1)).comap (F i).subtype).mkQ (⟨z.1, z.property.1⟩ : F i))) := by
  sorry

end OMA.S_mo_327128

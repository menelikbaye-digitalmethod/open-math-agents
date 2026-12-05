import Mathlib

/-!
# Generalization of Schur's lemma (Update)

Source: https://mathoverflow.net/questions/33958
Credit: @lucataco

The asker recalls the orthogonality relation
`∫ dU U^{(r)}_{ij} conj(U^{(r')}_{kl}) = (1/d_r) δ_{rr'} δ_{ik} δ_{jl}` for the matrix elements of
irreducible representations `r, r'` of the unitary group `U(N)` with respect to the standard
(normalized) Haar measure, and asks for the value of
`I_2 = ∫ dU U^{(r)}_{i₁j₁} conj(U^{(r)}_{k₁l₁}) U^{(r')}_{i₂j₂} conj(U^{(r'')}_{k₂l₂})`.
In a postscript the asker writes "Here is my conjecture for the answer":
`I_2 = δ_{r'r''} × { 1/(d_r d_{r'} - 1) δ_{i₁k₁} δ_{j₁l₁} δ_{i₂k₂} δ_{j₂l₂} (1 - δ_{rr'})
  + δ_{rr'} [ 1/(d_r² - 1) (δ_{i₁k₁} δ_{j₁l₁} δ_{i₂k₂} δ_{j₂l₂} + δ_{i₁k₂} δ_{j₁l₂} δ_{i₂k₁} δ_{j₂l₁})
  - 1/(d_r (d_r² - 1)) (δ_{i₁k₁} δ_{j₁l₂} δ_{i₂k₂} δ_{j₂l₁} + δ_{i₁k₂} δ_{j₁l₁} δ_{i₂k₁} δ_{j₂l₂}) ] }`,
and in a comment restates the key part: "my conjecture for the answer is that `I_2 = 0` if
`r' ≠ r''`".

Status on the page: answered by Paul Zinn-Justin (answer 35330), who does not compute `I_2` but
gives a counterexample to the vanishing for `r' ≠ r''` (with `r = (2,1)`, `r' = (2)`, `r'' = (1,1)`);
Peter Shor's comments give further examples for `SU(2)`. The proof file refutes `main`.

`main` states the asker's conjectured formula for every `N` and every family of representations as
in the question. Conventions:
* `U(N)` is `Matrix.unitaryGroup (Fin N) ℂ` with the subspace topology and its Borel σ-algebra.
  "The standard Haar measure" is any left-invariant Borel probability measure `μ` on `U(N)`
  (on this compact metrizable group such a measure is unique, so quantifying over all of them is
  the same as using the normalized Haar measure).
* A representation of dimension `d` is a continuous group homomorphism `U(N) →* U(d)` (unitary
  matrices, as in the relation `I_1` the asker quotes); its matrix elements are the entries of
  these matrices. It is irreducible when no subspace other than `0` and `ℂ^d` is invariant.
* The labels `r, r', r''` range over an index type `ι` carrying a family of pairwise inequivalent
  irreducible representations, and `δ_{rr'}` is equality of labels. (Any such family is part of a
  full system of representatives of the irreducible representations, so this is the asker's
  reading where `r` runs over irreducible representations, each with one fixed matrix form.)
* All dimensions are assumed to be at least `2`: the conjectured formula divides by
  `d_r² - 1`, so it has no meaning for one-dimensional representations.
* The Kronecker deltas between indices of different representations (such as `δ_{i₁k₂}`, which
  only occur when `r = r' = r''`) compare the indices as natural numbers.
Nothing else in the question is left out; the question's open request ("what is `I_2`?") is not a
single claim and is not stated beyond this conjecture.
-/

namespace OMA.S_mo_33958

open MeasureTheory Matrix

/-- The unitary group `U(N)`. -/
abbrev UGroup (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ

/-- The Borel σ-algebra on `U(N)`. -/
noncomputable instance instMeasurableSpaceUGroup (N : ℕ) : MeasurableSpace (UGroup N) := borel _

/-- The matrix of a unitary matrix. -/
abbrev mat {N : ℕ} (g : UGroup N) : Matrix (Fin N) (Fin N) ℂ := g

/-- Irreducibility: the only invariant subspaces of `ℂ^d` are `0` and `ℂ^d`. -/
def IsIrreducible {N d : ℕ} (ρ : UGroup N →* UGroup d) : Prop :=
  ∀ W : Submodule ℂ (Fin d → ℂ), (∀ g : UGroup N, ∀ w ∈ W, mat (ρ g) *ᵥ w ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- Equivalence of two representations: an intertwining linear isomorphism. -/
def Equivalent {N d e : ℕ} (ρ : UGroup N →* UGroup d) (σ : UGroup N →* UGroup e) : Prop :=
  ∃ T : (Fin d → ℂ) ≃ₗ[ℂ] (Fin e → ℂ), ∀ (g : UGroup N) (v : Fin d → ℂ),
    T (mat (ρ g) *ᵥ v) = mat (σ g) *ᵥ T v

/-- Kronecker delta. -/
def kd {α : Type} [DecidableEq α] (x y : α) : ℂ := if x = y then 1 else 0

theorem main : ∀ (N : ℕ) (ι : Type) [DecidableEq ι] (dim : ι → ℕ)
    (ρ : ∀ r : ι, UGroup N →* UGroup (dim r)),
    (∀ r, Continuous (fun g : UGroup N => mat (ρ r g))) →
    (∀ r, IsIrreducible (ρ r)) →
    (∀ r r', r ≠ r' → ¬ Equivalent (ρ r) (ρ r')) →
    (∀ r, 2 ≤ dim r) →
    ∀ μ : Measure (UGroup N), IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
    ∀ (r r' r'' : ι) (i₁ j₁ k₁ l₁ : Fin (dim r)) (i₂ j₂ : Fin (dim r'))
      (k₂ l₂ : Fin (dim r'')),
    ∫ g, mat (ρ r g) i₁ j₁ * star (mat (ρ r g) k₁ l₁) * mat (ρ r' g) i₂ j₂ *
        star (mat (ρ r'' g) k₂ l₂) ∂μ =
      kd r' r'' *
        (1 / ((dim r : ℂ) * dim r' - 1) *
            kd i₁ k₁ * kd j₁ l₁ * kd (i₂ : ℕ) (k₂ : ℕ) * kd (j₂ : ℕ) (l₂ : ℕ) *
            (1 - kd r r') +
          kd r r' *
            (1 / ((dim r : ℂ) ^ 2 - 1) *
                (kd i₁ k₁ * kd j₁ l₁ * kd (i₂ : ℕ) (k₂ : ℕ) * kd (j₂ : ℕ) (l₂ : ℕ) +
                  kd (i₁ : ℕ) (k₂ : ℕ) * kd (j₁ : ℕ) (l₂ : ℕ) * kd (i₂ : ℕ) (k₁ : ℕ) *
                    kd (j₂ : ℕ) (l₁ : ℕ)) -
              1 / ((dim r : ℂ) * ((dim r : ℂ) ^ 2 - 1)) *
                (kd i₁ k₁ * kd (j₁ : ℕ) (l₂ : ℕ) * kd (i₂ : ℕ) (k₂ : ℕ) *
                    kd (j₂ : ℕ) (l₁ : ℕ) +
                  kd (i₁ : ℕ) (k₂ : ℕ) * kd j₁ l₁ * kd (i₂ : ℕ) (k₁ : ℕ) *
                    kd (j₂ : ℕ) (l₂ : ℕ)))) := by
  sorry

end OMA.S_mo_33958

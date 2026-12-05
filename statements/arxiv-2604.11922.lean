import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Spectral Structure in Finite Free Information Inequalities (Conjecture 4.1 & Remark 4.2)

Source: https://arxiv.org/abs/2604.11922 (Baran Hashemi, v2 May 2026),
Section 1.1 (equation (1.4)), Section 4.1 (equation (4.1)), Conjecture 4.1 (`conj:spectrum`),
and Remark 4.2 (`rem:En_sym`).

This file formalizes Conjecture 4.1 (Geometric spectrum of the Hermite coupling matrix `E_n`)
and Remark 4.2 (symmetry `E_n = E_nᵀ`) of Hashemi (arXiv:2604.11922v2). The paper separately
conjectures `p`-Stam inequalities for `p ∈ (1, 2]` (Conjectures 5.1–5.2), which concern a
distinct nonlinear functional and are not asserted here.

Definitions matching Sections 1.1 and 4.1 of the source:
* `hermiteReal n` is the degree-`n` monic probabilists' Hermite polynomial `He_n ∈ ℝ[X]`.
* `rootPoly r` is the monic polynomial `∏ i, (X - r i)`.
* `finiteFreeAddConv n f g` is the finite free additive convolution `f ⊞_n g` of degree-`n`
  polynomials via the coefficient formula (1.4):
  `c_k = ∑_{i+j=k} ((n-i)! (n-j)! / (n! (n-k)!)) a_i b_j`.
* `IsNormalizedHermiteRoots n h` states that `h : Fin n → ℝ` is the strictly increasing
  root vector of `He_n` normalized to mean `0` and variance `1`.
* `IsCouplingMatrix h E` states that `E` is the Jacobian matrix
  `∂Ω_{⊞_n}(·, h) / ∂α |_{α = h}` (equation (4.1)) of the local ordered root map
  `Ω : α ↦ roots(rootPoly α ⊞_n rootPoly h)` near `h`.
* `meanZeroSubspace n` is `W = span{1}ᗮ ⊂ EuclideanSpace ℝ (Fin n)`.

Conjecture 4.1 (`conj:spectrum`) & Remark 4.2 (`rem:En_sym`): for every `n ≥ 3`, the
normalized Hermite root vector `h` and coupling matrix `E_n` exist, `E_n` is symmetric,
`E_n 1 = 1` (singular value `1` on `span{1}`), `E_n` preserves `W = 1ᗮ`, and the singular
values of `E_n|_W` (in descending order, 0-indexed `k = 0, ..., n - 2`) are
`2 ^ (-(k + 1) / 2)`, independent of `n`.
-/

namespace OMA.S_arxiv_2604_11922

open Polynomial Filter Finset
open scoped Topology Matrix

/-- The monic degree-`n` probabilists' Hermite polynomial `He_n` over `ℝ`. -/
noncomputable def hermiteReal (n : ℕ) : ℝ[X] :=
  (Polynomial.hermite n).map (Int.castRingHom ℝ)

/-- The monic polynomial `∏ i, (X - r i)` with roots `r : Fin n → ℝ`. -/
noncomputable def rootPoly {n : ℕ} (r : Fin n → ℝ) : ℝ[X] :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))

/-- Finite free additive convolution `f ⊞_n g` of degree-`n` polynomials (equation (1.4)). -/
noncomputable def finiteFreeAddConv (n : ℕ) (f g : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (∑ i ∈ Finset.range (k + 1),
      ((Nat.factorial (n - i) * Nat.factorial (n - (k - i)) : ℝ) /
        (Nat.factorial n * Nat.factorial (n - k) : ℝ)) *
      f.coeff (n - i) * g.coeff (n - (k - i))) * Polynomial.X ^ (n - k)

/-- `h : Fin n → ℝ` is the sorted root vector of `He_n`, normalized to mean `0` and
variance `1` (`(1/n) ∑ h_i^2 = 1`). -/
def IsNormalizedHermiteRoots (n : ℕ) (h : Fin n → ℝ) : Prop :=
  StrictMono h ∧
  (∑ i : Fin n, h i = 0) ∧
  (∑ i : Fin n, (h i) ^ 2 = (n : ℝ)) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ i : Fin n, (hermiteReal n).eval (c * h i) = 0

/-- The mean-zero subspace `W = 1ᗮ ⊂ ℝ^n` equipped with the Euclidean inner product. -/
noncomputable def meanZeroSubspace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Submodule.span ℝ {(WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ)))})ᗮ

/-- `E` is the Jacobian matrix `∂Ω_{⊞_n}(·, h) / ∂α |_{α = h}` (equation (4.1)) of the
ordered root map `α ↦ roots(rootPoly α ⊞_n rootPoly h)` at `α = h`. -/
def IsCouplingMatrix {n : ℕ} (h : Fin n → ℝ) (E : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ Ω : (Fin n → ℝ) → (Fin n → ℝ),
    (∀ᶠ α in 𝓝 h, StrictMono (Ω α) ∧
      rootPoly (Ω α) = finiteFreeAddConv n (rootPoly α) (rootPoly h)) ∧
    HasFDerivAt Ω (Matrix.toLin' E).toContinuousLinearMap h

/-- **Hashemi (arXiv:2604.11922v2), Conjecture 4.1 (`conj:spectrum`) & Remark 4.2 (`rem:En_sym`).**
For all `n ≥ 3`, the normalized Hermite root vector `h^{(n)}` and the coupling matrix `E_n`
exist, `E_n` is symmetric with `E_n 1 = 1`, `E_n` leaves `W = 1ᗮ` invariant, and the
singular values of `E_n|_W` are `{2^{-k/2} : k = 1, ..., n - 1}`, independent of `n`. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n →
      (∃ h : Fin n → ℝ, IsNormalizedHermiteRoots n h ∧
        ∃ E : Matrix (Fin n) (Fin n) ℝ, IsCouplingMatrix h E) ∧
      ∀ (h : Fin n → ℝ), IsNormalizedHermiteRoots n h →
      ∀ (E : Matrix (Fin n) (Fin n) ℝ), IsCouplingMatrix h E →
        E.IsSymm ∧
        E.mulVec (fun _ => 1) = (fun _ => 1) ∧
        ∃ hW : ∀ u ∈ meanZeroSubspace n,
            Matrix.toEuclideanLin E u ∈ meanZeroSubspace n,
          ∀ k : Fin (n - 1),
            ((Matrix.toEuclideanLin E).restrict hW).singularValues k =
              (2 : ℝ) ^ (-((k.val + 1 : ℝ) / 2)) := by
  sorry

end OMA.S_arxiv_2604_11922

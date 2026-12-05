import Mathlib

/-!
# Harmonic representatives for a quotient complex

Source: https://mathoverflow.net/questions/387378

Let a graded complex of finite-dimensional complex inner product spaces have
differential `Qᵢ : Vᵢ → Vᵢ₊₁`. Suppose subspaces `Wᵢ ⊆ Vᵢ`
are preserved by the differential. The question asks how to identify the quotient
complex `Vᵢ/Wᵢ` with the orthogonal complements `Wᵢᗮ`, and whether the
Laplacian of the resulting differential computes its cohomology.

## Formalization notes

* The degreewise inner products are the restrictions of the source inner product.
  The complex is indexed by the natural numbers. The incoming differential in
  degree zero is the zero map, so its image and its contribution to the Laplacian
  are both zero.
* The quotient maps are Mathlib's `Submodule.mapQ`. On the orthogonal complement
  the differential applies `Qᵢ` and then projects onto `Wᵢ₊₁ᗮ`.
  The identification is specified on each quotient class by orthogonal
  projection of any representative.
* The adjoint is computed for the inner products on the orthogonal complements.
  The statement gives its compatibility with the original adjoint.
* Inside the kernel of the compressed differential, two cocycles represent the
  same cohomology class exactly when their difference belongs to the incoming
  image. The last conjunct specifies a unique vector in the Laplacian kernel
  for each such class.
-/

namespace OMA.S_mo_387378

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]

/-- The differential on the orthogonal complements obtained by projection. -/
noncomputable def compressedDiff (Q : ∀ i, V i →ₗ[ℂ] V (i + 1))
    (W : ∀ i, Submodule ℂ (V i)) (i : ℕ) : (W i)ᗮ →ₗ[ℂ] (W (i + 1))ᗮ :=
  (W (i + 1))ᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ Q i ∘ₗ (W i)ᗮ.subtype

/-- The incoming differential at a given degree, with zero incoming at degree zero. -/
noncomputable def incomingDiff (Q : ∀ i, V i →ₗ[ℂ] V (i + 1))
    (W : ∀ i, Submodule ℂ (V i)) : (i : ℕ) → (W (i - 1))ᗮ →ₗ[ℂ] (W i)ᗮ
  | 0 => 0
  | i + 1 => compressedDiff Q W i

/-- The Hodge Laplacian on the orthogonal complement in a given degree. -/
noncomputable def laplacian (Q : ∀ i, V i →ₗ[ℂ] V (i + 1))
    (W : ∀ i, Submodule ℂ (V i)) (i : ℕ) : (W i)ᗮ →ₗ[ℂ] (W i)ᗮ :=
  let d := compressedDiff Q W i
  let p := incomingDiff Q W i
  (d.adjoint ∘ₗ d) + (p ∘ₗ p.adjoint)

theorem main : ∀ (Q : ∀ i, V i →ₗ[ℂ] V (i + 1)) (W : ∀ i, Submodule ℂ (V i)),
    (∀ i, Q (i + 1) ∘ₗ Q i = 0) →
    ∀ (hW : ∀ i, W i ≤ (W (i + 1)).comap (Q i)),
    ∃ φ : ∀ i, (V i ⧸ W i) ≃ₗ[ℂ] (W i)ᗮ,
      (∀ i x, φ i ((W i).mkQ x) = (W i)ᗮ.orthogonalProjectionOnto x) ∧
      (∀ i x, φ (i + 1) ((W i).mapQ (W (i + 1)) (Q i) (hW i) x) =
        compressedDiff Q W i (φ i x)) ∧
      (∀ (i : ℕ) (y : (W (i + 1))ᗮ),
        ((compressedDiff Q W i).adjoint y : V i) = (Q i).adjoint (y : V (i + 1))) ∧
      (∀ i, compressedDiff Q W i ∘ₗ incomingDiff Q W i = 0) ∧
      (∀ (i : ℕ) (x : (W i)ᗮ), compressedDiff Q W i x = 0 →
        ∃! y : (W i)ᗮ, laplacian Q W i y = 0 ∧ x - y ∈ (incomingDiff Q W i).range) := by
  sorry

end OMA.S_mo_387378

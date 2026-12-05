import Mathlib

namespace OMA.S_mo_387230

/--
MathOverflow 387230 asks whether every convex polytope has a projective image whose
projective and linear symmetry groups induce the same permutations of the vertices.
This uses the author's convention of identifying symmetries by their vertex permutations.
We represent projective transformations by invertible homogeneous linear maps. On a
convex polytope in an affine chart, a projective map defined throughout the polytope
has denominators of constant sign, so its representative can be chosen with positive
denominators. Dividing by these denominators reweights convex combinations by positive
factors, so the projective image is the convex hull of the vertex images. Projective
symmetry actions are therefore the permutations of the positive homogeneous vertex rays.
-/

abbrev Space (d : ℕ) := Fin d → ℝ

abbrev Homogeneous (d : ℕ) := ℝ × Space d

def lift {d : ℕ} (x : Space d) : Homogeneous d := (1, x)

noncomputable def project {d : ℕ} (p : Homogeneous d) : Space d := p.1⁻¹ • p.2

def ProjectiveAction {d : ℕ} {ι : Type*} (v : ι → Space d) (σ : Equiv.Perm ι) : Prop :=
  ∃ g : Homogeneous d ≃ₗ[ℝ] Homogeneous d,
    ∀ i, ∃ a : ℝ, 0 < a ∧ g (lift (v i)) = a • lift (v (σ i))

def LinearAction {d : ℕ} {ι : Type*} (v : ι → Space d) (σ : Equiv.Perm ι) : Prop :=
  ∃ g : Space d ≃ₗ[ℝ] Space d, ∀ i, g (v i) = v (σ i)

theorem main :
    ∀ (d : ℕ) (P : Set (Space d)),
      (∃ s : Finset (Space d), P = convexHull ℝ (s : Set (Space d))) →
      ∃ T : Homogeneous d ≃ₗ[ℝ] Homogeneous d,
        (∀ x ∈ P, 0 < (T (lift x)).1) ∧
        ∀ σ : Equiv.Perm (P.extremePoints ℝ),
          ProjectiveAction (fun x : P.extremePoints ℝ => project (T (lift x.val))) σ ↔
          LinearAction (fun x : P.extremePoints ℝ => project (T (lift x.val))) σ := by
  sorry

end OMA.S_mo_387230

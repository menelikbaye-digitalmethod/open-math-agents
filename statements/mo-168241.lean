import Mathlib

/-!
# Enumerating trace-orthogonal homogeneous permutation polynomials

Source: https://mathoverflow.net/questions/168241 (CC BY-SA).
Credit: @AndrewG179. We give the total count (not the optional count up to
semilinear isomorphism). As in the source's numerical counts, permutation
polynomials are counted as functions: each function on a finite field has a
unique reduced polynomial representative. The formula uses only finite-field
linear system ranks and inclusion-exclusion over collisions, not permutations.
-/
namespace OMA.S_mo_168241

open Finset

noncomputable section
variable (F K : Type*) [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [DecidableEq K]

/-- Simultaneous linear homogeneity, trace, and collision equations. -/
def equations (s : Finset (K × K)) :
    (K → K) →ₗ[F] ((F × K → K) × (K → F) × (s → K)) where
  toFun f := (fun p => f (p.1 • p.2) - p.1 • f p.2,
    fun x => Algebra.trace F K (x * f x), fun p => f p.val.1 - f p.val.2)
  map_add' f g := by ext <;> simp [mul_add, smul_add] <;> abel
  map_smul' a f := by
    apply Prod.ext
    · funext p
      change a • f (p.1 • p.2) - p.1 • a • f p.2 = a • (f (p.1 • p.2) - p.1 • f p.2)
      rw [smul_sub, smul_comm p.1 a]
    · apply Prod.ext
      · funext x
        change Algebra.trace F K (x * (a • f x)) = a • Algebra.trace F K (x * f x)
        rw [mul_smul_comm, map_smul]
      · funext p
        exact (smul_sub a _ _).symm

/-- Count all homogeneous trace-orthogonal permutations of GF(q³) over GF(q).
The exponent in each summand is the number of free scalar coordinates left by
an explicitly displayed system of linear equations. -/
theorem main : ∀ (F K : Type*) [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [DecidableEq K],
    Module.finrank F K = 3 →
    (Nat.card {f : K → K // Function.Bijective f ∧
      (∀ a : F, ∀ x, f (a • x) = a • f x) ∧ (∀ x, Algebra.trace F K (x * f x) = 0)} : ℤ) =
    ∑ s ∈ (Finset.univ.filter (fun p : K × K => p.1 ≠ p.2)).powerset,
      (-1 : ℤ)^s.card * (Fintype.card F : ℤ) ^
      (3 * Fintype.card K - Module.finrank F (equations F K s).range) := by
  sorry

end
end OMA.S_mo_168241

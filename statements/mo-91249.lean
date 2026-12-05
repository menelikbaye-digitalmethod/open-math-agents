import Mathlib

/-!
# Dimension bounds for symmetric matrix spaces with fixed projective spectrum

Source: https://mathoverflow.net/questions/91249

Let every matrix of W be orthogonally conjugate to a scalar multiple of a
fixed nonzero diagonal matrix. If an eigenvalue of maximal absolute value has
multiplicity m, then dim W is at most n-m+1, even for singular spectra.
Moreover, for every eigenvector v of any member A of W at a nonzero
eigenvalue, evaluation B ↦ Bv is injective on W. This imposes a restriction
on the kernels of every pair of matrices in such a space.
-/

namespace OMA.S_mo_91249
open Matrix
abbrev Mat (n:ℕ) := Matrix (Fin n) (Fin n) ℝ
def orbit {n:ℕ} (lam:Fin n→ℝ) (A:Mat n) : Prop :=
  ∃ (s:ℝ) (U:Mat n),U.transpose*U=1 ∧ U*U.transpose=1 ∧
    A=s • (U*Matrix.diagonal lam*U.transpose)

theorem main : ∀ (n:ℕ) (lam:Fin n→ℝ) (W:Submodule ℝ (Mat n)),
    (∀ A∈W,orbit lam A) →
    (∀ A∈W,∀ (v:Fin n→ℝ) (e:ℝ),v≠0 → e≠0 → A.mulVec v=e • v →
      Function.Injective (fun B:W => B.val.mulVec v)) ∧
    ∀ i:Fin n,lam i≠0 → (∀ j,|lam j|≤|lam i|) →
      Module.finrank ℝ W + (Finset.univ.filter (fun j => lam j=lam i)).card ≤ n+1 := by
  sorry

end OMA.S_mo_91249

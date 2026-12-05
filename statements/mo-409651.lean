import Mathlib

open Matrix
open scoped MatrixOrder ComplexOrder

namespace OMA.S_mo_409651

abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ

def unitaryMatrix {n : ℕ} (U : Mat n) : Prop := Uᴴ*U = 1 ∧ U*Uᴴ = 1

def cdiag {n : ℕ} (a : Fin (n+1) → ℝ) : Mat n :=
  diagonal (fun i ↦ (a i : ℂ))

def unitarilyInvariant {n : ℕ} (p : Seminorm ℝ (Mat n)) : Prop :=
  ∀ U V : Mat n, unitaryMatrix U → unitaryMatrix V → ∀ X, p (U*X*V) = p X

noncomputable def positivePart {n : ℕ} (A : Mat n) : Mat n :=
  CFC.sqrt (Aᴴ*A)

noncomputable def polarFactor {n : ℕ} (A : Mat n) : Mat n :=
  A * (positivePart A)⁻¹

noncomputable def smallestSingularValue {n : ℕ} (A : Mat n) : ℝ :=
  let hP : (positivePart A).IsHermitian :=
    ((CFC.sqrt_nonneg (Aᴴ*A)).posSemidef).isHermitian
  Finset.univ.inf' Finset.univ_nonempty hP.eigenvalues

theorem main : ∀ n : ℕ,
    (∀ A : Mat n, IsUnit A →
      unitaryMatrix (polarFactor A) ∧ (positivePart A).PosDef ∧ A = polarFactor A * positivePart A ∧
      (∀ U H : Mat n, unitaryMatrix U → H.PosDef → A = U*H →
        U = polarFactor A ∧ H = positivePart A)) ∧
    (∀ (U V : Mat n) (s : Fin (n+1) → ℝ), unitaryMatrix U → unitaryMatrix V →
      (∀ i, 0 < s i) → polarFactor (U*cdiag s*Vᴴ) = U*Vᴴ) ∧
    (∀ (p : Seminorm ℝ (Mat n)), unitarilyInvariant p →
      (∀ X : Mat n, p Xᴴ = p X) ∧
      ∀ A B : Mat n, IsUnit A → IsUnit B →
        0 < smallestSingularValue A ∧ 0 < smallestSingularValue B ∧
        p (polarFactor A - polarFactor B) ≤
          2*p (A-B)/(smallestSingularValue A + smallestSingularValue B)) := by
  sorry

end OMA.S_mo_409651


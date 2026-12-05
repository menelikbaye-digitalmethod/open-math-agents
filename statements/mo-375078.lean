import Mathlib

/-!
# Residual finiteness of cocompact lattices in Sp(n, 1)

Source: https://mathoverflow.net/questions/375078 (Jianguo Zhang, 2020-10-28).

Every cocompact discrete subgroup (cocompact lattice) `Γ` of the rank-one indefinite
quaternionic unitary group `Sp(n, 1)` is residually finite: `Sp(n, 1)` is connected so
`Γ` is finitely generated (Macbeath's lemma), and `Sp(n, 1)` embeds into real matrices
`GL_{4(n+1)}(ℝ)` via the regular representation of `ℍ`, to which Mal'cev's theorem applies.

We state the positive answer for every cocompact discrete subgroup `Γ` of `Sp(n, 1)`.
-/

namespace OMA.S_mo_375078

open scoped Matrix

/-- The indefinite Hermitian form matrix `diag(1, ..., 1, -1)` of signature `(n, 1)` over `ℍ`. -/
noncomputable def J (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
  Matrix.diagonal fun i => if i.val < n then 1 else -1

/-- The indefinite quaternionic unitary group `Sp(n, 1)`, consisting of `(n+1)×(n+1)` matrices
over `ℍ` preserving the Hermitian form `J n`. -/
def Sp (n : ℕ) : Type :=
  {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) // Aᴴ * J n * A = J n}

instance (n : ℕ) : TopologicalSpace (Sp n) :=
  inferInstanceAs (TopologicalSpace
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) // Aᴴ * J n * A = J n})

noncomputable instance (n : ℕ) : Group (Sp n) where
  mul A B := ⟨A.1 * B.1, by
    calc (A.1 * B.1)ᴴ * J n * (A.1 * B.1)
        = B.1ᴴ * (A.1ᴴ * J n * A.1) * B.1 := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = B.1ᴴ * J n * B.1 := by rw [A.2]
      _ = J n := B.2⟩
  one := ⟨1, by simp⟩
  inv A := ⟨J n * A.1ᴴ * J n, by
    have hJJ : J n * J n = 1 := by
      simp only [J, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases hi : i.val < n <;> simp [hi]
    have hJstar : (J n)ᴴ = J n := by
      simp only [J, Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      by_cases hi : i.val < n <;> simp [hi]
    have hleft : (J n * A.1ᴴ * J n) * A.1 = 1 := by
      calc (J n * A.1ᴴ * J n) * A.1
          = J n * (A.1ᴴ * J n * A.1) := by simp [Matrix.mul_assoc]
        _ = J n * J n := by rw [A.2]
        _ = 1 := hJJ
    have hinj : Function.Injective (LinearMap.mulLeft ℝ A.1) := by
      intro X Y hXY
      have := congrArg (fun M => (J n * A.1ᴴ * J n) * M) hXY
      simpa [LinearMap.mulLeft_apply, ← Matrix.mul_assoc, hleft] using this
    obtain ⟨C, hC⟩ := LinearMap.injective_iff_surjective.mp hinj 1
    rw [LinearMap.mulLeft_apply] at hC
    have hBC : J n * A.1ᴴ * J n = C := by
      calc J n * A.1ᴴ * J n
          = (J n * A.1ᴴ * J n) * (A.1 * C) := by rw [hC, Matrix.mul_one]
        _ = ((J n * A.1ᴴ * J n) * A.1) * C := by simp [Matrix.mul_assoc]
        _ = C := by simp [hleft]
    have hright : A.1 * (J n * A.1ᴴ * J n) = 1 := hBC ▸ hC
    have hAJ : A.1 * J n * A.1ᴴ = J n := by
      calc A.1 * J n * A.1ᴴ
          = (A.1 * (J n * A.1ᴴ * J n)) * J n := by simp [Matrix.mul_assoc, hJJ]
        _ = J n := by rw [hright, Matrix.one_mul]
    calc (J n * A.1ᴴ * J n)ᴴ * J n * (J n * A.1ᴴ * J n)
        = (J n * A.1 * J n) * J n * (J n * A.1ᴴ * J n) := by
            simp [Matrix.conjTranspose_mul, hJstar, Matrix.mul_assoc]
      _ = J n * A.1 * (J n * J n) * (J n * A.1ᴴ * J n) := by simp [Matrix.mul_assoc]
      _ = J n * (A.1 * J n * A.1ᴴ) * J n := by simp [hJJ, Matrix.mul_assoc]
      _ = J n * J n * J n := by rw [hAJ]
      _ = J n := by simp [hJJ]⟩
  mul_assoc A B C := Subtype.ext (Matrix.mul_assoc A.1 B.1 C.1)
  one_mul A := Subtype.ext (Matrix.one_mul A.1)
  mul_one A := Subtype.ext (Matrix.mul_one A.1)
  inv_mul_cancel A := Subtype.ext <| by
    have hJJ : J n * J n = 1 := by
      simp only [J, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases hi : i.val < n <;> simp [hi]
    calc (J n * A.1ᴴ * J n) * A.1
        = J n * (A.1ᴴ * J n * A.1) := by simp [Matrix.mul_assoc]
      _ = J n * J n := by rw [A.2]
      _ = 1 := hJJ

/-- MathOverflow 375078: every cocompact discrete subgroup of `Sp(n, 1)` is residually
finite. -/
theorem main :
    ∀ (n : ℕ) (Γ : Subgroup (Sp n)),
      DiscreteTopology Γ →
      CompactSpace (Sp n ⧸ Γ) →
      Group.ResiduallyFinite Γ := by
  sorry

end OMA.S_mo_375078

import Mathlib

/-!
Source: https://mathoverflow.net/questions/218919

The question asks how to identify the quotient space `SO_r\SL_r` over `ℂ`, for the action of
`SO_r(ℂ)` on `SL_r(ℂ)` by left multiplication. Quotient space is read as the orbit space with the
quotient topology (the usual topology of `ℂ`); `SO_r(ℂ)` is `{k ∈ SL_r(ℂ) | kᵀ k = 1}` (Mathlib's
orthogonal group over `ℂ` is the unitary one), and every size `r` is allowed. `main` asks for a
homeomorphism onto the complex symmetric matrices of determinant `1` sending the orbit of `g`
to `gᵀ g`. The algebraic-variety structure of the quotient is not expressed.
-/

open Matrix

namespace OMA.S_mo_218919

/-- The complex special orthogonal group `SO_r(ℂ) = {k ∈ SL_r(ℂ) | kᵀ k = 1}`, as a subgroup
of the complex special linear group `SL_r(ℂ)`. -/
def SO (r : ℕ) : Subgroup (SpecialLinearGroup (Fin r) ℂ) where
  carrier := {k | (k : Matrix (Fin r) (Fin r) ℂ)ᵀ * k = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a : Matrix (Fin r) (Fin r) ℂ)ᵀ * a = 1 at ha
    change (b : Matrix (Fin r) (Fin r) ℂ)ᵀ * b = 1 at hb
    change ((a : Matrix (Fin r) (Fin r) ℂ) * (b : Matrix (Fin r) (Fin r) ℂ))ᵀ *
      ((a : Matrix (Fin r) (Fin r) ℂ) * (b : Matrix (Fin r) (Fin r) ℂ)) = 1
    rw [transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (b : Matrix (Fin r) (Fin r) ℂ), ha, Matrix.one_mul, hb]
  inv_mem' {a} ha := by
    change (a : Matrix (Fin r) (Fin r) ℂ)ᵀ * a = 1 at ha
    change ((a⁻¹ : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)ᵀ * (a⁻¹ : _) = 1
    have h1 : (a : Matrix (Fin r) (Fin r) ℂ) * (a : Matrix (Fin r) (Fin r) ℂ)ᵀ = 1 :=
      mul_eq_one_comm.mp ha
    have h2 : ((a⁻¹ : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) =
        (a : Matrix (Fin r) (Fin r) ℂ)ᵀ := by
      calc ((a⁻¹ : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)
          = ((a⁻¹ : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) *
              ((a : Matrix (Fin r) (Fin r) ℂ) * (a : Matrix (Fin r) (Fin r) ℂ)ᵀ) := by
            rw [h1, Matrix.mul_one]
        _ = (a : Matrix (Fin r) (Fin r) ℂ)ᵀ := by
            have hinv : ((a⁻¹ : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) *
                (a : Matrix (Fin r) (Fin r) ℂ) = 1 := congrArg Subtype.val (inv_mul_cancel a)
            rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
    rw [h2, transpose_transpose, h1]

/-- The quotient space `SO_r(ℂ)\SL_r(ℂ)`: the orbits of `SO_r(ℂ)` acting on `SL_r(ℂ)` by left
multiplication `k • g = k * g`, with the quotient topology. -/
abbrev Orbits (r : ℕ) : Type := MulAction.orbitRel.Quotient (SO r) (SpecialLinearGroup (Fin r) ℂ)

/-- Complex symmetric `r × r` matrices of determinant `1`, with the subspace topology. -/
abbrev SymDetOne (r : ℕ) : Type := {S : Matrix (Fin r) (Fin r) ℂ // Sᵀ = S ∧ S.det = 1}

theorem main : ∀ r : ℕ, ∃ e : Orbits r ≃ₜ SymDetOne r,
    ∀ g : SpecialLinearGroup (Fin r) ℂ,
      (e (Quotient.mk _ g) : Matrix (Fin r) (Fin r) ℂ) = (g : Matrix (Fin r) (Fin r) ℂ)ᵀ * g := by
  sorry

end OMA.S_mo_218919

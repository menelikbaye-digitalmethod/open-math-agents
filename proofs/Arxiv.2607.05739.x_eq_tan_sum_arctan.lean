import FormalConjectures.Arxiv.«2607.05739».TanArctanSum

-- SPDX-License-Identifier: Apache-2.0
-- First Lean proof: @HudZah (#327). Previous shortening: @MMexicann (6aa07c9d9edc).

/-! Sum arguments in Real.Angle; take the tangent only after forming the entire product. -/

open Arxiv.«2607.05739» Real Complex Finset

theorem OMA.solution : type_of% @Arxiv.«2607.05739».x_eq_tan_sum_arctan := by
  intro n _
  let z (k : ℕ) := ((⟨1, (k : ℤ)⟩ : GaussianInt) : ℂ)
  have hz (k : ℕ) : z k ≠ 0 := fun h => by simpa [z] using congrArg Complex.re h
  have ha (k : ℕ) : arg (z k) = Real.arctan k :=
    (arctan_eq_of_tan_eq (by simp [tan_arg, z])
      (abs_lt.mp (abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simp [z]))))).symm
  have h (s : Finset ℕ) : (arg (∏ k ∈ s, z k) : Angle) = ↑(∑ k ∈ s, Real.arctan k) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [prod_insert hk, sum_insert hk, Angle.coe_add,
        arg_mul_coe_angle (hz k) (prod_ne_zero_iff.2 fun j _ => hz j), ha, ih]
  have hg : (gaussProd n : ℂ) = ∏ k ∈ Icc 1 n, z k := map_prod GaussianInt.toComplex _ _
  rw [← Angle.tan_coe, ← h, ← hg, Angle.tan_coe, tan_arg]
  simp only [x, A, B, GaussianInt.toComplex_def₂, Rat.cast_div, Rat.cast_intCast]

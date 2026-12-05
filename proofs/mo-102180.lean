import OMAStatements.S_mo_102180

namespace OMA.P_mo_102180

open OMA.S_mo_102180

/-- Expansion of `[x y, z w]` in terms of the anticommutator expressions of the cross pairs. -/
lemma lie_mul_mul {A : Type*} [Ring A] (x y z w : A) :
    ⁅x * y, z * w⁆ = x * (y * z + z * y) * w - (x * z + z * x) * y * w
      + z * x * (y * w + w * y) - z * (x * w + w * x) * y := by
  simp only [Ring.lie_def]
  noncomm_ring

/-- If the four cross anticommutators are scalars, `[x y, z w]` is a combination of products. -/
lemma lie_mul_mul' {A : Type*} [Ring A] [Algebra ℂ A] (x y z w : A) (qyz qxz qyw qxw : ℂ)
    (hyz : y * z + z * y = qyz • 1) (hxz : x * z + z * x = qxz • 1)
    (hyw : y * w + w * y = qyw • 1) (hxw : x * w + w * x = qxw • 1) :
    ⁅x * y, z * w⁆ = qyz • (x * w) - qxz • (y * w) + qyw • (z * x) - qxw • (z * y) := by
  rw [lie_mul_mul, hyz, hxz, hyw, hxw]
  simp

/-- Scalars pull out of the commutator. -/
lemma lie_smul_smul {A : Type*} [Ring A] [Algebra ℂ A] (s t : ℂ) (x y : A) :
    ⁅s • x, t • y⁆ = (s * t) • ⁅x, y⁆ := by
  simp only [Ring.lie_def, smul_mul_smul_comm]
  module

/-- The core identity: `[[a, b], [c, e]]` when the four cross anticommutators are scalars. -/
lemma core {A : Type*} [Ring A] [Algebra ℂ A] (a b c e : A) (pac pae pbc pbe : ℂ)
    (hac : a * c + c * a = (2 * pac) • 1) (hae : a * e + e * a = (2 * pae) • 1)
    (hbc : b * c + c * b = (2 * pbc) • 1) (hbe : b * e + e * b = (2 * pbe) • 1) :
    ⁅⁅a, b⁆, ⁅c, e⁆⁆ = (4 * pbc) • ⁅a, e⁆ - (4 * pac) • ⁅b, e⁆ - (4 * pbe) • ⁅a, c⁆
      + (4 * pae) • ⁅b, c⁆ := by
  have e1 := lie_mul_mul' a b c e (2 * pbc) (2 * pac) (2 * pbe) (2 * pae) hbc hac hbe hae
  have e2 := lie_mul_mul' a b e c (2 * pbe) (2 * pae) (2 * pbc) (2 * pac) hbe hae hbc hac
  have e3 := lie_mul_mul' b a c e (2 * pac) (2 * pbc) (2 * pae) (2 * pbe) hac hbc hae hbe
  have e4 := lie_mul_mul' b a e c (2 * pae) (2 * pbe) (2 * pac) (2 * pbc) hae hbe hac hbc
  have expand : ⁅⁅a, b⁆, ⁅c, e⁆⁆ = ⁅a * b, c * e⁆ - ⁅a * b, e * c⁆ - ⁅b * a, c * e⁆
      + ⁅b * a, e * c⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [expand, e1, e2, e3, e4]
  simp only [Ring.lie_def]
  module

/-- Control: the Pauli matrices satisfy the Clifford relations for `(m, n) = (0, 3)`. -/
theorem ctrl_pauli : CliffordRel (m := 0) (n := 3) (d := 2)
    ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]] := by
  intro μ ν
  fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [metric] <;> norm_num

/-- Control: two matrices squaring to `-1` and anticommuting, for `(m, n) = (2, 0)`. -/
theorem ctrl_two_time : CliffordRel (m := 2) (n := 0) (d := 2)
    ![!![0, Complex.I; Complex.I, 0], !![0, 1; -1, 0]] := by
  intro μ ν
  fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [metric] <;> norm_num

/-- Control: a Lorentz-signature family, `(m, n) = (1, 1)`. -/
theorem ctrl_lorentz : CliffordRel (m := 1) (n := 1) (d := 2)
    ![!![0, 1; -1, 0], !![0, 1; 1, 0]] := by
  intro μ ν
  fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [metric] <;> norm_num

/-- Control: for the Pauli family the bracket `[S^{01}, S^{12}]` is not zero, so the relation
proved below is not the trivial identity `0 = 0`. -/
theorem ctrl_nonabelian : ⁅spin (m := 0) (n := 3) (d := 2)
      ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]] 0 1,
    spin (m := 0) (n := 3) (d := 2)
      ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]] 1 2⁆ ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [spin, Ring.lie_def] at h01
  have h2 : (1 : ℂ) / 2 = 0 := by
    linear_combination h01 + ((1 - Complex.I ^ 2) / 2) * Complex.I_sq
  norm_num at h2

end OMA.P_mo_102180

theorem OMA.solution : type_of% @OMA.S_mo_102180.main := by
  intro m n d Γ hΓ
  refine ⟨?_, ?_⟩
  · intro μ ν
    simp only [OMA.S_mo_102180.spin, Ring.lie_def]
    module
  · intro μ ν κ ρ
    have key := OMA.P_mo_102180.core (Γ μ) (Γ ν) (Γ κ) (Γ ρ)
      (OMA.S_mo_102180.metric m n μ κ) (OMA.S_mo_102180.metric m n μ ρ)
      (OMA.S_mo_102180.metric m n ν κ) (OMA.S_mo_102180.metric m n ν ρ)
      (hΓ μ κ) (hΓ μ ρ) (hΓ ν κ) (hΓ ν ρ)
    have h2 : ⁅OMA.S_mo_102180.spin Γ μ ν, OMA.S_mo_102180.spin Γ κ ρ⁆
        = ((Complex.I / 4) * (Complex.I / 4)) • ⁅⁅Γ μ, Γ ν⁆, ⁅Γ κ, Γ ρ⁆⁆ :=
      OMA.P_mo_102180.lie_smul_smul _ _ _ _
    rw [h2, key]
    simp only [OMA.S_mo_102180.spin]
    module

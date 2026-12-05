import OMAStatements.S_mo_362009

/-!
# Fibres of the commutator map of SO(3) are disconnected

Write `R q` for the rotation of a unit quaternion `q`. Every rotation is some `R q`
(`rot_surj`), so `SO(3)` is a continuous image of the 3-sphere and is connected.

For rotations `y, z`, `tauM y z` is a polynomial in their entries with
`tauM (R p) (R q) = 2 Re (p q p⁻¹ q⁻¹)`, so `tauM y z ^ 2 = 1 + tr (y z y⁻¹ z⁻¹)` (`tau_sq`).
On the fibre over `w` it therefore takes only the values `± √(1 + tr w)`.

If `w = R q` with `Re q > 0` and `w ≠ 1`, take `a = 1 + q`, a pure quaternion `n` orthogonal to
`Im q`, and `u = Im q`. Then `(R a, R n)` and `(R (a u), R n)` both lie in the fibre over `w`,
with `tauM = 2 Re q` and `-2 Re q` respectively. By the intermediate value theorem a connected
fibre would contain a point with `tauM = 0`, which is impossible when `tr w > -1`.
-/

namespace OMA.S_mo_362009

open Matrix

/-- Rotation matrix of the quaternion `a + b i + c j + d k` (the matrix of `v ↦ q v q̄`). -/
def rot (a b c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c);
     2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b);
     2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d]

lemma rot_mul (a b c d e f g h : ℝ) : rot a b c d * rot e f g h =
    rot (a*e - b*f - c*g - d*h) (a*f + b*e + c*h - d*g) (a*g - b*h + c*e + d*f)
      (a*h + b*g - c*f + d*e) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma rot_transpose (a b c d : ℝ) : (rot a b c d)ᵀ = rot a (-b) (-c) (-d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot] <;> ring

lemma coe_inv (y : SO3) : ((y⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) = (y : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  show star (y : Matrix (Fin 3) (Fin 3) ℝ) = _
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma mem_SO3 {A : Matrix (Fin 3) (Fin 3) ℝ} (h1 : A * Aᵀ = 1) (h2 : A.det = 1) : A ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨h1, h2⟩

lemma rot_mem {a b c d : ℝ} (h : a^2+b^2+c^2+d^2 = 1) : rot a b c d ∈ SO3 := by
  apply mem_SO3
  · rw [rot_transpose, rot_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot] <;>
      first | ring1 | linear_combination (a^2+b^2+c^2+d^2+1) * h
  · rw [rot, Matrix.det_fin_three]; simp
    linear_combination ((a^2+b^2+c^2+d^2)^2 + (a^2+b^2+c^2+d^2) + 1) * h

lemma SO3_rel (w : SO3) :
    (w : Matrix (Fin 3) (Fin 3) ℝ) * (w : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 ∧
    (w : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (w : Matrix (Fin 3) (Fin 3) ℝ) = 1 ∧
    (w : Matrix (Fin 3) (Fin 3) ℝ).adjugate = (w : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  have h1 : (w : Matrix (Fin 3) (Fin 3) ℝ) * (w : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
    rw [← coe_inv]; exact congrArg Subtype.val (mul_inv_cancel w)
  have h2 : (w : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (w : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    rw [← coe_inv]; exact congrArg Subtype.val (inv_mul_cancel w)
  have hdet : (w : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := ((Matrix.mem_specialOrthogonalGroup_iff).mp w.2).2
  refine ⟨h1, h2, ?_⟩
  have h3 := Matrix.mul_adjugate (w : Matrix (Fin 3) (Fin 3) ℝ)
  rw [hdet, one_smul] at h3
  calc (w : Matrix (Fin 3) (Fin 3) ℝ).adjugate
      = ((w : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (w : Matrix (Fin 3) (Fin 3) ℝ)) * (w : Matrix (Fin 3) (Fin 3) ℝ).adjugate := by rw [h2, one_mul]
    _ = (w : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by rw [Matrix.mul_assoc, h3, Matrix.mul_one]


/-- Polynomial relations satisfied by the entries of a rotation matrix. -/
lemma SO3_ids (w : SO3) (W : Matrix (Fin 3) (Fin 3) ℝ) (hW : (w : Matrix (Fin 3) (Fin 3) ℝ) = W) :
    (W 2 1 - W 1 2) * (W 2 1 - W 1 2) = (1 + W 0 0 - W 1 1 - W 2 2) * (1 + (W 0 0 + W 1 1 + W 2 2)) ∧
    (W 0 2 - W 2 0) * (W 0 2 - W 2 0) = (1 - W 0 0 + W 1 1 - W 2 2) * (1 + (W 0 0 + W 1 1 + W 2 2)) ∧
    (W 1 0 - W 0 1) * (W 1 0 - W 0 1) = (1 - W 0 0 - W 1 1 + W 2 2) * (1 + (W 0 0 + W 1 1 + W 2 2)) ∧
    (W 2 1 - W 1 2) * (W 0 2 - W 2 0) = (W 0 1 + W 1 0) * (1 + (W 0 0 + W 1 1 + W 2 2)) ∧
    (W 2 1 - W 1 2) * (W 1 0 - W 0 1) = (W 0 2 + W 2 0) * (1 + (W 0 0 + W 1 1 + W 2 2)) ∧
    (W 0 2 - W 2 0) * (W 1 0 - W 0 1) = (W 1 2 + W 2 1) * (1 + (W 0 0 + W 1 1 + W 2 2)) := by
  obtain ⟨h1, h2, h3⟩ := SO3_rel w
  rw [hW] at h1 h2 h3
  have P : ∀ i j, (W * Wᵀ) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by rw [h1]
  have O : ∀ i j, (Wᵀ * W) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by rw [h2]
  have A : ∀ i j, W.adjugate i j = Wᵀ i j := fun i j => by rw [h3]
  have p00 := P 0 0; have p11 := P 1 1; have p01 := P 0 1; have p02 := P 0 2; have p12 := P 1 2
  have o00 := O 0 0; have o11 := O 1 1; have o22 := O 2 2; have o01 := O 0 1; have o02 := O 0 2
  have o12 := O 1 2
  have a00 := A 0 0; have a11 := A 1 1; have a22 := A 2 2; have a01 := A 0 1; have a10 := A 1 0
  have a02 := A 0 2; have a20 := A 2 0; have a12 := A 1 2; have a21 := A 2 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.adjugate_fin_three] at p00 p11 p01 p02 p12 o00 o11 o22 o01 o02 o12 a00 a11 a22 a01 a10 a02 a20 a12 a21
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination o11 + o22 - p00 + 2 * a00
  · linear_combination o00 + o22 - p11 + 2 * a11
  · linear_combination -o22 + p00 + p11 + 2 * a22
  · linear_combination -o01 - p01 + a01 + a10
  · linear_combination -o02 - p02 + a02 + a20
  · linear_combination -o12 - p12 + a12 + a21

/-- A rotation with `1 + tr w > 0` is the rotation of a unit quaternion. -/
lemma surj0 (w : SO3) (ht : 0 < 1 + ((w : Matrix (Fin 3) (Fin 3) ℝ) 0 0 +
    (w : Matrix (Fin 3) (Fin 3) ℝ) 1 1 + (w : Matrix (Fin 3) (Fin 3) ℝ) 2 2)) :
    ∃ a b c d : ℝ, a^2+b^2+c^2+d^2 = 1 ∧ rot a b c d = w := by
  set W := (w : Matrix (Fin 3) (Fin 3) ℝ) with hW
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := SO3_ids w W hW.symm
  set T := 1 + (W 0 0 + W 1 1 + W 2 2) with hT
  set r := Real.sqrt T with hr_def
  have hr : r ^ 2 = T := Real.sq_sqrt ht.le
  have hr0 : 0 < r := Real.sqrt_pos.mpr ht
  have hr1 : r ≠ 0 := hr0.ne'
  have haa : r / 2 * (r / 2) = T / 4 := by linear_combination hr / 4
  have hab : r / 2 * ((W 2 1 - W 1 2) / (2 * r)) = (W 2 1 - W 1 2) / 4 := by field_simp; ring
  have hac : r / 2 * ((W 0 2 - W 2 0) / (2 * r)) = (W 0 2 - W 2 0) / 4 := by field_simp; ring
  have had : r / 2 * ((W 1 0 - W 0 1) / (2 * r)) = (W 1 0 - W 0 1) / 4 := by field_simp; ring
  have key : ∀ x y z : ℝ, x * y = z * T → x / (2 * r) * (y / (2 * r)) = z / 4 := by
    intro x y z h
    rw [div_mul_div_comm, h, ← hr]; field_simp; ring
  have hbb := key _ _ _ i1
  have hcc := key _ _ _ i2
  have hdd := key _ _ _ i3
  have hbc := key _ _ _ i4
  have hbd := key _ _ _ i5
  have hcd := key _ _ _ i6
  refine ⟨r / 2, (W 2 1 - W 1 2) / (2 * r), (W 0 2 - W 2 0) / (2 * r), (W 1 0 - W 0 1) / (2 * r), ?_, ?_⟩
  · linear_combination haa + hbb + hcc + hdd + hT / 4
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rot]
    · linear_combination haa + hbb - hcc - hdd + hT / 4
    · linear_combination 2 * hbc - 2 * had
    · linear_combination 2 * hbd + 2 * hac
    · linear_combination 2 * hbc + 2 * had
    · linear_combination haa - hbb + hcc - hdd + hT / 4
    · linear_combination 2 * hcd - 2 * hab
    · linear_combination 2 * hbd - 2 * hac
    · linear_combination 2 * hcd + 2 * hab
    · linear_combination haa - hbb - hcc + hdd + hT / 4


lemma surj_of_mul (w : SO3) (e f g h : ℝ) (hD : rot e f g h * rot e f g h = 1)
    (he : e^2+f^2+g^2+h^2 = 1)
    (hw : ∃ a b c d : ℝ, a^2+b^2+c^2+d^2 = 1 ∧ rot a b c d = (w : Matrix (Fin 3) (Fin 3) ℝ) * rot e f g h) :
    ∃ a b c d : ℝ, a^2+b^2+c^2+d^2 = 1 ∧ rot a b c d = w := by
  obtain ⟨a, b, c, d, hu, hr⟩ := hw
  refine ⟨a*e - b*f - c*g - d*h, a*f + b*e + c*h - d*g, a*g - b*h + c*e + d*f,
    a*h + b*g - c*f + d*e, ?_, ?_⟩
  · linear_combination (e^2+f^2+g^2+h^2) * hu + he
  · rw [← rot_mul, hr, Matrix.mul_assoc, hD, Matrix.mul_one]

/-- Every rotation is the rotation of a unit quaternion. -/
lemma rot_surj (w : SO3) : ∃ a b c d : ℝ, a^2+b^2+c^2+d^2 = 1 ∧ rot a b c d = w := by
  set W := (w : Matrix (Fin 3) (Fin 3) ℝ) with hW
  have hcase : 0 < 1 + (W 0 0 + W 1 1 + W 2 2) ∨ 0 < 1 + W 0 0 - W 1 1 - W 2 2 ∨
      0 < 1 - W 0 0 + W 1 1 - W 2 2 ∨ 0 < 1 - W 0 0 - W 1 1 + W 2 2 := by
    by_contra hc; simp only [not_or, not_lt] at hc; linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  have hsq : ∀ (e f g h : ℝ) (he : e^2+f^2+g^2+h^2 = 1), rot e f g h * rot e f g h = 1 →
      (0 < 1 + (((w * ⟨rot e f g h, rot_mem he⟩ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) 0 0 +
        ((w * ⟨rot e f g h, rot_mem he⟩ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) 1 1 +
        ((w * ⟨rot e f g h, rot_mem he⟩ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) 2 2)) →
      ∃ a b c d : ℝ, a^2+b^2+c^2+d^2 = 1 ∧ rot a b c d = w := by
    intro e f g h he hD hpos
    exact surj_of_mul w e f g h hD he (surj0 _ hpos)
  rcases hcase with h0 | h1 | h2 | h3
  · exact surj0 w h0
  · refine hsq 0 1 0 0 (by norm_num) ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [rot, Matrix.mul_apply, Fin.sum_univ_three, ← hW]; linarith
  · refine hsq 0 0 1 0 (by norm_num) ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [rot, Matrix.mul_apply, Fin.sum_univ_three, ← hW]; linarith
  · refine hsq 0 0 0 1 (by norm_num) ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [rot, Matrix.mul_apply, Fin.sum_univ_three, ← hW]; linarith


/-! ### Quaternions -/

/-- The rotation of a quaternion (scaled by its squared norm). -/
def R (q : Quaternion ℝ) : Matrix (Fin 3) (Fin 3) ℝ := rot q.re q.imI q.imJ q.imK

/-- The rotation of a nonzero quaternion. -/
noncomputable def RN (q : Quaternion ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (Quaternion.normSq q)⁻¹ • R q

lemma R_mul (p q : Quaternion ℝ) : R (p * q) = R p * R q := by
  rw [R, R, R, rot_mul]; simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]

lemma R_star (q : Quaternion ℝ) : R (star q) = (R q)ᵀ := by
  rw [R, R, rot_transpose]; simp

lemma RN_mul (p q : Quaternion ℝ) : RN (p * q) = RN p * RN q := by
  rw [RN, RN, RN, R_mul, map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv, mul_comm]

lemma RN_star (q : Quaternion ℝ) : RN (star q) = (RN q)ᵀ := by
  rw [RN, RN, R_star, Quaternion.normSq_star, Matrix.transpose_smul]

lemma normSq_eq (q : Quaternion ℝ) : Quaternion.normSq q = q.re^2 + q.imI^2 + q.imJ^2 + q.imK^2 :=
  Quaternion.normSq_def' q

lemma RN_mem {q : Quaternion ℝ} (hq : q ≠ 0) : RN q ∈ SO3 := by
  have hN : Quaternion.normSq q ≠ 0 := by simpa using hq
  apply mem_SO3
  · rw [← RN_star, ← RN_mul, Quaternion.self_mul_star, RN]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, rot, Quaternion.normSq_coe] <;> field_simp
  · rw [RN, Matrix.det_smul, R, rot, Matrix.det_fin_three, normSq_eq]
    rw [normSq_eq] at hN
    simp
    field_simp
    ring

lemma RN_of_unit {q : Quaternion ℝ} (hq : Quaternion.normSq q = 1) : RN q = R q := by
  rw [RN, hq, inv_one, one_smul]

lemma trace_R (q : Quaternion ℝ) : (R q).trace = 4 * q.re ^ 2 - Quaternion.normSq q := by
  rw [normSq_eq, R, rot, Matrix.trace_fin_three]; simp; ring


/-- A quaternion from its four coordinates. -/
def mkQ (a b c d : ℝ) : Quaternion ℝ := ⟨a, b, c, d⟩

@[simp] lemma mkQ_re (a b c d : ℝ) : (mkQ a b c d).re = a := rfl
@[simp] lemma mkQ_imI (a b c d : ℝ) : (mkQ a b c d).imI = b := rfl
@[simp] lemma mkQ_imJ (a b c d : ℝ) : (mkQ a b c d).imJ = c := rfl
@[simp] lemma mkQ_imK (a b c d : ℝ) : (mkQ a b c d).imK = d := rfl

lemma comm_plus (q0 q1 q2 q3 n1 n2 n3 : ℝ) (hq : q0^2+q1^2+q2^2+q3^2 = 1)
    (hp : n1*q1+n2*q2+n3*q3 = 0) :
    (mkQ (1+q0) (q1) (q2) (q3)) * (mkQ 0 n1 n2 n3) * star (mkQ (1+q0) (q1) (q2) (q3)) *
      star (mkQ (0) (n1) (n2) (n3)) =
    (Quaternion.normSq (mkQ (1+q0) (q1) (q2) (q3)) *
      Quaternion.normSq (mkQ (0) (n1) (n2) (n3))) • (mkQ (q0) (q1) (q2) (q3)) := by
  rw [normSq_eq, normSq_eq]
  ext
  · simp
    linear_combination (-n1^2*q0 - n1^2 - n2^2*q0 - n2^2 - n3^2*q0 - n3^2) * hq + (2*n1*q1 + 2*n2*q2 + 2*n3*q3) * hp
  · simp
    linear_combination (-n1^2*q1 - n2^2*q1 - n3^2*q1) * hq + (-2*n1*q0 - 2*n1 + 2*n2*q3 - 2*n3*q2) * hp
  · simp
    linear_combination (-n1^2*q2 - n2^2*q2 - n3^2*q2) * hq + (-2*n1*q3 - 2*n2*q0 - 2*n2 + 2*n3*q1) * hp
  · simp
    linear_combination (-n1^2*q3 - n2^2*q3 - n3^2*q3) * hq + (2*n1*q2 - 2*n2*q1 - 2*n3*q0 - 2*n3) * hp

lemma comm_minus (q0 q1 q2 q3 n1 n2 n3 : ℝ) (hq : q0^2+q1^2+q2^2+q3^2 = 1)
    (hp : n1*q1+n2*q2+n3*q3 = 0) :
    ((mkQ (1+q0) (q1) (q2) (q3)) * (mkQ 0 q1 q2 q3)) * (mkQ 0 n1 n2 n3) *
      star ((mkQ (1+q0) (q1) (q2) (q3)) * (mkQ 0 q1 q2 q3)) * star (mkQ (0) (n1) (n2) (n3)) =
    (-(Quaternion.normSq ((mkQ (1+q0) (q1) (q2) (q3)) * (mkQ 0 q1 q2 q3)) *
      Quaternion.normSq (mkQ (0) (n1) (n2) (n3)))) • (mkQ (q0) (q1) (q2) (q3)) := by
  rw [normSq_eq, normSq_eq]
  ext
  · simp
    linear_combination (n1^2*q0*q1^2 + n1^2*q0*q2^2 + n1^2*q0*q3^2 + 3*n1^2*q1^2 + n1^2*q2^2 + n1^2*q3^2 + 4*n1*n2*q1*q2 + 4*n1*n3*q1*q3 + n2^2*q0*q1^2 + n2^2*q0*q2^2 + n2^2*q0*q3^2 + n2^2*q1^2 + 3*n2^2*q2^2 + n2^2*q3^2 + 4*n2*n3*q2*q3 + n3^2*q0*q1^2 + n3^2*q0*q2^2 + n3^2*q0*q3^2 + n3^2*q1^2 + n3^2*q2^2 + 3*n3^2*q3^2) * hq + (4*n1*q0*q1 - 2*n1*q1^3 - 2*n1*q1*q2^2 - 2*n1*q1*q3^2 + 4*n1*q1 + 4*n2*q0*q2 - 2*n2*q1^2*q2 - 2*n2*q2^3 - 2*n2*q2*q3^2 + 4*n2*q2 + 4*n3*q0*q3 - 2*n3*q1^2*q3 - 2*n3*q2^2*q3 - 2*n3*q3^3 + 4*n3*q3) * hp
  · simp
    linear_combination (n1^2*q1^3 + n1^2*q1*q2^2 + n1^2*q1*q3^2 + 2*n1*n2*q1*q3 - 2*n1*n3*q1*q2 + n2^2*q1^3 + n2^2*q1*q2^2 + n2^2*q1*q3^2 + 2*n2^2*q2*q3 - 2*n2*n3*q2^2 + 2*n2*n3*q3^2 + n3^2*q1^3 + n3^2*q1*q2^2 + n3^2*q1*q3^2 - 2*n3^2*q2*q3) * hq + (2*n1*q0*q1^2 + 2*n1*q0*q2^2 + 2*n1*q0*q3^2 + 2*n1*q1^2 + 2*n1*q2^2 + 2*n1*q3^2 + 4*n2*q0*q3 - 2*n2*q1^2*q3 - 2*n2*q2^2*q3 - 2*n2*q3^3 + 4*n2*q3 - 4*n3*q0*q2 + 2*n3*q1^2*q2 + 2*n3*q2^3 + 2*n3*q2*q3^2 - 4*n3*q2) * hp
  · simp
    linear_combination (n1^2*q1^2*q2 - 2*n1^2*q1*q3 + n1^2*q2^3 + n1^2*q2*q3^2 - 2*n1*n2*q2*q3 + 2*n1*n3*q1^2 - 2*n1*n3*q3^2 + n2^2*q1^2*q2 + n2^2*q2^3 + n2^2*q2*q3^2 + 2*n2*n3*q1*q2 + n3^2*q1^2*q2 + 2*n3^2*q1*q3 + n3^2*q2^3 + n3^2*q2*q3^2) * hq + (-4*n1*q0*q3 + 2*n1*q1^2*q3 + 2*n1*q2^2*q3 + 2*n1*q3^3 - 4*n1*q3 + 2*n2*q0*q1^2 + 2*n2*q0*q2^2 + 2*n2*q0*q3^2 + 2*n2*q1^2 + 2*n2*q2^2 + 2*n2*q3^2 + 4*n3*q0*q1 - 2*n3*q1^3 - 2*n3*q1*q2^2 - 2*n3*q1*q3^2 + 4*n3*q1) * hp
  · simp
    linear_combination (n1^2*q1^2*q3 + 2*n1^2*q1*q2 + n1^2*q2^2*q3 + n1^2*q3^3 - 2*n1*n2*q1^2 + 2*n1*n2*q2^2 + 2*n1*n3*q2*q3 + n2^2*q1^2*q3 - 2*n2^2*q1*q2 + n2^2*q2^2*q3 + n2^2*q3^3 - 2*n2*n3*q1*q3 + n3^2*q1^2*q3 + n3^2*q2^2*q3 + n3^2*q3^3) * hq + (4*n1*q0*q2 - 2*n1*q1^2*q2 - 2*n1*q2^3 - 2*n1*q2*q3^2 + 4*n1*q2 - 4*n2*q0*q1 + 2*n2*q1^3 + 2*n2*q1*q2^2 + 2*n2*q1*q3^2 - 4*n2*q1 + 2*n3*q0*q1^2 + 2*n3*q0*q2^2 + 2*n3*q0*q3^2 + 2*n3*q1^2 + 2*n3*q2^2 + 2*n3*q3^2) * hp


/-! ### `SO(3)` is connected -/

lemma continuous_rot {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous fun x => rot (a x) (b x) (c x) (d x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [rot] <;> fun_prop

instance : ConnectedSpace SO3 := by
  have h4 : (1 : Cardinal) < Module.rank ℝ (Quaternion ℝ) := by
    rw [Quaternion.rank_eq_four]; norm_num
  have : ConnectedSpace (Metric.sphere (0 : Quaternion ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere h4 0 zero_le_one)
  have hunit : ∀ q : Metric.sphere (0 : Quaternion ℝ) 1, Quaternion.normSq (q : Quaternion ℝ) = 1 := by
    intro q
    have h := q.2
    rw [mem_sphere_zero_iff_norm] at h
    rw [Quaternion.normSq_eq_norm_mul_self, h, mul_one]
  have hmem : ∀ q : Metric.sphere (0 : Quaternion ℝ) 1, R (q : Quaternion ℝ) ∈ SO3 := by
    intro q
    have h := hunit q
    rw [normSq_eq] at h
    exact rot_mem h
  refine Function.Surjective.connectedSpace (f := fun q : Metric.sphere (0 : Quaternion ℝ) 1 => (⟨R (q : Quaternion ℝ), hmem q⟩ : SO3)) ?_ ?_
  · intro w
    obtain ⟨a, b, c, d, hu, hr⟩ := rot_surj w
    have hn : Quaternion.normSq (mkQ a b c d) = 1 := by rw [normSq_eq]; simpa using hu
    refine ⟨⟨mkQ a b c d, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      have h := Quaternion.normSq_eq_norm_mul_self (mkQ a b c d)
      rw [hn] at h
      nlinarith [norm_nonneg (mkQ a b c d)]
    · exact Subtype.ext hr
  · refine Continuous.subtype_mk ?_ _
    exact continuous_rot (Quaternion.continuous_re.comp continuous_subtype_val)
      (Quaternion.continuous_imI.comp continuous_subtype_val)
      (Quaternion.continuous_imJ.comp continuous_subtype_val)
      (Quaternion.continuous_imK.comp continuous_subtype_val)


/-! ### A continuous function separating the two halves of a fibre -/

/-- For rotations `y = R p`, `z = R q` of unit quaternions this equals `2 Re (p q p⁻¹ q⁻¹)`. -/
noncomputable def tauM (y z : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  1 + y.trace + z.trace + (y * z).trace -
    ((1 + y.trace) * (1 + z.trace) - ((y 2 1 - y 1 2) * (z 2 1 - z 1 2) +
      (y 0 2 - y 2 0) * (z 0 2 - z 2 0) + (y 1 0 - y 0 1) * (z 1 0 - z 0 1))) / 2

lemma continuous_tauM : Continuous fun x : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ =>
    tauM x.1 x.2 := by
  unfold tauM; fun_prop

lemma tau_RN (p q : Quaternion ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    tauM (RN p) (RN q) * (Quaternion.normSq p * Quaternion.normSq q) =
      2 * (p * q * star p * star q).re := by
  have hp' : Quaternion.normSq p ≠ 0 := by simpa using hp
  have hq' : Quaternion.normSq q ≠ 0 := by simpa using hq
  rw [normSq_eq] at hp' hq' ⊢
  simp [tauM, RN, R, rot, normSq_eq, Matrix.trace_fin_three]
  field_simp
  ring

lemma tau_R (p q : Quaternion ℝ) (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1) :
    tauM (R p) (R q) = 2 * (p * q * star p * star q).re := by
  have hp0 : p ≠ 0 := by intro h; rw [h, map_zero] at hp; exact zero_ne_one hp
  have hq0 : q ≠ 0 := by intro h; rw [h, map_zero] at hq; exact zero_ne_one hq
  have h := tau_RN p q hp0 hq0
  rwa [RN_of_unit hp, RN_of_unit hq, hp, hq, mul_one, mul_one] at h

lemma coe_comm (y z : SO3) : ((y * z * y⁻¹ * z⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) =
    (y : Matrix (Fin 3) (Fin 3) ℝ) * z * (y : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (z : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, coe_inv, coe_inv]

lemma tau_sq (y z : SO3) :
    tauM y z ^ 2 = 1 + Matrix.trace ((y * z * y⁻¹ * z⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨a, b, c, d, hu, hy⟩ := rot_surj y
  obtain ⟨e, f, g, h, hv, hz⟩ := rot_surj z
  have hp : Quaternion.normSq (mkQ a b c d) = 1 := by rw [normSq_eq]; simpa using hu
  have hq : Quaternion.normSq (mkQ e f g h) = 1 := by rw [normSq_eq]; simpa using hv
  have hyR : (y : Matrix (Fin 3) (Fin 3) ℝ) = R (mkQ a b c d) := hy.symm
  have hzR : (z : Matrix (Fin 3) (Fin 3) ℝ) = R (mkQ e f g h) := hz.symm
  rw [coe_comm, hyR, hzR, ← R_star, ← R_star, ← R_mul, ← R_mul, ← R_mul, trace_R,
    tau_R _ _ hp hq]
  simp only [map_mul, Quaternion.normSq_star, hp, hq, mul_one]
  ring

lemma RN_smul (r : ℝ) (q : Quaternion ℝ) (hr : r ≠ 0) : RN (r • q) = RN q := by
  have hR : R (r • q) = (r ^ 2) • R q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, rot] <;> ring
  rw [RN, RN, hR, Quaternion.normSq_smul, smul_smul]
  by_cases hq : Quaternion.normSq q = 0
  · rw [hq]; simp
  · congr 1; field_simp


/-! ### Every fibre over `w ≠ 1` with `tr w > -1` is disconnected -/

lemma fiber_not_preconnected (w : SO3) (h1 : -1 < Matrix.trace (w : Matrix (Fin 3) (Fin 3) ℝ))
    (h2 : w ≠ 1) : ¬ PreconnectedSpace (fiber w) := by
  intro hpc
  obtain ⟨a, b, c, d, hu, hr⟩ := rot_surj w
  have htr : Matrix.trace (w : Matrix (Fin 3) (Fin 3) ℝ) = 4 * a ^ 2 - 1 := by
    rw [← hr]; simp [rot, Matrix.trace_fin_three]; linear_combination (-1 : ℝ) * hu
  have ha0 : a ≠ 0 := by
    intro h; rw [htr, h] at h1; norm_num at h1
  obtain ⟨q0, q1, q2, q3, hq, hqw, hq0⟩ : ∃ q0 q1 q2 q3 : ℝ, q0^2+q1^2+q2^2+q3^2 = 1 ∧
      rot q0 q1 q2 q3 = w ∧ 0 < q0 := by
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · refine ⟨-a, -b, -c, -d, by linear_combination hu, ?_, by linarith⟩
      rw [← hr]; ext i j; fin_cases i <;> fin_cases j <;> simp [rot]
    · exact ⟨a, b, c, d, hu, hr, hpos⟩
  have hv : q1 ≠ 0 ∨ q2 ≠ 0 ∨ q3 ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    obtain ⟨e1, e2, e3⟩ := hc
    apply h2
    apply Subtype.ext
    rw [← hqw, e1, e2, e3]
    rw [e1, e2, e3] at hq
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot] <;> linear_combination hq
  obtain ⟨n1, n2, n3, hn, hperp⟩ : ∃ n1 n2 n3 : ℝ, mkQ 0 n1 n2 n3 ≠ 0 ∧
      n1 * q1 + n2 * q2 + n3 * q3 = 0 := by
    by_cases h12 : q1 = 0 ∧ q2 = 0
    · refine ⟨1, 0, 0, ?_, by rw [h12.1]; ring⟩
      intro h; rw [show (0 : Quaternion ℝ) = mkQ 0 0 0 0 from rfl] at h; have := congrArg (fun x : Quaternion ℝ => x.imI) h; simp at this
    · refine ⟨q2, -q1, 0, ?_, by ring⟩
      intro h; apply h12
      rw [show (0 : Quaternion ℝ) = mkQ 0 0 0 0 from rfl] at h
      have e1 := congrArg (fun x : Quaternion ℝ => x.imI) h
      have e2 := congrArg (fun x : Quaternion ℝ => x.imJ) h
      simp at e1 e2
      exact ⟨by linarith, e1⟩
  have hA : mkQ (1 + q0) q1 q2 q3 ≠ 0 := by
    intro h; rw [show (0 : Quaternion ℝ) = mkQ 0 0 0 0 from rfl] at h; have := congrArg (fun x : Quaternion ℝ => x.re) h; simp at this; linarith
  have hU : mkQ 0 q1 q2 q3 ≠ 0 := by
    intro h
    rw [show (0 : Quaternion ℝ) = mkQ 0 0 0 0 from rfl] at h
    have e1 := congrArg (fun x : Quaternion ℝ => x.imI) h
    have e2 := congrArg (fun x : Quaternion ℝ => x.imJ) h
    have e3 := congrArg (fun x : Quaternion ℝ => x.imK) h
    simp at e1 e2 e3
    rcases hv with h' | h' | h'
    · exact h' e1
    · exact h' e2
    · exact h' e3
  have hA2 : mkQ (1 + q0) q1 q2 q3 * mkQ 0 q1 q2 q3 ≠ 0 := mul_ne_zero hA hU
  have hQ1 : Quaternion.normSq (mkQ q0 q1 q2 q3) = 1 := by rw [normSq_eq]; simpa using hq
  have hRQ : RN (mkQ q0 q1 q2 q3) = w := by rw [RN_of_unit hQ1]; exact hqw
  have hNA : Quaternion.normSq (mkQ (1 + q0) q1 q2 q3) ≠ 0 := by simpa using hA
  have hNA2 : Quaternion.normSq (mkQ (1 + q0) q1 q2 q3 * mkQ 0 q1 q2 q3) ≠ 0 := by simpa using hA2
  have hNn : Quaternion.normSq (mkQ 0 n1 n2 n3) ≠ 0 := by simpa using hn
  have hplus := comm_plus q0 q1 q2 q3 n1 n2 n3 hq hperp
  have hminus := comm_minus q0 q1 q2 q3 n1 n2 n3 hq hperp
  have memP : ((⟨RN (mkQ (1 + q0) q1 q2 q3), RN_mem hA⟩ : SO3), (⟨RN (mkQ 0 n1 n2 n3), RN_mem hn⟩ : SO3))
      ∈ fiber w := by
    show _ * _ * _⁻¹ * _⁻¹ = w
    apply Subtype.ext
    rw [coe_comm]
    show RN _ * RN _ * (RN _)ᵀ * (RN _)ᵀ = _
    rw [← RN_star, ← RN_star, ← RN_mul, ← RN_mul, ← RN_mul, hplus,
      RN_smul _ _ (mul_ne_zero hNA hNn), hRQ]
  have memM : ((⟨RN (mkQ (1 + q0) q1 q2 q3 * mkQ 0 q1 q2 q3), RN_mem hA2⟩ : SO3),
      (⟨RN (mkQ 0 n1 n2 n3), RN_mem hn⟩ : SO3)) ∈ fiber w := by
    show _ * _ * _⁻¹ * _⁻¹ = w
    apply Subtype.ext
    rw [coe_comm]
    show RN _ * RN _ * (RN _)ᵀ * (RN _)ᵀ = _
    rw [← RN_star, ← RN_star, ← RN_mul, ← RN_mul, ← RN_mul, hminus,
      RN_smul _ _ (neg_ne_zero.mpr (mul_ne_zero hNA2 hNn)), hRQ]
  let g : fiber w → ℝ := fun p => tauM (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ) (p.1.2 : Matrix (Fin 3) (Fin 3) ℝ)
  have hg : Continuous g := continuous_tauM.comp
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have gP : g ⟨_, memP⟩ = 2 * q0 := by
    have h := tau_RN _ _ hA hn
    rw [hplus] at h
    simp only [Quaternion.re_smul, mkQ_re, smul_eq_mul] at h
    show tauM (RN (mkQ (1 + q0) q1 q2 q3)) (RN (mkQ 0 n1 n2 n3)) = 2 * q0
    have hne := mul_ne_zero hNA hNn
    field_simp at h ⊢
    linear_combination h
  have gM : g ⟨_, memM⟩ = -(2 * q0) := by
    have h := tau_RN _ _ hA2 hn
    rw [hminus] at h
    simp only [Quaternion.re_smul, mkQ_re, smul_eq_mul] at h
    show tauM (RN (mkQ (1 + q0) q1 q2 q3 * mkQ 0 q1 q2 q3)) (RN (mkQ 0 n1 n2 n3)) = -(2 * q0)
    have hne := mul_ne_zero hNA2 hNn
    field_simp at h ⊢
    linear_combination h
  obtain ⟨p, hp0⟩ : (0 : ℝ) ∈ Set.range g :=
    intermediate_value_univ ⟨_, memM⟩ ⟨_, memP⟩ hg ⟨by rw [gM]; linarith, by rw [gP]; linarith⟩
  have hsq := tau_sq p.1.1 p.1.2
  have hpw : p.1.1 * p.1.2 * p.1.1⁻¹ * p.1.2⁻¹ = w := p.2
  rw [hpw] at hsq
  have : g p = tauM (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ) (p.1.2 : Matrix (Fin 3) (Fin 3) ℝ) := rfl
  rw [← this, hp0] at hsq
  linarith

end OMA.S_mo_362009

/-- Over every `w ∈ SO(3)` with `w ≠ 1` and `tr w > -1` the fibre of the commutator map is
disconnected, so no dense set of fibres is homeomorphic to the connected group `SO(3)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362009.main) := by
  rintro ⟨S, hS, hSf⟩
  have hV : IsOpen ({w : OMA.S_mo_362009.SO3 | -1 < Matrix.trace (w : Matrix (Fin 3) (Fin 3) ℝ)} ∩
      {w : OMA.S_mo_362009.SO3 | w ≠ 1}) := by
    refine IsOpen.inter (isOpen_lt continuous_const ?_) isOpen_ne
    exact continuous_subtype_val.matrix_trace
  have hVne : ({w : OMA.S_mo_362009.SO3 | -1 < Matrix.trace (w : Matrix (Fin 3) (Fin 3) ℝ)} ∩
      {w : OMA.S_mo_362009.SO3 | w ≠ 1}).Nonempty := by
    refine ⟨⟨OMA.S_mo_362009.rot (3/5) (4/5) 0 0, OMA.S_mo_362009.rot_mem (by norm_num)⟩, ?_, ?_⟩
    · simp [OMA.S_mo_362009.rot, Matrix.trace_fin_three]; norm_num
    · intro h
      have := congrArg (fun m : OMA.S_mo_362009.SO3 => (m : Matrix (Fin 3) (Fin 3) ℝ) 1 1) h
      simp [OMA.S_mo_362009.rot] at this
      norm_num at this
  obtain ⟨w, ⟨hw1, hw2⟩, hwS⟩ := hS.inter_open_nonempty _ hV hVne
  obtain ⟨e⟩ := hSf w hwS
  have : ConnectedSpace (OMA.S_mo_362009.fiber w) := e.connectedSpace_iff.mpr inferInstance
  exact OMA.S_mo_362009.fiber_not_preconnected w hw1 hw2 inferInstance

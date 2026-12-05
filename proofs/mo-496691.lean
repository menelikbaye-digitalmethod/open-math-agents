import OMAStatements.S_mo_496691
import Mathlib
open OMA.S_mo_496691
private lemma lift_inj : Function.Injective realMat := by
  intro A B h
  ext i j
  have hh : (A i j : ℝ) = B i j := congrFun (congrFun h i) j
  exact_mod_cast hh
private lemma normal_mem (p : ℕ) (D : M) (hd : D ∈ integralSL) {B : M} (hb : B ∈ conjSet D (Gamma p)) : B ∈ Gamma p := by
  obtain ⟨U, hu, rfl⟩ := hd
  obtain ⟨_, ⟨A, ha, rfl, s, hs, h⟩, rfl⟩ := hb
  let V := U * A * U.adjugate
  have hl : realMat V = realMat U * realMat A * (realMat U).adjugate := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, realMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  refine ⟨V, ?_, hl, s, hs, ?_⟩
  · simp [V, Matrix.det_mul, Matrix.det_adjugate, hu, ha]
  · choose K hK using h
    let L : Z := Matrix.of K
    have eq : A - s • (1 : Z) = (p:ℤ) • L := by ext i j; exact hK i j
    have eq' : V - s • (1 : Z) = (p:ℤ) • (U * L * U.adjugate) := by
      calc
        _ = U * (A - s • (1 : Z)) * U.adjugate := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.mul_adjugate, hu, one_smul, V]
        _ = _ := by rw [eq, Matrix.mul_smul, Matrix.smul_mul]
    intro i j
    exact ⟨_, congrFun (congrFun eq' i) j⟩
theorem OMA.solution : type_of% @OMA.S_mo_496691.main := by
  intro p hp
  let r := Real.sqrt p
  have hp0 : p ≠ 0 := by omega
  have hr : r ≠ 0 := by dsimp [r]; positivity
  have hr2 : r*r = (p:ℝ) := by simpa [r] using Real.mul_self_sqrt (Nat.cast_nonneg p : (0:ℝ) ≤ p)
  let C : M := !![r,0;0,r⁻¹]
  have hc : C.det = 1 := by simp [C, Matrix.det_fin_two, hr]
  have calcC (A : Z) : C * realMat A * C.adjugate = !![(A 0 0:ℝ), (p:ℝ)*A 0 1; (A 1 0:ℝ)/(p:ℝ), (A 1 1:ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, realMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two, ← hr2] <;> field_simp <;> ring
  refine ⟨C, hc, ?_, ?_⟩
  · rintro _ ⟨_, ⟨A, ha, rfl, s, hs, h⟩, rfl⟩
    obtain ⟨k,hk⟩ := h 1 0
    simp at hk
    let B : Z := !![A 0 0, (p:ℤ)*A 0 1;k,A 1 1]
    refine ⟨B, ?_, ?_⟩
    · rw [Matrix.det_fin_two, hk] at ha
      simpa [B, Matrix.det_fin_two, mul_assoc, mul_left_comm, mul_comm] using ha
    · change realMat B = C * realMat A * C.adjugate
      rw [calcC]; ext i j; fin_cases i <;> fin_cases j <;> simp [B,realMat,hk,hp0]
  · intro D hd he
    let A : Z := !![1,0;(p:ℤ),1]
    have ha : realMat A ∈ Gamma p := by
      refine ⟨A, by simp [A,Matrix.det_fin_two], rfl, 1, Or.inl rfl, ?_⟩
      intro i j; fin_cases i <;> fin_cases j <;> simp [A,Matrix.one_fin_two]
    have hb : C * realMat A * C.adjugate ∈ conjSet D (Gamma p) := by rw [he]; exact ⟨_,ha,rfl⟩
    obtain ⟨B, _, hB, s, _, h⟩ := normal_mem p D hd hb
    let T : Z := !![1,0;1,1]
    have eq : B = T := lift_inj (by rw [hB,calcC]; ext i j; fin_cases i <;> fin_cases j <;> simp [A,T,realMat,hp0])
    subst B
    have bad : (p:ℤ) ∣ 1 := by simpa [T] using h 1 0
    have := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) bad
    omega

import OMAStatements.S_mo_224007
import Mathlib

namespace OMA.P_mo_224007

open OMA.S_mo_224007

/-- The hyperbolic form `x 0 * x 1` on `ℤ²`. -/
noncomputable def Q2 : QuadraticForm ℤ (Fin 2 → ℤ) :=
  QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 1)

lemma Q2_apply (x : Fin 2 → ℤ) : Q2 x = x 0 * x 1 := by
  simp [Q2]

def x0 : Fin 2 → ℤ := ![2, 3]

lemma empty (T : ℝ) : quadZerosCong 2 Q2 T 6 x0 = ∅ := by
  ext x
  simp only [quadZerosCong, quadZeros, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨-, hQ⟩, hc⟩
  rw [Q2_apply] at hQ
  have h0 := hc 0
  have h1 := hc 1
  simp only [x0, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  push_cast at h0 h1
  rcases mul_eq_zero.mp hQ with h | h
  · rw [h] at h0
    omega
  · rw [h] at h1
    omega

lemma local_ok (M : ℕ) (hM : 0 < M) :
    ∃ x : Fin 2 → ℤ, (∀ i, ((6 : ℕ) : ℤ) ∣ (x i - x0 i)) ∧ (M : ℤ) ∣ Q2 x := by
  obtain ⟨e, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hM.ne'
  refine ⟨![2 * 4 ^ e, 3 * o], ?_, ?_⟩
  · intro i
    fin_cases i
    · simp only [x0, Fin.zero_eta, Matrix.cons_val_zero]
      have h3 : (3 : ℤ) ∣ 4 ^ e - 1 := by
        have := sub_one_dvd_pow_sub_one (4 : ℤ) e
        simpa using this
      obtain ⟨c, hc⟩ := h3
      refine ⟨c, ?_⟩
      push_cast
      linarith
    · simp only [x0, Fin.mk_one, Matrix.cons_val_one]
      obtain ⟨c, hc⟩ := ho
      refine ⟨c, ?_⟩
      push_cast
      rw [hc]
      push_cast
      ring
  · rw [Q2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨2 ^ e * 6, ?_⟩
    push_cast
    have : (4 : ℤ) ^ e = 2 ^ e * 2 ^ e := by
      rw [← mul_pow]; norm_num
    rw [this]
    ring

lemma det_ne : (Matrix.of fun i j : Fin 2 =>
    QuadraticMap.polar Q2 (Pi.single i 1) (Pi.single j 1)).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp [QuadraticMap.polar, Q2_apply, Pi.single_apply]

end OMA.P_mo_224007

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224007.main) := by
  intro h
  have h1 := h 2 OMA.P_mo_224007.Q2 OMA.P_mo_224007.det_ne
    ⟨![1, 1], by simp [OMA.P_mo_224007.Q2_apply]⟩
    ⟨![1, -1], by simp [OMA.P_mo_224007.Q2_apply]⟩
    ⟨![1, 0], by simp, by simp [OMA.P_mo_224007.Q2_apply]⟩
    6 (by norm_num) OMA.P_mo_224007.x0 OMA.P_mo_224007.local_ok
  simp only [OMA.P_mo_224007.empty, Set.ncard_empty, Nat.cast_zero, zero_div] at h1
  rw [Filter.liminf_const] at h1
  exact lt_irrefl _ h1

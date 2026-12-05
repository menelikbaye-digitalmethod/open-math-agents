import OMAStatements.S_mo_21380
import Mathlib

-- A is reduced: modulo the ideal every polynomial reduces to r0(x) + r1(x) y + r2(x) z + r3(x) y z,
-- and evaluating on the four lines t (1, +-1, +-1) forces all ri = 0, so the ideal is radical.
-- Rep_2(A) is not reduced: with q_k the (0,1) entry and A_k the trace of matrix k, the element
-- h = (q1^2-q0^2)(q2^2-q0^2)(q2^2-q1^2) q0 A0 has h^2 in the ideal (explicit linear combinations),
-- while the dual-number point (l_k N + c_k eps I) kills the ideal and sends h to 1440 eps.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_21380
open OMA.S_mo_21380 MvPolynomial

noncomputable def phi (e1 e2 : ℂ) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C e1 * Polynomial.X, Polynomial.C e2 * Polynomial.X]

noncomputable def nf (r : Fin 4 → Polynomial ℂ) : MvPolynomial (Fin 3) ℂ :=
  Polynomial.aeval (X 0) (r 0) + Polynomial.aeval (X 0) (r 1) * X 1 +
    Polynomial.aeval (X 0) (r 2) * X 2 + Polynomial.aeval (X 0) (r 3) * (X 1 * X 2)

lemma g1 : (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 3) ℂ) ∈ J := Ideal.subset_span (by simp)
lemma g2 : (X 0 ^ 2 - X 2 ^ 2 : MvPolynomial (Fin 3) ℂ) ∈ J := Ideal.subset_span (by simp)

lemma exists_nf (f : MvPolynomial (Fin 3) ℂ) : ∃ r : Fin 4 → Polynomial ℂ, f - nf r ∈ J := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨![Polynomial.C a, 0, 0, 0], ?_⟩
    simp [nf]
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    refine ⟨r + s, ?_⟩
    have : p + q - nf (r + s) = (p - nf r) + (q - nf s) := by
      simp only [nf, Pi.add_apply, map_add]; ring
    rw [this]; exact J.add_mem hr hs
  | mul_X p n hp =>
    obtain ⟨r, hr⟩ := hp
    fin_cases n
    · refine ⟨fun i => Polynomial.X * r i, ?_⟩
      have : p * X 0 - nf (fun i => Polynomial.X * r i) = (p - nf r) * X 0 := by
        simp only [nf, map_mul, Polynomial.aeval_X]; ring
      simp only [Fin.zero_eta] at this ⊢
      rw [this]; exact J.mul_mem_right _ hr
    · refine ⟨![Polynomial.X ^ 2 * r 1, r 0, Polynomial.X ^ 2 * r 3, r 2], ?_⟩
      have : p * X 1 - nf ![Polynomial.X ^ 2 * r 1, r 0, Polynomial.X ^ 2 * r 3, r 2] =
          (p - nf r) * X 1 - (Polynomial.aeval (X 0) (r 1) + Polynomial.aeval (X 0) (r 3) * X 2) *
            (X 0 ^ 2 - X 1 ^ 2) := by
        simp [nf]
        ring
      simp only [Fin.mk_one] at this ⊢
      rw [this]; exact J.sub_mem (J.mul_mem_right _ hr) (J.mul_mem_left _ g1)
    · refine ⟨![Polynomial.X ^ 2 * r 2, Polynomial.X ^ 2 * r 3, r 0, r 1], ?_⟩
      have : p * X 2 - nf ![Polynomial.X ^ 2 * r 2, Polynomial.X ^ 2 * r 3, r 0, r 1] =
          (p - nf r) * X 2 - (Polynomial.aeval (X 0) (r 2) + Polynomial.aeval (X 0) (r 3) * X 1) *
            (X 0 ^ 2 - X 2 ^ 2) := by
        simp [nf]
        ring
      rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl] at *
      rw [this]; exact J.sub_mem (J.mul_mem_right _ hr) (J.mul_mem_left _ g2)

lemma phi_J (e1 e2 : ℂ) (h1 : e1 ^ 2 = 1) (h2 : e2 ^ 2 = 1) (f : MvPolynomial (Fin 3) ℂ) (hf : f ∈ J) :
    phi e1 e2 f = 0 := by
  have : J ≤ RingHom.ker (phi e1 e2 : MvPolynomial (Fin 3) ℂ →+* Polynomial ℂ) := by
    rw [J, Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.coe_coe, phi, map_sub, map_pow, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_pow, ← map_pow, h1]; simp
    · simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.coe_coe, phi, map_sub, map_pow, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [mul_pow, ← map_pow, h2]; simp
  exact this hf

lemma phi_nf (e1 e2 : ℂ) (r : Fin 4 → Polynomial ℂ) :
    phi e1 e2 (nf r) = r 0 + r 1 * (Polynomial.C e1 * Polynomial.X) + r 2 * (Polynomial.C e2 * Polynomial.X) +
      r 3 * (Polynomial.C e1 * Polynomial.X * (Polynomial.C e2 * Polynomial.X)) := by
  have hc : ∀ p : Polynomial ℂ, phi e1 e2 (Polynomial.aeval (X 0) p) = p := by
    intro p
    rw [← Polynomial.aeval_algHom_apply]
    simp [phi]
  simp only [nf, map_add, map_mul, hc]
  simp [phi]

lemma J_isRadical : J.IsRadical := by
  intro f ⟨n, hn⟩
  obtain ⟨r, hr⟩ := exists_nf f
  have key : ∀ e1 e2 : ℂ, e1 ^ 2 = 1 → e2 ^ 2 = 1 → phi e1 e2 (nf r) = 0 := by
    intro e1 e2 h1 h2
    have hf : phi e1 e2 f = 0 :=
      IsReduced.eq_zero _ ⟨n, by rw [← map_pow]; exact phi_J e1 e2 h1 h2 _ hn⟩
    have := phi_J e1 e2 h1 h2 _ hr
    rw [map_sub, hf, zero_sub, neg_eq_zero] at this
    exact this
  have k1 := key 1 1 (by norm_num) (by norm_num)
  have k2 := key (-1) 1 (by norm_num) (by norm_num)
  have k3 := key 1 (-1) (by norm_num) (by norm_num)
  have k4 := key (-1) (-1) (by norm_num) (by norm_num)
  rw [phi_nf] at k1 k2 k3 k4
  simp only [map_one, map_neg, one_mul, neg_mul] at k1 k2 k3 k4
  have hX : (Polynomial.X : Polynomial ℂ) ≠ 0 := Polynomial.X_ne_zero
  have h4 : (4 : Polynomial ℂ) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num at this
  have e0 : 4 * r 0 = 0 := by linear_combination k1 + k2 + k3 + k4
  have e1 : 4 * (Polynomial.X * r 1) = 0 := by linear_combination k1 - k2 + k3 - k4
  have e2 : 4 * (Polynomial.X * r 2) = 0 := by linear_combination k1 + k2 - k3 - k4
  have e3 : 4 * (Polynomial.X ^ 2 * r 3) = 0 := by linear_combination k1 - k2 - k3 + k4
  have r0 : r 0 = 0 := (mul_eq_zero.mp e0).resolve_left h4
  have r1 : r 1 = 0 := ((mul_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left h4)).resolve_left hX)
  have r2 : r 2 = 0 := ((mul_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left h4)).resolve_left hX)
  have r3 : r 3 = 0 := ((mul_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left h4)).resolve_left
    (pow_ne_zero 2 hX))
  have : nf r = 0 := by simp [nf, r0, r1, r2, r3]
  rw [this, sub_zero] at hr
  exact hr


noncomputable def hw : MvPolynomial V ℂ :=
  (X (1, 0, 1) ^ 2 - X (0, 0, 1) ^ 2) * (X (2, 0, 1) ^ 2 - X (0, 0, 1) ^ 2) *
    (X (2, 0, 1) ^ 2 - X (1, 0, 1) ^ 2) * (X (0, 0, 1) * (X (0, 0, 0) + X (0, 1, 1)))

lemma hw_sq : Ideal.Quotient.mk repIdeal (hw ^ 2) = 0 := by
  have gC : ∀ k l i j, Ideal.Quotient.mk repIdeal ((M k * M l - M l * M k) i j) = 0 :=
    fun k l i j => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨k, l, i, j, rfl⟩))
  have gY : ∀ i j, Ideal.Quotient.mk repIdeal ((M 0 * M 0 - M 1 * M 1) i j) = 0 :=
    fun i j => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨i, j, Or.inl rfl⟩))
  have gZ : ∀ i j, Ideal.Quotient.mk repIdeal ((M 0 * M 0 - M 2 * M 2) i j) = 0 :=
    fun i j => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨i, j, Or.inr rfl⟩))
  have f1 := gY 0 1
  have f2 := gZ 0 1
  have g1a := gY 0 0
  have g1b := gY 1 1
  have g2a := gZ 0 0
  have g2b := gZ 1 1
  have a01 := gC 0 1 0 0
  have b01 := gC 0 1 0 1
  have a02 := gC 0 2 0 0
  have b02 := gC 0 2 0 1
  have a12 := gC 1 2 0 0
  have b12 := gC 1 2 0 1
  simp only [M, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, map_sub,
    map_add, map_mul] at f1 f2 g1a g1b g2a g2b a01 b01 a02 b02 a12 b12
  simp only [hw, map_mul, map_sub, map_pow, map_add]
  generalize Ideal.Quotient.mk repIdeal (X (0, 0, 0)) = p0 at *
  generalize Ideal.Quotient.mk repIdeal (X (0, 0, 1)) = q0 at *
  generalize Ideal.Quotient.mk repIdeal (X (0, 1, 0)) = r0 at *
  generalize Ideal.Quotient.mk repIdeal (X (0, 1, 1)) = s0 at *
  generalize Ideal.Quotient.mk repIdeal (X (1, 0, 0)) = p1 at *
  generalize Ideal.Quotient.mk repIdeal (X (1, 0, 1)) = q1 at *
  generalize Ideal.Quotient.mk repIdeal (X (1, 1, 0)) = r1 at *
  generalize Ideal.Quotient.mk repIdeal (X (1, 1, 1)) = s1 at *
  generalize Ideal.Quotient.mk repIdeal (X (2, 0, 0)) = p2 at *
  generalize Ideal.Quotient.mk repIdeal (X (2, 0, 1)) = q2 at *
  generalize Ideal.Quotient.mk repIdeal (X (2, 1, 0)) = r2 at *
  generalize Ideal.Quotient.mk repIdeal (X (2, 1, 1)) = s2 at *
  -- sigma_k = q_k (p_k + s_k), K_k = (p_k - s_k)^2 + 4 q_k r_k
  have F1 : q0 * (p0 + s0) - q1 * (p1 + s1) = 0 := by linear_combination f1
  have F2 : q0 * (p0 + s0) - q2 * (p2 + s2) = 0 := by linear_combination f2
  have G1 : (p0 ^ 2 + 2 * q0 * r0 + s0 ^ 2) - (p1 ^ 2 + 2 * q1 * r1 + s1 ^ 2) = 0 := by
    linear_combination g1a + g1b
  have G2 : (p0 ^ 2 + 2 * q0 * r0 + s0 ^ 2) - (p2 ^ 2 + 2 * q2 * r2 + s2 ^ 2) = 0 := by
    linear_combination g2a + g2b
  have H01 : ((p0 - s0) ^ 2 + 4 * q0 * r0) * q1 ^ 2 - ((p1 - s1) ^ 2 + 4 * q1 * r1) * q0 ^ 2 = 0 := by
    linear_combination (q1 * (p0 - s0) + q0 * (p1 - s1)) * b01 - 4 * q0 * q1 * a01
  have H02 : ((p0 - s0) ^ 2 + 4 * q0 * r0) * q2 ^ 2 - ((p2 - s2) ^ 2 + 4 * q2 * r2) * q0 ^ 2 = 0 := by
    linear_combination (q2 * (p0 - s0) + q0 * (p2 - s2)) * b02 - 4 * q0 * q2 * a02
  have H12 : ((p1 - s1) ^ 2 + 4 * q1 * r1) * q2 ^ 2 - ((p2 - s2) ^ 2 + 4 * q2 * r2) * q1 ^ 2 = 0 := by
    linear_combination (q2 * (p1 - s1) + q1 * (p2 - s2)) * b12 - 4 * q1 * q2 * a12
  have S1 : (q1 ^ 2 - q0 ^ 2) * ((q0 * (p0 + s0)) ^ 2 - ((p1 - s1) ^ 2 + 4 * q1 * r1) * q0 ^ 2) = 0 := by
    linear_combination 2 * q0 ^ 2 * q1 ^ 2 * G1 - q0 ^ 2 * (q0 * (p0 + s0) + q1 * (p1 + s1)) * F1 - q0 ^ 2 * H01
  have S2 : (q2 ^ 2 - q0 ^ 2) * ((q0 * (p0 + s0)) ^ 2 - ((p2 - s2) ^ 2 + 4 * q2 * r2) * q0 ^ 2) = 0 := by
    linear_combination 2 * q0 ^ 2 * q2 ^ 2 * G2 - q0 ^ 2 * (q0 * (p0 + s0) + q2 * (p2 + s2)) * F2 - q0 ^ 2 * H02
  have T : (q1 ^ 2 - q0 ^ 2) * (q2 ^ 2 - q0 ^ 2) * (q2 ^ 2 - q1 ^ 2) * (q0 * (p0 + s0)) ^ 2 = 0 := by
    linear_combination (q2 ^ 2 - q0 ^ 2) * q2 ^ 2 * S1 - (q1 ^ 2 - q0 ^ 2) * q1 ^ 2 * S2 +
      (q1 ^ 2 - q0 ^ 2) * (q2 ^ 2 - q0 ^ 2) * q0 ^ 2 * H12
  linear_combination (q1 ^ 2 - q0 ^ 2) * (q2 ^ 2 - q0 ^ 2) * (q2 ^ 2 - q1 ^ 2) * T

-- A dual-number point: matrix k is l_k N + c_k eps I with l = (1, 2, 3), c = (6, 3, 2).
noncomputable def Xpt : Fin 3 → Matrix (Fin 2) (Fin 2) (DualNumber ℂ) :=
  ![!![6 * DualNumber.eps, 1; 0, 6 * DualNumber.eps], !![3 * DualNumber.eps, 2; 0, 3 * DualNumber.eps],
    !![2 * DualNumber.eps, 3; 0, 2 * DualNumber.eps]]

noncomputable def pt (v : V) : DualNumber ℂ := Xpt v.1 v.2.1 v.2.2

lemma ker_le : repIdeal ≤ RingHom.ker (aeval pt : MvPolynomial V ℂ →ₐ[ℂ] DualNumber ℂ) := by
  rw [repIdeal, Ideal.span_le]
  rintro p (⟨k, l, i, j, rfl⟩ | ⟨i, j, rfl | rfl⟩) <;> simp only [SetLike.mem_coe, RingHom.mem_ker]
  · fin_cases k <;> fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, pt, Xpt] <;> ring_nf
  · fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, pt, Xpt] <;> ring_nf <;> simp
  · fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, pt, Xpt] <;> ring_nf <;> simp

lemma hw_not_mem : hw ∉ repIdeal := by
  intro h
  have h1 := ker_le h
  rw [RingHom.mem_ker] at h1
  simp [hw, pt, Xpt] at h1
  have h3 : (1440 : ℂ) • (DualNumber.eps : DualNumber ℂ) = 0 := by
    rw [Algebra.smul_def, map_ofNat]
    linear_combination h1
  have h4 := congrArg TrivSqZeroExt.snd h3
  simp at h4

lemma not_reduced : ¬ IsReduced (MvPolynomial V ℂ ⧸ repIdeal) := by
  intro hred
  have hnil : IsNilpotent (Ideal.Quotient.mk repIdeal hw) := ⟨2, by rw [← map_pow]; exact hw_sq⟩
  exact hw_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp (hred.eq_zero _ hnil))

theorem solution : IsReduced (MvPolynomial (Fin 3) ℂ ⧸ J) ∧
    ¬ IsReduced (MvPolynomial V ℂ ⧸ repIdeal) :=
  ⟨(Ideal.isRadical_iff_quotient_reduced J).mp J_isRadical, not_reduced⟩

end OMA.P_mo_21380

theorem OMA.solution : type_of% @OMA.S_mo_21380.main := OMA.P_mo_21380.solution

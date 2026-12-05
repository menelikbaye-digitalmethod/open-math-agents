import OMAStatements.S_oeis_a297477
import Mathlib

namespace OMA.P_oeis_a297477

open Polynomial OMA.S_oeis_a297477

/-- The column factor of M + 1. -/
def U (m : ℕ) : Matrix (Fin (m + 2)) (Fin 2) ℤ :=
  Matrix.of fun i k => if k = 0 then (if i = 0 then 1 else 0) else 1

/-- The row factor of M + 1. -/
def V (m : ℕ) : Matrix (Fin 2) (Fin (m + 2)) ℤ :=
  Matrix.of fun k j => if k = 0 then 1 else (if j = 0 then 1 else 0)

theorem M_eq (m : ℕ) : M (m + 2) = U m * V m - Matrix.scalar (Fin (m + 2)) 1 := by
  ext i j
  simp only [M, U, V, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.scalar_apply, Matrix.diagonal_apply, Fin.val_eq_zero_iff]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hij : i = j <;> simp_all

theorem VU_eq (m : ℕ) : V m * U m = !![1, (m : ℤ) + 2; 1, 1] := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [V, U, Matrix.mul_apply]

theorem charpoly_M (m : ℕ) : (M (m + 2)).charpoly = (X + 1) ^ m * (X ^ 2 - ((m + 2 : ℕ) : ℤ[X])) := by
  rw [M_eq, Matrix.charpoly_sub_scalar,
    Matrix.charpoly_mul_comm_of_le (U m) (V m) (by simp), VU_eq, Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  left
  ring

theorem P_eq_charpoly (n : ℕ) : P n = (-1) ^ n * (M n).charpoly := by
  have h : ((M n).map (C : ℤ → ℤ[X]) - (X : ℤ[X]) • (1 : Matrix (Fin n) (Fin n) ℤ[X])) =
      -(Matrix.charmatrix (M n)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.charmatrix_apply, Matrix.diagonal_apply]
  unfold P Matrix.charpoly
  rw [h, Matrix.det_neg]
  simp

theorem P_one : P 1 = 1 - X := by
  unfold P
  rw [Matrix.det_unique]
  simp [M]

theorem P_closed (m : ℕ) :
    P (m + 2) = (-1) ^ (m + 2) * (1 + X) ^ m * (X ^ 2 - ((m + 2 : ℕ) : ℤ[X])) := by
  rw [P_eq_charpoly, charpoly_M]
  ring

theorem P_rec (n : ℕ) (hn : 2 ≤ n) :
    P n = -(1 + X) * P (n - 1) + (-1) ^ (n - 1) * (1 + X) ^ (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rcases m with _ | m
  · rw [P_closed]
    simp [P_one]
    ring
  · have h1 : m + 1 + 2 - 1 = m + 2 := by omega
    have h2 : m + 1 + 2 - 2 = m + 1 := by omega
    rw [h1, h2, P_closed, P_closed]
    push_cast
    ring

theorem P_closed' (m : ℕ) :
    P (m + 2) = (1 - X) * (-(1 + X)) ^ (m + 1) - (((m + 2 : ℕ) : ℤ[X]) - 1) * (-(1 + X)) ^ m := by
  have hneg : (-(1 + X) : ℤ[X]) = (-1) * (1 + X) := by ring
  rw [P_closed, hneg, mul_pow, mul_pow]
  push_cast
  ring

theorem P_coeff (m k : ℕ) : (P (m + 2)).coeff k =
    (-1) ^ (m + 2) * ((if 2 ≤ k then (m.choose (k - 2) : ℤ) else 0) - (m + 2 : ℕ) * m.choose k) := by
  have h : P (m + 2) = C ((-1 : ℤ) ^ (m + 2)) * ((1 + X) ^ m * X ^ 2
      - C (((m + 2 : ℕ) : ℤ)) * (1 + X) ^ m) := by
    rw [P_closed]
    simp only [map_pow, map_neg, map_one, map_natCast]
    ring
  rw [h, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one_add_X_pow,
    coeff_one_add_X_pow]

theorem eval_P (n : ℕ) : (P n).eval 0 = (M n).det := by
  unfold P
  have := RingHom.map_det (evalRingHom (0 : ℤ))
    ((M n).map (C : ℤ → ℤ[X]) - (X : ℤ[X]) • (1 : Matrix (Fin n) (Fin n) ℤ[X]))
  rw [coe_evalRingHom] at this
  rw [this]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

theorem det_M (n : ℕ) (hn : 1 ≤ n) : (M n).det = (-1) ^ (n + 1) * n := by
  rw [← eval_P]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases m with _ | m
  · simp [P_one]
  · rw [P_closed]
    simp
    ring

theorem MR_charpoly (n : ℕ) : (MR n).charpoly = (M n).charpoly.map (Int.castRingHom ℝ) := by
  rw [← Matrix.charpoly_map]
  rfl

theorem MR_charpoly_one : (MR 1).charpoly = X - C (1 : ℝ) := by
  have h : (M 1).charpoly = X - 1 := by
    have := P_eq_charpoly 1
    rw [P_one] at this
    linear_combination this
  rw [MR_charpoly, h]
  simp

theorem MR_charpoly_two (m : ℕ) : (MR (m + 2)).charpoly =
    (X - C (Real.sqrt ((m + 2 : ℕ) : ℝ))) * ((X + C (Real.sqrt ((m + 2 : ℕ) : ℝ))) *
      (X + C (1 : ℝ)) ^ m) := by
  rw [MR_charpoly, charpoly_M]
  have hs : C (Real.sqrt ((m + 2 : ℕ) : ℝ)) * C (Real.sqrt ((m + 2 : ℕ) : ℝ))
      = ((m + 2 : ℕ) : ℝ[X]) := by
    rw [← C_mul, Real.mul_self_sqrt (by positivity)]
    exact map_natCast C _
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_natCast, C_1]
  linear_combination ((X + 1) ^ m : ℝ[X]) * hs

theorem MR_roots_two (m : ℕ) : (MR (m + 2)).charpoly.roots =
    Real.sqrt ((m + 2 : ℕ) : ℝ) ::ₘ (-Real.sqrt ((m + 2 : ℕ) : ℝ)) ::ₘ
      Multiset.replicate m (-1) := by
  have hne : (MR (m + 2)).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [MR_charpoly_two] at hne ⊢
  rw [roots_mul hne, roots_mul (right_ne_zero_of_mul hne), roots_X_sub_C, roots_X_add_C,
    roots_pow, roots_X_add_C, Multiset.nsmul_singleton]
  rfl

theorem gram_eig (m : ℕ) (μ : ℝ) (v : Fin (m + 1) → ℝ) (hv : v ≠ 0)
    (h : ((MR (m + 1)).transpose * MR (m + 1)).mulVec v = μ • v) : μ ≤ ((m + 1 : ℕ) : ℝ) := by
  rw [← Matrix.mulVec_mulVec] at h
  have hw0 : (MR (m + 1)).mulVec v 0 = v 0 + ∑ i : Fin m, v i.succ := by
    simp [Matrix.mulVec, dotProduct, MR, M, Fin.sum_univ_succ]
  have hwi : ∀ i : Fin m, (MR (m + 1)).mulVec v i.succ = v 0 - v i.succ := by
    intro i
    simp [Matrix.mulVec, dotProduct, MR, M, Fin.sum_univ_succ, sub_eq_add_neg]
  have h0 : ((m : ℝ) + 1) * v 0 = μ * v 0 := by
    have := congrFun h 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at this
    simp only [hw0, hwi] at this
    simp [MR, M, Finset.sum_sub_distrib] at this
    linarith
  have hi : ∀ i : Fin m, v i.succ + ∑ j : Fin m, v j.succ = μ * v i.succ := by
    intro i
    have := congrFun h i.succ
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at this
    simp only [hw0, hwi] at this
    simp [MR, M] at this
    linarith
  push_cast
  by_cases hv0 : v 0 = 0
  · have hs : ((m : ℝ) + 1) * ∑ j : Fin m, v j.succ = μ * ∑ j : Fin m, v j.succ := by
      rw [Finset.mul_sum _ _ μ, ← Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_add_distrib]
      simp
      ring
    by_cases hs0 : ∑ j : Fin m, v j.succ = 0
    · have : ∃ i : Fin m, v i.succ ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        apply hv
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hv0
        · simpa using hcon i
      obtain ⟨i, hi0⟩ := this
      have := hi i
      rw [hs0, add_zero] at this
      have hμ : μ = 1 := by
        have h' : v i.succ * (μ - 1) = 0 := by linear_combination -this
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' hi0
        · linarith
      rw [hμ]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    · exact (mul_right_cancel₀ hs0 hs).symm.le
  · exact (mul_right_cancel₀ hv0 h0).symm.le

theorem gram_bound (m : ℕ) (μ : ℝ)
    (h : μ ∈ ((MR (m + 1)).transpose * MR (m + 1)).charpoly.roots) : μ ≤ ((m + 1 : ℕ) : ℝ) := by
  have hr := (mem_roots'.mp h).2
  rw [IsRoot, Matrix.eval_charpoly] at hr
  obtain ⟨v, hv, hv2⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hr
  refine gram_eig m μ v hv ?_
  rw [Matrix.sub_mulVec] at hv2
  have := sub_eq_zero.mp hv2
  rw [← this]
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

theorem gram_mem (m : ℕ) :
    (((m + 1 : ℕ) : ℝ)) ∈ ((MR (m + 1)).transpose * MR (m + 1)).charpoly.roots := by
  refine mem_roots'.mpr ⟨(Matrix.charpoly_monic _).ne_zero, ?_⟩
  rw [IsRoot, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨Pi.single 0 1, by simp, ?_⟩
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  have hw : (MR (m + 1)).mulVec (Pi.single 0 1) = fun _ => 1 := by
    funext i
    simp [MR, M]
  rw [hw]
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Matrix.mulVec, dotProduct, MR, M, Fin.sum_univ_succ, Matrix.diagonal_apply]
  · simp [Matrix.mulVec, dotProduct, MR, M, Fin.sum_univ_succ, Matrix.diagonal_apply]

theorem one_le_sqrt (m : ℕ) : (1 : ℝ) ≤ Real.sqrt ((m + 2 : ℕ) : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  push_cast
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

end OMA.P_oeis_a297477

open OMA.P_oeis_a297477 in
theorem OMA.solution : type_of% @OMA.S_oeis_a297477.main := by
  refine ⟨⟨P_one, P_rec⟩, fun n hn => ?_, fun n k hn => ?_, fun n hn => ⟨(eval_P n).symm, det_M n hn⟩,
    ⟨?_, fun n hn => ?_⟩, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine ⟨?_, ?_⟩
    · simpa using P_closed' m
    · simpa using P_closed m
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simpa using P_coeff m k
  · rw [MR_charpoly_one, Polynomial.roots_X_sub_C]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simpa using MR_roots_two m
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases m with _ | m
    · rw [MR_charpoly_one, Polynomial.roots_X_sub_C]
      simp
    · rw [MR_roots_two]
      have h1 := one_le_sqrt m
      have h0 := Real.sqrt_nonneg ((m + 2 : ℕ) : ℝ)
      refine ⟨fun μ hμ => ?_, Real.sqrt ((m + 2 : ℕ) : ℝ), by simp, abs_of_nonneg h0⟩
      simp only [Multiset.mem_cons, Multiset.mem_replicate] at hμ
      rcases hμ with rfl | rfl | ⟨_, rfl⟩
      · rw [abs_of_nonneg h0]
      · rw [abs_neg, abs_of_nonneg h0]
      · rw [abs_neg, abs_one]
        exact h1
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨fun μ hμ => gram_bound m μ hμ, gram_mem m⟩

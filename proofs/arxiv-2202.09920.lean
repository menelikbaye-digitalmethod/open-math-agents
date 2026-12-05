import OMAStatements.S_arxiv_2202_09920
import Mathlib

/-!
Proof of arxiv-2202.09920. The shoelace sum of `A B C D` is the cross product `u × v` of the
diagonals `u = C - A`, `v = D - B`, and Lagrange's identity `(u × v)² + (u · v)² = |u|² |v|²`
gives `|u × v| ≤ d²`, with equality only if `|u| = |v| = d` and `u · v = 0`. The square with
diagonal `d` attains the bound.
-/

open OMA.S_arxiv_2202_09920

namespace OMA.P_arxiv_2202_09920

theorem dist_sq (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

theorem sq_le_of_dist_le {P Q : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (h : dist P Q ≤ d) :
    (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 ≤ d ^ 2 := by
  rw [← dist_sq]
  exact pow_le_pow_left₀ dist_nonneg h 2

theorem shoelace (A B C D : EuclideanSpace ℝ (Fin 2)) :
    quadArea A B C D =
      |(C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0)| / 2 := by
  unfold quadArea
  congr 2
  ring

theorem dist_le_of_sq {P Q : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 ≤ d)
    (h : (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 ≤ d ^ 2) : dist P Q ≤ d := by
  have e := dist_sq P Q
  nlinarith [dist_nonneg (x := P) (y := Q)]

theorem dist_eq_of_sq {P Q : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 ≤ d)
    (h : (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 = d ^ 2) : dist P Q = d := by
  have e := dist_sq P Q
  rw [h] at e
  exact (sq_eq_sq₀ dist_nonneg hd).1 e

theorem key (u0 u1 v0 v1 d : ℝ) (hd : 0 ≤ d) (hu : u0 ^ 2 + u1 ^ 2 ≤ d ^ 2)
    (hv : v0 ^ 2 + v1 ^ 2 ≤ d ^ 2) (h : |u0 * v1 - u1 * v0| = d ^ 2) :
    u0 ^ 2 + u1 ^ 2 = d ^ 2 ∧ v0 ^ 2 + v1 ^ 2 = d ^ 2 ∧ u0 * v0 + u1 * v1 = 0 := by
  have hS2 : (u0 * v1 - u1 * v0) ^ 2 = (d ^ 2) ^ 2 := by rw [← sq_abs, h]
  have lag : (u0 * v1 - u1 * v0) ^ 2 + (u0 * v0 + u1 * v1) ^ 2 =
      (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by ring
  have hab : (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) ≤ d ^ 2 * d ^ 2 :=
    mul_le_mul hu hv (by positivity) (by positivity)
  have hT : (u0 * v0 + u1 * v1) ^ 2 = 0 := by nlinarith [sq_nonneg (u0 * v0 + u1 * v1)]
  have ha0 : 0 ≤ u0 ^ 2 + u1 ^ 2 := by positivity
  have hb0 : 0 ≤ v0 ^ 2 + v1 ^ 2 := by positivity
  refine ⟨by nlinarith, by nlinarith, pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hT⟩

end OMA.P_arxiv_2202_09920

open OMA.P_arxiv_2202_09920 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_09920.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d A B C D h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hd : 0 ≤ d := le_trans dist_nonneg h1
    have hu := sq_le_of_dist_le (dist_comm A C ▸ h2)
    have hv := sq_le_of_dist_le (dist_comm B D ▸ h5)
    rw [shoelace]
    set S := (C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0)
    have lag : S ^ 2 + ((C 0 - A 0) * (D 0 - B 0) + (C 1 - A 1) * (D 1 - B 1)) ^ 2 =
        ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ((D 0 - B 0) ^ 2 + (D 1 - B 1) ^ 2) := by ring
    have hS : S ^ 2 ≤ (d ^ 2) ^ 2 := by
      have := mul_le_mul hu hv (by positivity) (by positivity)
      nlinarith [sq_nonneg ((C 0 - A 0) * (D 0 - B 0) + (C 1 - A 1) * (D 1 - B 1))]
    have : |S| ≤ d ^ 2 := abs_le.2 (abs_le_of_sq_le_sq' hS (by positivity))
    linarith
  · intro d hd
    refine ⟨!₂[-(d / 2), 0], !₂[0, -(d / 2)], !₂[d / 2, 0], !₂[0, d / 2], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [LeftTurn]; simp; nlinarith
    · simp only [LeftTurn]; simp; nlinarith
    · simp only [LeftTurn]; simp; nlinarith
    · simp only [LeftTurn]; simp; nlinarith
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply dist_le_of_sq hd.le <;> simp <;> nlinarith
    · apply dist_eq_of_sq hd.le; simp; ring
    · rw [shoelace]; simp
      first | ring | (rw [abs_of_pos (by positivity)]; ring)
  · intro d A B C D h harea
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hd : 0 ≤ d := le_trans dist_nonneg h1
    have hu := sq_le_of_dist_le (dist_comm A C ▸ h2)
    have hv := sq_le_of_dist_le (dist_comm B D ▸ h5)
    rw [shoelace] at harea
    obtain ⟨e1, e2, e3⟩ := key (C 0 - A 0) (C 1 - A 1) (D 0 - B 0) (D 1 - B 1) d hd hu hv
      (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · apply dist_eq_of_sq hd; rw [← e1]; ring
    · apply dist_eq_of_sq hd; rw [← e2]; ring
    · simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        PiLp.sub_apply]
      rw [← e3]
      ring

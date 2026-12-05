import OMAReductions.R_Erdos101_erdos_101_R17_H2_R4

namespace OMA.P_Erdos101_erdos_101_R17_H2_R4_H1


open EuclideanGeometry MvPolynomial
open scoped Classical

theorem h1_91313 :
    ∀ p : Fin 5 → ℝ², ∃ Q : MvPolynomial (Fin 2) ℝ,
      Q ≠ 0 ∧ Q.totalDegree ≤ 2 ∧
      ∀ i : Fin 5, MvPolynomial.eval ![p i 0, p i 1] Q = 0 := by
  intro p
  let L : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun c i =>
        c 0 + c 1 * p i 0 + c 2 * p i 1 + c 3 * (p i 0) ^ 2 +
        c 4 * (p i 0 * p i 1) + c 5 * (p i 1) ^ 2
      map_add' := fun c d => by ext i; simp only [Pi.add_apply]; ring
      map_smul' := fun r c => by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hle
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let Q : MvPolynomial (Fin 2) ℝ :=
    C (c 0) + C (c 1) * X 0 + C (c 2) * X 1 +
    C (c 3) * (X 0) ^ 2 + C (c 4) * (X 0 * X 1) + C (c 5) * (X 1) ^ 2
  have hdeg : Q.totalDegree ≤ 2 := by
    have hC : ∀ r : ℝ, (C r : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := fun r => MvPolynomial.totalDegree_C r
    have hX : ∀ k : Fin 2, (X k : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := fun k => MvPolynomial.totalDegree_X k
    have h0 : (C (c 0) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by rw [hC]; omega
    have h1 : (C (c 1) * X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      have := MvPolynomial.totalDegree_mul (C (c 1)) (X (0 : Fin 2))
      rw [hC, hX] at this; omega
    have h2 : (C (c 2) * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      have := MvPolynomial.totalDegree_mul (C (c 2)) (X (1 : Fin 2))
      rw [hC, hX] at this; omega
    have h3 : (C (c 3) * (X 0) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      have h3a := MvPolynomial.totalDegree_mul (C (c 3)) ((X (0 : Fin 2)) ^ 2)
      have h3b := MvPolynomial.totalDegree_pow (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) 2
      rw [hC] at h3a; rw [hX] at h3b; omega
    have h4 : (C (c 4) * (X 0 * X 1) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      have h4a := MvPolynomial.totalDegree_mul (C (c 4)) (X (0 : Fin 2) * X (1 : Fin 2))
      have h4b := MvPolynomial.totalDegree_mul (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) (X (1 : Fin 2))
      rw [hC] at h4a; rw [hX, hX] at h4b; omega
    have h5 : (C (c 5) * (X 1) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      have h5a := MvPolynomial.totalDegree_mul (C (c 5)) ((X (1 : Fin 2)) ^ 2)
      have h5b := MvPolynomial.totalDegree_pow (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) 2
      rw [hC] at h5a; rw [hX] at h5b; omega
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ h5)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ h4)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ h3)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ h2)
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le h0 h1)
  have hev_eq : ∀ x y : ℝ, MvPolynomial.eval ![x, y] Q =
      c 0 + c 1 * x + c 2 * y + c 3 * x ^ 2 + c 4 * (x * y) + c 5 * y ^ 2 := by
    intro x y
    have h0 : (![x, y] : Fin 2 → ℝ) 0 = x := rfl
    have h1 : (![x, y] : Fin 2 → ℝ) 1 = y := rfl
    dsimp only [Q]
    rw [map_add, map_add, map_add, map_add, map_add,
        map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
        map_pow, map_pow, eval_C, eval_C, eval_C, eval_C, eval_C, eval_C,
        eval_X, eval_X, h0, h1]
  have hQne : Q ≠ 0 := by
    intro hQ0
    have hev : ∀ x y : ℝ, c 0 + c 1 * x + c 2 * y + c 3 * x ^ 2 + c 4 * (x * y) + c 5 * y ^ 2 = 0 := by
      intro x y
      rw [← hev_eq x y, hQ0, map_zero]
    have e00 := hev 0 0
    have e10 := hev 1 0
    have em10 := hev (-1) 0
    have e01 := hev 0 1
    have e0m1 := hev 0 (-1)
    have e11 := hev 1 1
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc3 : c 3 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    have hc5 : c 5 = 0 := by linarith
    have hc4 : c 4 = 0 := by linarith
    apply hc_ne
    funext j
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
    · exact hc5
  have heval : ∀ i : Fin 5, MvPolynomial.eval ![p i 0, p i 1] Q = 0 := by
    intro i
    rw [hev_eq]
    have h0 : L c = 0 := LinearMap.mem_ker.mp hc_mem
    exact congrFun h0 i
  exact ⟨Q, hQne, hdeg, heval⟩


end OMA.P_Erdos101_erdos_101_R17_H2_R4_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R17_H2_R4.H1 :=
  OMA.P_Erdos101_erdos_101_R17_H2_R4_H1.h1_91313

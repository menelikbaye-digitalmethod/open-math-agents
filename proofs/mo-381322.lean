import OMAStatements.S_mo_381322
import Mathlib

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381322.main) := fun h => by
  have key : ∀ a b c d : ZMod 3,
      !![a, b; c, d] * !![a, b; c, d] * (!![a, b; c, d] * !![a, b; c, d]) +
        !![a, b; c, d] * !![a, b; c, d] ≠ 1 := by
    decide
  have hC : (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)) * !![0, 1; 1, 2] +
      !![0, 1; 1, 2] = 1 := by
    decide
  obtain ⟨Q, hQ, A', B', hN⟩ := h (ZMod 3) 0 1 !![0, 1; 1, 2] (by simp) (by decide)
  set J : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3) := fromBlocks 0 1 (-1) 0 with hJ
  set M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3) :=
    fromBlocks 0 1 !![0, 1; 1, 2] (-0ᵀ) with hM
  have hJJ : J * J = -1 := by
    rw [hJ, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
    simp
  have hL : (-(J * Qᵀ * J)) * Q = 1 := by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc Qᵀ, hQ, hJJ, neg_neg]
  have hQinvQ : Q⁻¹ * Q = 1 := by rw [inv_eq_left_inv hL, hL]
  have hQQinv : Q * Q⁻¹ = 1 := mul_eq_one_comm.mp hQinvQ
  have conj : ∀ X Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3),
      Q * X * Q⁻¹ * (Q * Y * Q⁻¹) = Q * (X * Y) * Q⁻¹ := by
    intro X Y
    simp only [mul_assoc]
    rw [← mul_assoc Q⁻¹ Q, hQinvQ, one_mul]
  have hS : M * M * (M * M) + M * M = 1 := by
    rw [hM]
    simp only [fromBlocks_multiply, fromBlocks_add]
    simp only [zero_mul, mul_zero, one_mul, mul_one, zero_add,
      add_zero, neg_zero, transpose_zero, hC, fromBlocks_one]
  have hT : Q * M * Q⁻¹ * (Q * M * Q⁻¹) * (Q * M * Q⁻¹ * (Q * M * Q⁻¹)) +
      Q * M * Q⁻¹ * (Q * M * Q⁻¹) = 1 := by
    rw [conj, conj, ← add_mul, ← mul_add, hS, mul_one, hQQinv]
  rw [hN] at hT
  simp only [fromBlocks_multiply, fromBlocks_add] at hT
  rw [← fromBlocks_one] at hT
  obtain ⟨h11, -, -, -⟩ := fromBlocks_inj.mp hT
  simp only [mul_zero, zero_mul, add_zero] at h11
  rw [eta_fin_two A'] at h11
  exact key _ _ _ _ h11

import OMAStatements.S_arxiv_2609_35923

open Matrix

namespace OMA.S_arxiv_2609_35923

theorem trace_cube (C : Matrix (Fin 3) (Fin 3) ℝ) (h : trace C = 0) :
    trace (C * C * C) = 3 * C.det := by
  have hdiag : C 2 2 = -C 0 0 - C 1 1 := by
    simp only [Matrix.trace, diag_apply, Fin.sum_univ_three] at h
    linarith
  simp only [Matrix.trace, diag_apply, mul_apply, Fin.sum_univ_three, det_fin_three, hdiag]
  ring

theorem trace_invariant (B : Matrix (Fin 3) (Fin 3) ℝ) :
    deltaSix B = -(B * Bᵀ - Bᵀ * B).det := by
  let X := B * Bᵀ
  let Y := Bᵀ * B
  have h₁ : trace (B * B * Bᵀ * B * Bᵀ * Bᵀ) = trace (Y * X * X) := by
    rw [trace_mul_comm]
    congr 1
    dsimp [X, Y]
    noncomm_ring
  have h₂ : trace (Bᵀ * Bᵀ * B * Bᵀ * B * B) = trace (X * Y * Y) := by
    rw [trace_mul_comm]
    congr 1
    dsimp [X, Y]
    noncomm_ring
  have h₃ : trace (X * X * X) = trace (Y * Y * Y) := by
    have heq : X * X * X = B * (Bᵀ * B * Bᵀ * B * Bᵀ) := by
      dsimp [X]
      noncomm_ring
    rw [heq, trace_mul_comm]
    congr 1
    dsimp [Y]
    noncomm_ring
  have htr : trace (X - Y) = 0 := by
    change trace (B * Bᵀ - Bᵀ * B) = 0
    rw [trace_sub, trace_mul_comm B Bᵀ, sub_self]
  have hcube := trace_cube (X - Y) htr
  have hexp : (X - Y) * (X - Y) * (X - Y) =
      X * X * X - X * X * Y - X * Y * X + X * Y * Y -
        Y * X * X + Y * X * Y + Y * Y * X - Y * Y * Y := by noncomm_ring
  rw [hexp] at hcube
  simp only [trace_add, trace_sub] at hcube
  unfold deltaSix
  rw [h₁, h₂]
  change trace (Y * X * X) - trace (X * Y * Y) = -(X - Y).det
  linarith [trace_mul_cycle X X Y, trace_mul_cycle X Y X,
    trace_mul_cycle Y X Y, trace_mul_cycle Y Y X]

theorem det_commutator
    (S : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (hS : Sᵀ = S) :
    let B := S + crossMatrix v
    (B * Bᵀ - Bᵀ * B).det = 16 * (krylov S v).det := by
  dsimp only
  have h₁₀ : S 1 0 = S 0 1 := congrFun (congrFun hS 0) 1
  have h₂₀ : S 2 0 = S 0 2 := congrFun (congrFun hS 0) 2
  have h₂₁ : S 2 1 = S 1 2 := congrFun (congrFun hS 1) 2
  simp [det_fin_three, krylov, crossMatrix, mul_apply, mulVec, dotProduct,
    Fin.sum_univ_three, h₁₀, h₂₀, h₂₁]
  ring

end OMA.S_arxiv_2609_35923

open OMA.S_arxiv_2609_35923

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_35923.main := by
  constructor
  · intro S v hS
    dsimp only
    rw [trace_invariant, det_commutator S v hS]
    exact ⟨rfl, by ring⟩
  · intro s v
    simp [krylov, det_fin_three, mulVec_diagonal]
    ring

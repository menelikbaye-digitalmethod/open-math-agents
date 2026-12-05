import OMAStatements.S_mo_456224
import Mathlib

-- Problem: MO 456224, the row-Gram correction is the nearest solution of A y = b.
-- Upstream: formal-conjectures statements/mo-456224.lean:0 (declaration OMA.S_mo_456224.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! `G = A Aᵀ` has rank `rank A = m`, so `det G ≠ 0` (a nonzero kernel vector would drop the rank
by rank-nullity). With `u = G⁻¹ (b - A v)` and `c = v + Aᵀ u`: `A c = A v + G G⁻¹ (b - A v) = b`.
For `A y = b`, `w = y - c` satisfies `A w = 0`, so `w ⬝ Aᵀ u = (A w) ⬝ u = 0` and
`|y - v|² = |w|² + |Aᵀ u|² ≥ |Aᵀ u|² = |c - v|²`. -/

namespace MO456224Aux

open OMA.S_mo_456224 Matrix

theorem det_ne_zero_of_rank {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (h : G.rank = m) :
    G.det ≠ 0 := by
  intro hd
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hd
  have hker : LinearMap.ker G.mulVecLin ≠ ⊥ := by
    intro hb
    apply hv0
    have hmem : v ∈ LinearMap.ker G.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hv
    rw [hb] at hmem
    exact (Submodule.mem_bot ℚ).1 hmem
  have h1 := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  have h2 : Module.finrank ℚ (LinearMap.ker G.mulVecLin) ≠ 0 := by
    intro h0
    exact hker (Submodule.finrank_eq_zero.1 h0)
  unfold Matrix.rank at h
  rw [h, Module.finrank_fin_fun] at h1
  omega

theorem solve : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (v : Fin n → ℚ), A.rank = m →
    A.mulVec (corrected A b v) = b ∧
    ∀ y, A.mulVec y = b → sqdist (corrected A b v) v ≤ sqdist y v := by
  intro m n A b v hA
  have hG : (A * A.transpose).det ≠ 0 :=
    det_ne_zero_of_rank _ (by rw [Matrix.rank_self_mul_transpose, hA])
  have hinv : (A * A.transpose) * (A * A.transpose)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG)
  have hc : corrected A b v =
      v + A.transpose.mulVec ((A * A.transpose)⁻¹.mulVec (b - A.mulVec v)) := rfl
  have h1 : A.mulVec (corrected A b v) = b := by
    rw [hc, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hinv, Matrix.one_mulVec]
    abel
  refine ⟨h1, fun y hy => ?_⟩
  set z := A.transpose.mulVec ((A * A.transpose)⁻¹.mulVec (b - A.mulVec v)) with hz
  have horth : dotProduct (y - corrected A b v) z = 0 := by
    rw [hz, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_sub, hy, h1,
      sub_self, zero_dotProduct]
  have hnn : 0 ≤ dotProduct (y - corrected A b v) (y - corrected A b v) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have e1 : y - v = (y - corrected A b v) + z := by rw [hc]; abel
  have e2 : corrected A b v - v = z := by rw [hc]; abel
  unfold sqdist
  rw [e1, e2, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm z (y - corrected A b v), horth]
  linarith

end MO456224Aux

theorem OMA.solution : type_of% @OMA.S_mo_456224.main := MO456224Aux.solve

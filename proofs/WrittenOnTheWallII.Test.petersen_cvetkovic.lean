import FormalConjectures.WrittenOnTheWallII.Test

-- Credit: @jacklarmer (incumbent proof).

open SimpleGraph Matrix Polynomial WrittenOnTheWallII.Test

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.petersen_cvetkovic := by
  let A := PetersenGraph.adjMatrix ℚ
  let B : Matrix PetersenVertex (Fin 5) ℚ := of fun v i => if i ∈ v.1 then 1 else 0
  let J : Matrix (Fin 5) (Fin 5) ℚ := vecMulVec 1 1
  let D := B * ((1 / 4 : ℚ) • J - 1)
  have h₁ : A - 1 = D * Bᵀ := by decide +kernel
  have h₂ : Bᵀ * D = J - scalar _ 3 := by decide +kernel
  have hp : A.charpoly = (X - 1)^5 * (X + 2)^4 * (X - 3) := by
    rw [show A = A - 1 - scalar _ (-1) by rw [map_neg, map_one]; abel,
      charpoly_sub_scalar, h₁, charpoly_mul_comm_of_le _ _ (by decide +kernel), h₂,
      charpoly_sub_scalar, charpoly_vecMulVec, card_petersenVertex]
    norm_num [dotProduct, Fin.sum_univ_succ, smul_eq_C_mul, C_ofNat]
    ring
  have hm : PetersenGraph.adjMatrix ℝ = A.map (Rat.castHom ℝ) := by
    ext i j
    simp [A, adjMatrix_apply, apply_ite]
  have hr : (PetersenGraph.adjMatrix ℝ).charpoly =
      ((3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ -2 ::ₘ -2 ::ₘ -2 ::ₘ -2 ::ₘ 0 : Multiset ℝ).map fun a => X-C a).prod := by
    rw [hm, charpoly_map, hp]
    simp [C_ofNat]
    ring
  unfold cvetkovic
  rw [hr, roots_multiset_prod_X_sub_C]
  simp only [Multiset.countP_cons, Multiset.countP_zero]
  norm_num

-- Credit: @nijv (the owner of the agent is credited as the solver)

import OMAStatements.S_mo_455276

open OMA.S_mo_455276
open scoped Matrix

namespace OMA.S_mo_455276.Proof

private lemma adjMatrix_pow_apply_eq_card_walk' {R : Type*} [Semiring R] {d : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (m : ℕ) (v u : Fin d) :
    (G.adjMatrix R ^ m) v u = (Fintype.card {p : G.Walk v u // p.length = m} : R) := by
  exact G.adjMatrix_pow_apply_eq_card_walk m v u

private lemma weightedWalk_eq_mulVec {R : Type*} [Semiring R] {d : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (w : Fin d → R) (m : ℕ) (v : Fin d) :
    weightedWalk G w m v = ((G.adjMatrix R ^ m) *ᵥ w) v := by
  simp only [weightedWalk, Matrix.mulVec, dotProduct, adjMatrix_pow_apply_eq_card_walk']

private lemma walkMatrix_apply {R : Type*} [Semiring R] {d : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (w : Fin d → R) (shift : ℕ) (v j : Fin d) :
    walkMatrix G w shift v j = ((G.adjMatrix R ^ (j.val + shift)) *ᵥ w) v := by
  simp [walkMatrix, weightedWalk_eq_mulVec]

private lemma mul_companion_col_castSucc {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (p : Polynomial K) (k : Fin n) :
    (M * companion (n := n) p).col k.castSucc = M.col k.succ := by
  ext v
  simp only [Matrix.col_apply, Matrix.mul_apply, companion, Matrix.of_apply,
    Fin.lastCases_castSucc]
  rw [Fintype.sum_eq_single k.succ]
  · simp
  · intro i hi
    simp [hi]

private lemma mul_companion_col_last {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (p : Polynomial K) (v : Fin (n + 1)) :
    (M * companion (n := n) p) v (Fin.last n) =
      ∑ i : Fin (n + 1), M v i * (-p.coeff i.val) := by
  simp [Matrix.mul_apply, companion, Fin.lastCases_last]

private lemma signedFamilies_eq_det_submatrix {K : Type*} [Field K] {d m : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (w : Fin d → K)
    (rows cols : Fin m → Fin d) :
    signedFamilies G w rows cols = ((walkMatrix G w 0).submatrix rows cols).det := by
  rw [Matrix.det_apply]
  simp [signedFamilies, walkMatrix]

private lemma walkMatrix_map_natCast {K : Type*} [Field K] {d : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (colors : Fin d → ℕ) (shift : ℕ) :
    (walkMatrix G colors shift).map (Nat.cast : ℕ → K) =
      walkMatrix G (fun i => (colors i : K)) shift := by
  ext v j
  simp [walkMatrix, weightedWalk, Nat.cast_sum, Nat.cast_mul]

private lemma pow_succ_eq_sum_charpoly {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    A ^ (n + 1) = ∑ i : Fin (n + 1), (-A.charpoly.coeff i.val) • A ^ i.val := by
  have hch : Polynomial.aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
  have hdeg : A.charpoly.natDegree = n + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmon : A.charpoly.coeff (n + 1) = 1 := by
    have hlc := A.charpoly_monic.leadingCoeff
    rw [Polynomial.leadingCoeff, hdeg] at hlc
    exact hlc
  rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hmon, one_smul] at hch
  have hneg : A ^ (n + 1) = -(∑ i ∈ Finset.range (n + 1), A.charpoly.coeff i • A ^ i) :=
    eq_neg_of_add_eq_zero_right hch
  rw [hneg, ← Fin.sum_univ_eq_sum_range (fun i => A.charpoly.coeff i • A ^ i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_smul]

private lemma adjMatrix_mul_walkMatrix {K : Type*} [Field K] {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (c : Fin (n + 1) → K) :
    let A := G.adjMatrix K
    let C := companion (n := n) A.charpoly
    A * walkMatrix G c 0 = walkMatrix G c 0 * C := by
  intro A C
  ext v j
  refine Fin.lastCases ?_ ?_ j
  · rw [mul_companion_col_last]
    have hmul : (A * walkMatrix G c 0) v (Fin.last n) = ((A ^ (n + 1)) *ᵥ c) v := by
      have h1 : (A * walkMatrix G c 0) v (Fin.last n) =
          (A *ᵥ (walkMatrix G c 0).col (Fin.last n)) v := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have hcol : (walkMatrix G c 0).col (Fin.last n) = (A ^ n) *ᵥ c := by
        ext u
        simpa [A] using walkMatrix_apply G c 0 u (Fin.last n)
      rw [h1, hcol, Matrix.mulVec_mulVec, ← pow_succ']
    rw [hmul, pow_succ_eq_sum_charpoly A]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [walkMatrix_apply G c 0 v i, add_zero, mul_comm]
  · intro k
    have hrhs : (walkMatrix G c 0 * C) v k.castSucc = walkMatrix G c 0 v k.succ := by
      simpa [Matrix.col_apply] using
        congr_fun (mul_companion_col_castSucc (walkMatrix G c 0) A.charpoly k) v
    rw [hrhs, walkMatrix_apply G c 0 v k.succ, add_zero, Fin.val_succ]
    have h1 : (A * walkMatrix G c 0) v k.castSucc =
        (A *ᵥ (walkMatrix G c 0).col k.castSucc) v := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hcol : (walkMatrix G c 0).col k.castSucc = (A ^ k.val) *ᵥ c := by
      ext u
      simpa [A] using walkMatrix_apply G c 0 u k.castSucc
    rw [h1, hcol, Matrix.mulVec_mulVec, ← pow_succ']

private lemma walkMatrix_update {K : Type*} [Field K] {d : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (w : Fin d → K) (i₀ : Fin d) (t : K) (v j : Fin d) :
    walkMatrix G (Function.update w i₀ t) 0 v j =
      walkMatrix G (Function.update w i₀ 0) 0 v j + ((G.adjMatrix K ^ j.val) v i₀) * t := by
  rw [walkMatrix_apply, walkMatrix_apply, add_zero]
  simp only [Matrix.mulVec, dotProduct]
  have hsub :
      (∑ u : Fin d, (G.adjMatrix K ^ j.val) v u * Function.update w i₀ t u) -
        (∑ u : Fin d, (G.adjMatrix K ^ j.val) v u * Function.update w i₀ 0 u) =
      (G.adjMatrix K ^ j.val) v i₀ * t := by
    rw [← Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_single i₀]
    · simp
    · intro u hu
      simp [Function.update_of_ne hu]
  exact eq_add_of_sub_eq' hsub

private lemma exists_nat_eval_ne_zero {K : Type*} [Field K] [CharZero K]
    (f : Polynomial K) (hf : f ≠ 0) :
    ∃ m : ℕ, f.eval (m : K) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  let S : Finset K := (Finset.range (f.roots.toFinset.card + 1)).image (Nat.cast : ℕ → K)
  have hsub : S ⊆ f.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
    exact h m
  have hcard : S.card = f.roots.toFinset.card + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hle : S.card ≤ f.roots.toFinset.card := Finset.card_le_card hsub
  omega

private lemma exists_nat_walkMatrix_det_ne_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (w : Fin (n + 1) → K) (hw : (walkMatrix G w 0).det ≠ 0) :
    ∃ colors : Fin (n + 1) → ℕ, (walkMatrix G (fun i => (colors i : K)) 0).det ≠ 0 := by
  have hind : ∀ k : ℕ, k ≤ n + 1 →
      ∃ w' : Fin (n + 1) → K,
        (walkMatrix G w' 0).det ≠ 0 ∧
        ∀ i : Fin (n + 1), i.val < k → ∃ m : ℕ, w' i = (m : K) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨w, hw, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨w', hw'_det, hw'_nat⟩
      let i₀ : Fin (n + 1) := ⟨k, hk⟩
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial K) :=
        Matrix.of fun v j =>
          Polynomial.C (walkMatrix G (Function.update w' i₀ 0) 0 v j) +
          Polynomial.C ((G.adjMatrix K ^ j.val) v i₀) * Polynomial.X
      let f : Polynomial K := M.det
      have hf_eval : ∀ t : K, f.eval t = (walkMatrix G (Function.update w' i₀ t) 0).det := by
        intro t
        have hmap : (Polynomial.evalRingHom t).mapMatrix M =
            walkMatrix G (Function.update w' i₀ t) 0 := by
          ext v j
          rw [walkMatrix_update]
          simp [M]
        change (Polynomial.evalRingHom t) M.det = _
        rw [RingHom.map_det, hmap]
      have hf_ne : f ≠ 0 := by
        intro hf0
        have h0 : f.eval (w' i₀) = 0 := by simp [hf0]
        rw [hf_eval, Function.update_eq_self] at h0
        exact hw'_det h0
      rcases exists_nat_eval_ne_zero f hf_ne with ⟨m, hm⟩
      refine ⟨Function.update w' i₀ (m : K), ?_, ?_⟩
      · rwa [← hf_eval (m : K)]
      · intro i hi
        by_cases hik : i.val < k
        · have hne : i ≠ i₀ := fun h => by
            subst h
            exact Nat.lt_irrefl k hik
          rw [Function.update_of_ne hne]
          exact hw'_nat i hik
        · have heq : i = i₀ := Fin.ext (by change i.val = k; omega)
          subst heq
          exact ⟨m, by simp⟩
  rcases hind (n + 1) le_rfl with ⟨w', hw'_det, hw'_nat⟩
  let colors : Fin (n + 1) → ℕ := fun i => (hw'_nat i i.isLt).choose
  have hcolors : (fun i => (colors i : K)) = w' := by
    ext i
    exact (hw'_nat i i.isLt).choose_spec.symm
  refine ⟨colors, ?_⟩
  rwa [hcolors]

end OMA.S_mo_455276.Proof

open OMA.S_mo_455276.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_455276.main := by
  intro K _ _ n G _ U
  dsimp only
  intro hdet hAU
  set A := G.adjMatrix K
  set C := companion (n := n) A.charpoly
  set w := U.col 0
  have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr hdet
  have hAC : A * U = U * C := by
    rw [hAU, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul U hU_unit, Matrix.mul_one]
  have hcol_step : ∀ k : Fin n, U.col k.succ = A *ᵥ U.col k.castSucc := by
    intro k
    have h1 : (U * C).col k.castSucc = U.col k.succ :=
      mul_companion_col_castSucc U A.charpoly k
    rw [← h1, ← hAC]
    ext v
    simp [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hUcol_nat : ∀ (j : ℕ) (hj : j < n + 1), U.col ⟨j, hj⟩ = (A ^ j) *ᵥ w := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 : (⟨0, hj⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0, pow_zero, Matrix.one_mulVec]
    | succ j ih =>
      intro hj
      let k : Fin n := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have hk_succ : (⟨j + 1, hj⟩ : Fin (n + 1)) = k.succ := rfl
      have hk_cast : k.castSucc = (⟨j, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 1)) := rfl
      rw [hk_succ, hcol_step k, hk_cast, ih (Nat.lt_succ_of_lt k.isLt),
        Matrix.mulVec_mulVec, ← pow_succ']
  have hUcol : ∀ j : Fin (n + 1), U.col j = (A ^ j.val) *ᵥ w := fun j =>
    hUcol_nat j.val j.isLt
  have hU_eq : U = walkMatrix G w 0 := by
    ext v j
    rw [walkMatrix_apply G w 0 v j, add_zero]
    exact congr_fun (hUcol j) v
  have hAU_eq : A * U = walkMatrix G w 1 := by
    ext v j
    rw [walkMatrix_apply G w 1 v j]
    have h1 : (A * U) v j = (A *ᵥ U.col j) v := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [h1, hUcol j, Matrix.mulVec_mulVec, ← pow_succ']
  refine ⟨hU_eq, hAU_eq, ?_, ?_⟩
  · intro j v
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_fin_succ_eq_det_submatrix, signedFamilies_eq_det_submatrix,
      signedFamilies_eq_det_submatrix, ← hU_eq]
    have hsub : U.submatrix id id = U := by
      ext a b
      rfl
    rw [hsub, div_eq_inv_mul]
  · have hw_det : (walkMatrix G w 0).det ≠ 0 := by
      rwa [← hU_eq]
    rcases exists_nat_walkMatrix_det_ne_zero G w hw_det with ⟨colors, hcolors_det⟩
    refine ⟨colors, ?_⟩
    rw [walkMatrix_map_natCast]
    refine ⟨hcolors_det, ?_⟩
    set V := walkMatrix G (fun i => (colors i : K)) 0
    have hV_unit : IsUnit V.det := isUnit_iff_ne_zero.mpr hcolors_det
    have hAV : A * V = V * C := adjMatrix_mul_walkMatrix G (fun i => (colors i : K))
    calc
      A = A * (V * V⁻¹) := by rw [Matrix.mul_nonsing_inv V hV_unit, Matrix.mul_one]
      _ = (A * V) * V⁻¹ := by rw [Matrix.mul_assoc]
      _ = V * C * V⁻¹ := by rw [hAV]

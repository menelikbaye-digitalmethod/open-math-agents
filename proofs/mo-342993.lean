import OMAStatements.S_mo_342993
import Mathlib

open Polynomial Matrix OMA.S_mo_342993

private lemma cvan {K : Type} [Field K] {a : K} {s t : ℕ} {f : K[X]}
    (hf : (X - C a) ^ s ∣ f) (ht : t < s) : (taylor a f).coeff t = 0 := by
  obtain ⟨g, rfl⟩ := hf
  have htx : taylor a (X - C a) = X := by rw [map_sub, taylor_X, taylor_C]; ring
  rw [taylor_mul, taylor_pow, htx, coeff_X_pow_mul']
  simp [show ¬ s ≤ t by omega]

theorem OMA.solution : type_of% @OMA.S_mo_342993.main := by
  intro K _ k s hk hs x hx
  have hmon : (nodal x s).Monic := monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C (x i)).pow s
  have hdeg : (nodal x s).natDegree = k * s := by
    unfold nodal; rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C (x i)).pow s]
    simp [natDegree_pow]
  have hl : inverseFormula x s * confluent x s = 1 := by
    ext ⟨t, i⟩ ⟨t', i'⟩
    rw [Matrix.mul_apply]; simp only [inverseFormula, confluent, Matrix.of_apply]
    have hcdeg : (cardinalPoly x s i t.1).natDegree < k * s := by
      unfold cardinalPoly; rw [← hdeg]
      refine natDegree_modByMonic_lt _ hmon fun h1 => ?_
      rw [h1, natDegree_one] at hdeg; have := Nat.mul_pos hk hs; omega
    have heval : (∑ r : Fin (k * s), (cardinalPoly x s i t.1).coeff r.1 *
        ((r.1.choose t'.1 : K) * (x i') ^ (r.1 - t'.1))) =
        (taylor (x i') (cardinalPoly x s i t.1)).coeff t'.1 := by
      rw [taylor_coeff, hasseDeriv_apply, eval_sum]
      simp only [eval_monomial]
      rw [sum_over_range' _ (fun _ => by simp) (k * s) hcdeg, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hdvd_nod (j : Fin k) : (X - C (x j)) ^ s ∣ nodal x s :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    rw [heval]; unfold cardinalPoly
    rw [modByMonic_eq_sub_mul_div, map_sub, coeff_sub,
      cvan (dvd_mul_of_dvd_left (hdvd_nod i') _) t'.isLt, sub_zero]
    by_cases hii : i = i'
    · subst hii
      have hloc1 : (localFactor x s i).eval (x i) = 1 := by
        unfold localFactor; simp only [eval_mul, eval_C]
        refine inv_mul_cancel₀ ?_
        rw [eval_prod, Finset.prod_ne_zero_iff]; intro j hj
        simp only [eval_pow, eval_sub, eval_X, eval_C]
        exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hx h).symm)
      have hroot : X - C (x i) ∣ 1 - localFactor x s i := by
        rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_one, hloc1, sub_self]
      have hsp : (X - C (x i)) ^ t.1 * (1 - (1 - localFactor x s i) ^ s) =
          (X - C (x i)) ^ t.1 - (X - C (x i)) ^ t.1 * (1 - localFactor x s i) ^ s := by ring
      have htx : taylor (x i) (X - C (x i)) = X := by rw [map_sub, taylor_X, taylor_C]; ring
      rw [hsp, map_sub, coeff_sub, cvan (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hroot s) _) t'.isLt,
        sub_zero, taylor_pow, htx, coeff_X_pow, Matrix.one_apply]
      by_cases ht : t = t'
      · subst ht; simp
      · have hv : t'.1 ≠ t.1 := fun h => ht (Fin.ext h.symm)
        simp [ht, hv]
    · have hdvd_loc : (X - C (x i')) ^ s ∣ localFactor x s i := by
        unfold localFactor; dsimp only
        exact Dvd.dvd.mul_left
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hii, Finset.mem_univ _⟩)) _
      have h1 : localFactor x s i ∣ 1 - (1 - localFactor x s i) ^ s := by
        simpa using sub_dvd_pow_sub_pow (1 : K[X]) (1 - localFactor x s i) s
      rw [cvan (dvd_mul_of_dvd_right (hdvd_loc.trans h1) _) t'.isLt,
        Matrix.one_apply, if_neg (by simp [Prod.ext_iff, hii])]
  have hr : confluent x s * inverseFormula x s = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (Fin s × Fin k) (Fin (k * s)) K
      (by simp [Nat.mul_comm])).mp hl
  exact ⟨hl, hr, fun b v => ⟨fun h => by rw [← h, mulVec_mulVec, hl, one_mulVec],
    fun h => by rw [h, mulVec_mulVec, hr, one_mulVec]⟩⟩

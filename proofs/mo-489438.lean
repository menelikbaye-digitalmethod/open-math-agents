import OMAStatements.S_mo_489438

theorem OMA.solution : type_of% @OMA.S_mo_489438.main := by
  intro n T hT i
  let hH := Matrix.isHermitian_conjTranspose_mul_self T
  let eig : Fin n → ℝ := hH.eigenvalues
  have heig_nonneg : ∀ j : Fin n, 0 ≤ eig j :=
    Matrix.eigenvalues_conjTranspose_mul_self_nonneg T
  let F2 : ℝ := ∑ j : Fin n, ∑ k : Fin n, Complex.normSq (T k j)
  have htrace : ∑ j : Fin n, eig j = F2 := by
    have ht := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    simp only [Complex.re_sum, Complex.coe_algebraMap, Complex.ofReal_re] at ht
    rw [← ht]
    dsimp [F2, Matrix.trace, Matrix.diag]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.mul_conj]
    simp
  have hdet : ∏ j : Fin n, eig j = ∏ j : Fin n, Complex.normSq (T j j) := by
    have hd := congrArg Complex.re hH.det_eq_prod_eigenvalues
    have hp : (∏ j : Fin n, algebraMap ℝ ℂ (eig j)) = algebraMap ℝ ℂ (∏ j : Fin n, eig j) :=
      (map_prod (algebraMap ℝ ℂ) eig Finset.univ).symm
    rw [hp, Complex.coe_algebraMap, Complex.ofReal_re] at hd
    rw [← hd, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.ofReal_re, Matrix.det_of_isUpperTriangular hT]
    exact map_prod Complex.normSq (fun j => T j j) Finset.univ
  refine Real.sqrt_le_sqrt ?_
  by_cases hn1 : n ≤ 1
  · have hn_eq1 : n = 1 := by
      have := i.isLt
      omega
    subst hn_eq1
    rw [Nat.sub_self, pow_zero, div_one, ← hdet]
    have h0i : (0 : Fin 1) = i := Subsingleton.elim 0 i
    rw [← h0i, Fin.prod_univ_one]
  · have hn2 : 2 ≤ n := by omega
    have hm_pos : 0 < n - 1 := by omega
    have hm_real : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
    by_cases hF2 : F2 = 0
    · change (∏ j, Complex.normSq (T j j)) / (F2 / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) ≤ eig i
      rw [hF2, zero_div, zero_pow hm_pos.ne', div_zero]
      exact heig_nonneg i
    · have hF2_pos : 0 < F2 := lt_of_le_of_ne
        (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _)
        (Ne.symm hF2)
      have hden_pos : 0 < (F2 / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) :=
        pow_pos (div_pos hF2_pos hm_real) _
      let s : Finset (Fin n) := Finset.univ.erase i
      have hs_card : s.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hw_sum : ∑ _j ∈ s, (1 : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Finset.sum_const, hs_card, nsmul_eq_mul, mul_one_div, div_self hm_real.ne']
      have hamgm := Real.geom_mean_le_arith_mean_weighted s
        (fun _ => (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) eig
        (fun _ _ => div_nonneg zero_le_one hm_real.le) hw_sum (fun j _ => heig_nonneg j)
      have hpow : (∏ j ∈ s, eig j ^ ((1 : ℝ) / ((n - 1 : ℕ) : ℝ))) ^ (n - 1) ≤
          (∑ j ∈ s, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ)) * eig j) ^ (n - 1) :=
        pow_le_pow_left₀
          (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (heig_nonneg j) _) hamgm (n - 1)
      have hlhs : (∏ j ∈ s, eig j ^ ((1 : ℝ) / ((n - 1 : ℕ) : ℝ))) ^ (n - 1) =
          ∏ j ∈ s, eig j := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (heig_nonneg j), one_div,
          inv_mul_cancel₀ hm_real.ne', Real.rpow_one]
      have hrhs : ∑ j ∈ s, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ)) * eig j ≤ F2 / ((n - 1 : ℕ) : ℝ) := by
        calc ∑ j ∈ s, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ)) * eig j
            = ((1 : ℝ) / ((n - 1 : ℕ) : ℝ)) * ∑ j ∈ s, eig j := (Finset.mul_sum _ _ _).symm
          _ ≤ ((1 : ℝ) / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin n, eig j := by
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hm_real.le)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
                (fun j _ _ => heig_nonneg j)
          _ = F2 / ((n - 1 : ℕ) : ℝ) := by rw [htrace, one_div, inv_mul_eq_div]
      have hprod_le : ∏ j ∈ s, eig j ≤ (F2 / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) := by
        rw [← hlhs]
        refine hpow.trans (pow_le_pow_left₀ ?_ hrhs _)
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (div_nonneg zero_le_one hm_real.le) (heig_nonneg j)
      have hprod_split : ∏ j : Fin n, eig j = eig i * ∏ j ∈ s, eig j :=
        (Finset.mul_prod_erase Finset.univ eig (Finset.mem_univ i)).symm
      change (∏ j, Complex.normSq (T j j)) / (F2 / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) ≤ eig i
      rw [← hdet, hprod_split, div_le_iff₀ hden_pos]
      exact mul_le_mul_of_nonneg_left hprod_le (heig_nonneg i)

import OMAStatements.S_mo_298182

namespace OMA.P_mo_298182

open Polynomial

theorem one_le_norm_gauss {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ ‖(z : ℂ)‖ := by
  rw [← one_le_sq_iff₀ (norm_nonneg _), Complex.sq_norm, ← GaussianInt.intCast_real_norm]
  exact_mod_cast (Int.add_one_le_of_lt (GaussianInt.norm_pos.mpr hz))

noncomputable def quadratic (z : GaussianInt) : ℚ[X] :=
  X ^ 2 - C (2 * (z.re : ℚ)) * X + C ((z.re : ℚ) ^ 2 + (z.im : ℚ) ^ 2)

theorem quad_eval (z : GaussianInt) (a : ℂ) :
    aeval a (quadratic z) = (a - (z : ℂ)) * (a - ((star z : GaussianInt) : ℂ)) := by
  simp [quadratic, GaussianInt.toComplex_def]
  push_cast
  linear_combination (z.im : ℂ) ^ 2 * Complex.I_sq

theorem quad_nonzero (z : GaussianInt) : quadratic z ≠ 0 := by
  intro h
  have hc := congrArg (fun p : ℚ[X] => p.coeff 2) h
  rw [quadratic, coeff_add, coeff_sub, coeff_C_mul, coeff_C] at hc
  norm_num [coeff_X_pow, coeff_X] at hc

theorem eval_nonzero_at_gauss (p : ℤ[X]) (a : ℂ)
    (hp : Irreducible (p.map (Int.castRingHom ℚ)))
    (ha : (p.map (Int.castRingHom ℂ)).eval a = 0)
    (hnot : ∀ z : GaussianInt, a ≠ (z : ℂ)) (z : GaussianInt) :
    (p.map (Int.castRingHom ℂ)).eval (z : ℂ) ≠ 0 := by
  intro hz
  let pq := p.map (Int.castRingHom ℚ)
  have hcast (t : ℂ) : aeval t pq = (p.map (Int.castRingHom ℂ)).eval t := by
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
      Subsingleton.elim _ _
    rw [aeval_def, ← eval_map]
    change ((p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).eval t = _
    rw [map_map, hcomp]
  have hqz : aeval (z : ℂ) (quadratic z) = 0 := by
    rw [quad_eval, sub_self, zero_mul]
  have hint : IsIntegral ℚ (z : ℂ) :=
    (show IsAlgebraic ℚ (z : ℂ) from ⟨quadratic z, quad_nonzero z, hqz⟩).isIntegral
  have hmp : minpoly ℚ (z : ℂ) ∣ pq := minpoly.dvd ℚ (z : ℂ) ((hcast _).trans hz)
  have hdiv : pq ∣ quadratic z :=
    ((minpoly.irreducible hint).associated_of_dvd hp hmp).symm.dvd.trans
      (minpoly.dvd ℚ (z : ℂ) hqz)
  obtain ⟨q, hq⟩ := hdiv
  have hqa : aeval a (quadratic z) = 0 := by
    rw [hq, map_mul, hcast, ha, zero_mul]
  rw [quad_eval, mul_eq_zero] at hqa
  rcases hqa with h | h
  · exact hnot z (sub_eq_zero.mp h)
  · exact hnot (star z) (sub_eq_zero.mp h)

theorem bound_multiset (z : ℂ) (s : Multiset ℂ) :
    (s.map (fun x => ‖z - x‖)).prod ≤
      (‖z‖ + 1) ^ s.card * (s.map (fun x => max 1 ‖x‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx : ‖z - x‖ ≤ (‖z‖ + 1) * max 1 ‖x‖ := by
      calc
        ‖z - x‖ ≤ ‖z‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ ‖z‖ * max 1 ‖x‖ + max 1 ‖x‖ :=
          add_le_add (le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _)) (le_max_right _ _)
        _ = _ := by ring
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    calc
      _ ≤ ((‖z‖ + 1) * max 1 ‖x‖) *
          ((‖z‖ + 1) ^ s.card * (s.map fun x => max 1 ‖x‖).prod) :=
        mul_le_mul hx ih (Multiset.prod_nonneg (by simp)) (by positivity)
      _ = _ := by ring

theorem norm_multiset_product (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map fun x => ‖x‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [norm_mul, ih]

theorem eval_bound (q : ℂ[X]) (z : ℂ) :
    ‖q.eval z‖ ≤ q.mahlerMeasure * (‖z‖ + 1) ^ q.natDegree := by
  have hq : q.Splits := IsAlgClosed.splits q
  rw [hq.eval_eq_prod_roots, norm_mul, norm_multiset_product,
    Multiset.map_map, mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hq.natDegree_eq_card_roots]
  calc
    _ ≤ ‖q.leadingCoeff‖ * ((‖z‖ + 1) ^ q.roots.card *
      (q.roots.map fun x => max 1 ‖x‖).prod) :=
      mul_le_mul_of_nonneg_left (bound_multiset z q.roots) (norm_nonneg _)
    _ = _ := by ring

theorem norm_eval_at_least_one (p : ℤ[X]) (z : GaussianInt)
    (hn : (p.map (Int.castRingHom ℂ)).eval (z : ℂ) ≠ 0) :
    1 ≤ ‖(p.map (Int.castRingHom ℂ)).eval (z : ℂ)‖ := by
  have hcomp : GaussianInt.toComplex.comp (Int.castRingHom GaussianInt) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  rw [← hcomp, ← map_map, eval_map_apply] at hn ⊢
  exact one_le_norm_gauss (fun h => hn (by rw [h]; exact GaussianInt.toComplex_zero))

end OMA.P_mo_298182

open Polynomial OMA.P_mo_298182

theorem OMA.solution : type_of% @OMA.S_mo_298182.main := by
  intro p a d H hp ha hd hH hM hnot z
  let P := p.map (Int.castRingHom ℂ)
  let B := H ^ d
  let c := ‖a - (z : ℂ)‖
  have hB : 1 ≤ B := one_le_pow₀ hH
  have hBc : 1 ≤ (B + 2) ^ d := one_le_pow₀ (by linarith)
  have hmul : 1 ≤ B * (B + 2) ^ d :=
    one_le_mul_of_one_le_of_one_le hB hBc
  have hinv : (B * (B + 2) ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmul
  change (B * (B + 2) ^ d)⁻¹ ≤ c
  by_cases hc : 1 ≤ c
  · exact hinv.trans hc
  have hn := eval_nonzero_at_gauss p a hp ha hnot z
  have hp0 : p ≠ 0 := by
    intro h
    apply hn
    simp [h]
  have hP0 : P ≠ 0 := by
    intro h
    exact hn (by change P.eval (z : ℂ) = 0; rw [h, eval_zero])
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from ha)
  have hLC : P.leadingCoeff = q.leadingCoeff := by
    rw [hq, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul]
  have hLC' : 1 ≤ ‖q.leadingCoeff‖ := by
    rw [← hLC, show P.leadingCoeff = (p.leadingCoeff : ℂ) from
      leadingCoeff_map_of_injective (Int.cast_injective) _]
    have h : (p.leadingCoeff : GaussianInt) ≠ 0 :=
      Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp0)
    simpa using one_le_norm_gauss h
  have hMq1 : 1 ≤ q.mahlerMeasure := one_le_mahlerMeasure_of_one_le_norm_leadingCoeff hLC'
  have hpM : P.mahlerMeasure = max 1 ‖a‖ * q.mahlerMeasure := by
    rw [hq, mahlerMeasure_mul, mahlerMeasure_X_sub_C]
  have hMa : ‖a‖ ≤ P.mahlerMeasure := by
    rw [hpM]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) hMq1)
  have hMq : q.mahlerMeasure ≤ B := by
    apply le_trans _ hM
    rw [hpM]
    exact le_mul_of_one_le_left q.mahlerMeasure_nonneg (le_max_left _ _)
  have hzB : ‖(z : ℂ)‖ + 1 ≤ B + 2 := by
    have hz : ‖(z : ℂ)‖ ≤ c + ‖a‖ := by
      calc
        ‖(z : ℂ)‖ = ‖((z : ℂ) - a) + a‖ := by rw [sub_add_cancel]
        _ ≤ ‖(z : ℂ) - a‖ + ‖a‖ := norm_add_le _ _
        _ = c + ‖a‖ := by rw [norm_sub_rev]
    change P.mahlerMeasure ≤ B at hM
    linarith
  have hqd : q.natDegree ≤ d := by
    have hqp : q ∣ P := ⟨X - C a, by rw [hq, mul_comm]⟩
    apply (natDegree_le_of_dvd hqp hP0).trans
    exact (natDegree_map_le (p := p) (f := Int.castRingHom ℂ)).trans hd
  have hpow : (‖(z : ℂ)‖ + 1) ^ q.natDegree ≤ (B + 2) ^ d :=
    (pow_le_pow_left₀ (by positivity) hzB _).trans
      (pow_le_pow_right₀ (by linarith) hqd)
  have hqe : ‖q.eval (z : ℂ)‖ ≤ B * (B + 2) ^ d :=
    (eval_bound q z).trans (mul_le_mul hMq hpow (by positivity) (by linarith))
  have he := norm_eval_at_least_one p z hn
  change 1 ≤ ‖P.eval (z : ℂ)‖ at he
  rw [hq, eval_mul, eval_sub, eval_X, eval_C, norm_mul, norm_sub_rev] at he
  rw [inv_eq_one_div, div_le_iff₀ (show 0 < B * (B + 2) ^ d by linarith)]
  exact he.trans (mul_le_mul_of_nonneg_left hqe (norm_nonneg _))

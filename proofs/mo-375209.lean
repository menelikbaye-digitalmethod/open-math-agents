import OMAStatements.S_mo_375209

open Polynomial OMA.S_mo_375209

section

variable {K : Type*} [Field K]

private theorem commonScale (V : ValuationSubring K) (c : ℕ → K) (s : Finset ℕ) :
    ∃ t : K, t ≠ 0 ∧ t ∈ V ∧ ∀ i ∈ s, t * c i ∈ V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, one_ne_zero, V.one_mem, by simp⟩
  | insert j s _ ih =>
      obtain ⟨t, ht0, ht, hs⟩ := ih
      by_cases hj : c j ∈ V
      · refine ⟨t, ht0, ht, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact V.mul_mem _ _ ht hj
        · exact hs i hi
      · have hj0 : c j ≠ 0 := fun h => hj (h ▸ V.zero_mem)
        have hv : (c j)⁻¹ ∈ V :=
          V.nonunits_subset (V.inv_mem_nonunits_iff.mpr (Or.inr hj))
        refine ⟨t * (c j)⁻¹, mul_ne_zero ht0 (inv_ne_zero hj0), V.mul_mem _ _ ht hv, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simpa only [mul_assoc, inv_mul_cancel₀ hj0, mul_one] using ht
        · simpa only [mul_right_comm] using V.mul_mem _ _ (hs i hi) hv

private theorem shiftedIntegral (V : ValuationSubring K) (F : K[X]) (t : K)
    (ht0 : t ≠ 0) (ht : t ∈ V) (hs : ∀ i ∈ F.support, t * F.coeff i ∈ V) :
    ∀ i, (((C t * X) ^ (F.natDegree + 1)) * F.comp (X - C t⁻¹)).coeff i ∈ V := by
  let m := F.natDegree + 1
  let X' : K[X] := X - C t⁻¹
  let S := Polynomial.lifts V.subtype
  have hCX : C t * X' = C t * X - 1 := by
    dsimp only [X']
    rw [mul_sub, ← C_mul, mul_inv_cancel₀ ht0, C_1]
  have hC {x : K} (hx : x ∈ V) : (C x : K[X]) ∈ S :=
    C'_mem_lifts (f := V.subtype) ⟨⟨x, hx⟩, rfl⟩
  have hX : (X : K[X]) ∈ S := X_mem_lifts V.subtype
  have hY : C t * X - 1 ∈ S := by
    rw [show (C t * X - 1 : K[X]) = C t * X + C (-1) by simp [sub_eq_add_neg]]
    exact S.add_mem (S.mul_mem (hC ht) hX) (hC (V.neg_mem _ V.one_mem))
  have hlift : (C t * X) ^ m * F.comp X' ∈ S := by
    rw [comp_eq_sum_left, Polynomial.sum, Finset.mul_sum]
    apply S.sum_mem
    intro i hi
    have him : i ≤ F.natDegree := le_natDegree_of_mem_supp i hi
    have hm : m = (F.natDegree - i + 1) + i := by dsimp only [m]; omega
    have he :
        (C t * X) ^ m * (C (F.coeff i) * X' ^ i) =
          C (t ^ (F.natDegree - i) * (t * F.coeff i)) * X ^ m * (C t * X - 1) ^ i := by
      rw [← hCX, mul_pow, mul_pow, ← C_pow, ← C_pow]
      have htPow : t ^ m = t ^ (F.natDegree - i) * t * t ^ i := by
        rw [hm, pow_add, pow_succ]
      simp only [htPow, C_mul]
      ring
    rw [he]
    exact S.mul_mem (S.mul_mem (hC (V.mul_mem _ _ (V.pow_mem ht _) (hs i hi))) (S.pow_mem hX m))
      (S.pow_mem hY i)
  obtain ⟨q, hq⟩ := (mem_lifts _).mp hlift
  intro i
  change ((C t * X) ^ m * F.comp X').coeff i ∈ V
  rw [← hq, coeff_map]
  exact (q.coeff i).property

/-- A lift at zero for a normalized polynomial with coefficients in the field.
At the shifted point `t⁻¹`, the factor `(C t * X) ^ (m + 1)` evaluates to one.
Its contribution to the derivative lies in the maximal ideal. -/
private theorem liftAtZero (V : ValuationSubring K) (hV : HasLift V)
    (F : K[X]) (h0 : F.eval 0 ∈ V.nonunits) (h1 : F.derivative.eval 0 = 1) :
    ∃ z ∈ V.nonunits, F.eval z = 0 := by
  obtain ⟨t, ht0, ht, hs⟩ := commonScale V F.coeff F.support
  let m := F.natDegree
  let Q := (C t * X) ^ (m + 1) * F.comp (X - C t⁻¹)
  have hQ0 : Q.eval t⁻¹ ∈ V.nonunits := by
    simpa [Q, eval_comp, ht0] using h0
  have hQ' : Q.derivative.eval t⁻¹ = 1 + ((m + 1 : ℕ) : K) * t * F.eval 0 := by
    simp only [Q, derivative_mul, derivative_pow_succ, derivative_comp, derivative_sub,
      derivative_C, derivative_X, sub_zero, mul_one, eval_add, eval_mul,
      eval_pow, eval_C, eval_X, eval_comp, eval_sub, sub_self, eval_zero,
      mul_inv_cancel₀ ht0, one_pow, h1, one_mul, Nat.cast_add, Nat.cast_one]
    ring
  have herror : (((m + 1 : ℕ) : K) * t * F.eval 0) ∈ V.nonunits := by
    rw [V.mem_nonunits_iff, map_mul]
    have hc : V.valuation (((m + 1 : ℕ) : K) * t) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (V.mul_mem _ _ (natCast_mem V.toSubring _) ht)
    exact (mul_le_of_le_one_left zero_le hc).trans_lt (V.mem_nonunits_iff.mp h0)
  obtain ⟨b, hb, hroot⟩ := hV Q (shiftedIntegral V F t ht0 ht hs) t⁻¹ hQ0
    (hQ' ▸ V.valuation.map_one_add_of_lt (V.mem_nonunits_iff.mp herror))
  have hb0 : b ≠ 0 := by
    intro h
    subst b
    rw [sub_zero, V.inv_mem_nonunits_iff] at hb
    exact hb.elim ht0 (fun hn => hn ht)
  refine ⟨b - t⁻¹, by simpa only [neg_sub] using V.nonunits.neg_mem hb, ?_⟩
  have hr : (t * b) ^ (m + 1) * F.eval (b - t⁻¹) = 0 := by simpa [Q, eval_comp] using hroot
  exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ (mul_ne_zero ht0 hb0))

end

theorem OMA.solution : type_of% @OMA.S_mo_375209.main := by
  intro K _ V W hVW hV
  by_cases hWV : W ≤ V
  · rwa [le_antisymm hWV hVW]
  have hstrict : ∃ u : K, u ∈ W ∧ u ∉ V := by
    by_contra! h
    exact hWV (fun x hx => h x hx)
  obtain ⟨u, huW, huV⟩ := hstrict
  have hu0 : u ≠ 0 := fun h => huV (h ▸ V.zero_mem)
  have huval : W.valuation u = 1 := by
    refine le_antisymm ((W.valuation_le_one_iff u).mpr huW) (le_of_not_gt fun h => ?_)
    exact huV (V.nonunits_subset ((ValuationSubring.nonunits_le_nonunits.mpr hVW) (W.mem_nonunits_iff.mpr h)))
  let η := u⁻¹
  have hη : η ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (Or.inr huV)
  have hηW : W.valuation η = 1 := by simp [η, map_inv₀, huval]
  intro P _ a ha hda
  by_cases hPa : P.eval a = 0
  · exact ⟨a, by simp, hPa⟩
  have hd0 : P.derivative.eval a ≠ 0 := by
    intro he
    rw [he, map_zero] at hda
    exact zero_ne_one hda
  let d := P.eval a / (η * P.derivative.eval a)
  have hη0 : η ≠ 0 := inv_ne_zero hu0
  have hd : d ≠ 0 := div_ne_zero hPa (mul_ne_zero hη0 hd0)
  have hdW : W.valuation d < 1 := by
    simp [d, map_div₀, map_mul, hηW, hda, W.mem_nonunits_iff.mp ha]
  -- This normalization fixes the derivative at one and the constant term at η.
  let F := C (d * P.derivative.eval a)⁻¹ * P.comp (C a + C d * X)
  have hF0 : F.eval 0 ∈ V.nonunits := by
    have he : F.eval 0 = η := by
      simp only [F, eval_mul, eval_C, eval_comp, eval_add, eval_X, mul_zero, add_zero]
      dsimp only [d]
      field_simp [hPa, hη0, hd0]
    exact he.symm ▸ hη
  have hF1 : F.derivative.eval 0 = 1 := by
    simp only [F, derivative_mul, derivative_C, derivative_comp, derivative_add, derivative_X,
      zero_mul, zero_add, mul_one, eval_mul, eval_C, eval_comp, eval_add, eval_X, mul_zero, add_zero]
    exact inv_mul_cancel₀ (mul_ne_zero hd hd0)
  obtain ⟨z, hz, hFz⟩ := liftAtZero V hV F hF0 hF1
  refine ⟨a + d * z, ?_, ?_⟩
  · rw [show a - (a + d * z) = -(d * z) by ring]
    apply W.nonunits.neg_mem
    rw [W.mem_nonunits_iff, map_mul]
    have hzW : W.valuation z ≤ 1 :=
      (W.valuation_le_one_iff z).mpr (hVW (V.nonunits_subset hz))
    exact (mul_le_of_le_one_right zero_le hzW).trans_lt hdW
  · have he : (d * P.derivative.eval a)⁻¹ * P.eval (a + d * z) = 0 := by
      simpa [F, eval_comp] using hFz
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (mul_ne_zero hd hd0))

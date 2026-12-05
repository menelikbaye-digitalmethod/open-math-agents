import OMAStatements.S_mo_451077

open OMA.S_mo_451077
private theorem stay (m : ℕ) (hm : 0 < m) (k : ℕ) :
    0 ≤ keep m k ∧ keep m k ≤ 1 ∧ 2*m*(1-keep m k) ≤ (k:ℝ)*(k-1) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  induction k with
  | zero => simp [keep]
  | succ k ih =>
    have hq : max 0 (1-(k:ℝ)/m) ≤ 1 := max_le (by norm_num) (by have := div_nonneg (Nat.cast_nonneg k (α := ℝ)) hp.le; linarith)
    have hδ : 1-max 0 (1-(k:ℝ)/m) ≤ (k:ℝ)/m := by linarith [le_max_right 0 (1-(k:ℝ)/m)]
    have step : 1-keep m (k+1) ≤ (1-keep m k)+(k:ℝ)/m := by
      rw [keep]; nlinarith [mul_nonneg (sub_nonneg.mpr ih.2.1) (sub_nonneg.mpr hq)]
    refine ⟨mul_nonneg ih.1 (le_max_left _ _), (mul_le_of_le_one_right ih.1 hq).trans ih.2.1, ?_⟩
    have hc := mul_le_mul_of_nonneg_left step (show (0:ℝ)≤2*m by positivity)
    have hd : (m:ℝ)*((k:ℝ)/m)=k := by field_simp
    push_cast
    nlinarith [ih.2.2]
theorem OMA.solution : type_of% @OMA.S_mo_451077.main := by
  intro m K hm μ hμ L
  dsimp only
  let a : Fin (K+1) → ℝ := fun k => coeff μ L k
  change (∀ k, 0 ≤ a k) → 0 < a 0 → _
  intro ha hzero
  let Z := ∑ k, a k
  let W := ∑ k, a k*keep m k
  have hZ : 0 < Z := lt_of_lt_of_le hzero (Finset.single_le_sum (fun k _ => ha k) (Finset.mem_univ 0))
  have hk (k : Fin (K+1)) := stay m hm k
  have hW : 0 < W := by
    have h := Finset.single_le_sum (f := fun k : Fin (K+1) => a k*keep m k) (fun k _ => mul_nonneg (ha k) (hk k).1) (Finset.mem_univ 0)
    exact lt_of_lt_of_le (by simpa [keep] using hzero) h
  have WZ : W ≤ Z := Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (ha k) (hk k).2.1
  have loc (k : Fin (K+1)) : |a k/Z-a k*keep m k/W| ≤
      (a k/Z-a k*keep m k/Z)+(a k*keep m k/W-a k*keep m k/Z) := by
    have ha1 := div_le_div_of_nonneg_right (mul_le_of_le_one_right (ha k) (hk k).2.1) hZ.le
    have ha2 := div_le_div_of_nonneg_left (mul_nonneg (ha k) (hk k).1) hW WZ
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have sumloc := Finset.sum_le_sum (s := Finset.univ) (fun k _ => loc k)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div] at sumloc
  change (∑ k, |a k/Z-a k*keep m k/W|) ≤ _ at sumloc ⊢
  change _ ≤ (Z/Z-W/Z)+(W/W-W/Z) at sumloc
  rw [div_self hZ.ne',div_self hW.ne'] at sumloc
  apply sumloc.trans
  have idsum : (∑ k, a k*(2*(m:ℝ)*(1-keep m k))) = 2*m*(Z-W) := by
    dsimp [Z,W]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have moment' := Finset.sum_le_sum (s := Finset.univ) (fun k _ => mul_le_mul_of_nonneg_left (hk k).2.2 (ha k))
  rw [idsum] at moment'
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  change _ ≤ (∑ k, a k*(k:ℝ)*((k:ℝ)-1))/((m:ℝ)*Z)
  rw [le_div_iff₀ (mul_pos hp hZ)]
  have heq : ((1-W/Z)+(1-W/Z))*((m:ℝ)*Z) = 2*m*(Z-W) := by field_simp; ring
  rw [heq]
  simpa only [mul_assoc] using moment'

import OMAStatements.S_mo_114275

open Finset OMA.S_mo_114275

private theorem geo {m : ℕ} (a : Fin m → ℝ) (h : ∀ i, |a i| < 1) :
    HasSum (fun d : Fin m → ℕ => ∏ i, a i^d i) (∏ i, (1-a i)⁻¹) := by
  induction m with
  | zero =>
    convert (hasSum_fintype (fun d : Fin 0 → ℕ => ∏ i, a i^d i)) using 1 <;> simp
  | succ m ih =>
    have H := ih (fun i => a i.succ) (fun i => h i.succ)
    have G := hasSum_geometric_of_norm_lt_one (show ‖a 0‖ < 1 by simpa [Real.norm_eq_abs] using h 0)
    have ga : Summable (fun k : ℕ => ‖a 0^k‖) := by simpa only [Real.norm_eq_abs] using G.summable.abs
    have ha : Summable (fun d : Fin m → ℕ => ‖∏ i, a i.succ ^ d i‖) := by
      simpa only [Real.norm_eq_abs] using H.summable.abs
    have S := G.mul H (summable_mul_of_summable_norm (f:=fun k : ℕ => a 0^k)
      (g:=fun d : Fin m → ℕ => ∏ i, a i.succ ^ d i) ga ha)
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => ℕ)).hasSum_iff]
    simpa [Fin.prod_univ_succ,Function.comp_def,Fin.consEquiv,mul_comm] using S

private theorem prodRows {m : ℕ} (a : Fin m → ℝ) (d : Fin m → ℕ) :
    (∏ i, a i ^ rows d i) = ∏ j, (prefixWeight a j)^d j := by
  simp only [rows,prefixWeight,← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j hj
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : i ≤ j <;> simp [h]

private theorem weighted {m : ℕ} (x y z : Fin m → ℝ) (d : Fin m → ℕ) :
    (∏ i, z i^rows d i)*alternant x (fun i => rows d i + base i)*
      alternant y (fun i => rows d i + base i) =
    ∑ p : Equiv.Perm (Fin m), ∑ q : Equiv.Perm (Fin m),
      ((((Equiv.Perm.sign p : ℤˣ):ℤ):ℝ)*(((Equiv.Perm.sign q : ℤˣ):ℤ):ℝ)*
        (∏ i, (x (p i)*y (q i))^base i))*
      ∏ j, (prefixWeight (fun i => z i*x (p i)*y (q i)) j)^d j := by
  unfold alternant
  conv_lhs => lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← prodRows]
  simp only [pow_add,mul_pow,Finset.prod_mul_distrib]
  ring

private theorem rationalHasSum {m : ℕ} (x y z : Fin m → ℝ)
    (h : ∀ (p q : Equiv.Perm (Fin m)) j, |prefixWeight (fun i => z i*x (p i)*y (q i)) j| < 1) :
    HasSum (fun d => (∏ i, z i^(rows d i)) * schur x d * schur y d) (rationalSum x y z) := by
  have H (p q : Equiv.Perm (Fin m)) := (geo _ (h p q)).mul_left
    (((((Equiv.Perm.sign p : ℤˣ):ℤ):ℝ)*(((Equiv.Perm.sign q : ℤˣ):ℤ):ℝ))*
      ∏ i, (x (p i)*y (q i))^base i)
  have S := hasSum_sum (s:=univ) (fun p _ => hasSum_sum (s:=univ) (fun q _ => H p q))
  apply (S.div_const (alternant x base * alternant y base)).congr_fun
  intro d
  rw [← weighted]
  unfold schur
  ring

private theorem witness :
    rationalSum (![values 0,values 1,values 2] : Fin 3 → ℚ)
      (![values 3,values 4,values 5]) (![1,values 6,values 7]) < 0 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_114275.main := by
  constructor
  · intro m x y z hx hy h
    exact rationalHasSum x y z h
  · dsimp only
    intro n e v he
    apply ne_of_lt (witness.trans _)
    apply Finset.prod_pos
    intro j hj
    apply zpow_pos
    apply sub_pos.mpr
    apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_prod]
    have bounds (i : Fin 8) : |values i| < 1 := by fin_cases i <;> norm_num [values]
    obtain ⟨i,hi⟩ := he j
    calc
      _ = ∏ k, |values k| ^ e j k := by simp
      _ < ∏ _ : Fin 8, (1:ℚ) := by
        apply Finset.prod_lt_prod
        · intro k hk
          have hp : 0 < |values k| := by fin_cases k <;> norm_num [values]
          exact pow_pos hp _
        · intro k hk; exact pow_le_one₀ (abs_nonneg _) (bounds k).le
        · exact ⟨i,mem_univ _,pow_lt_one₀ (abs_nonneg _) (bounds i) hi⟩
      _ = _ := by simp

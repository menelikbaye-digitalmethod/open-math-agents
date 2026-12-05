import OMAStatements.S_mo_471804

open OMA.S_mo_471804 Polynomial

namespace ClusteredCG

theorem signs {m : ℕ} (a b : Fin m → ℝ) (hr : ∀ i, 0 < a i ∧ a i ≤ b i)
    (hs : ∀ i j, i < j → b i ≤ a j) :
    0 < (gapPoly a b).eval 0 ∧ ∀ x ∈ bands a b, (gapPoly a b).eval x ≤ 0 := by
  classical
  constructor
  · simp only [gapPoly,eval_prod,eval_mul,eval_sub,eval_X,eval_C,zero_sub,neg_mul_neg]
    exact Finset.prod_pos fun i _ => mul_pos (hr i).1 ((hr i).1.trans_le (hr i).2)
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    have H (j : Fin m) (hj : j ≠ i) : 0 ≤ (x-a j)*(x-b j) := by
      rcases lt_or_gt_of_ne hj with h|h
      · exact mul_nonneg (by linarith [(hr j).2,hs j i h,hi.1]) (by linarith [hs j i h,hi.1])
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hs i j h,hi.2]) (by linarith [hs i j h,(hr j).2,hi.2])
    simp only [gapPoly,eval_prod,eval_mul,eval_sub,eval_X,eval_C]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.1) (sub_nonpos.mpr hi.2))
      (Finset.prod_nonneg fun j hj => H j (Finset.ne_of_mem_erase hj))

theorem bounded {m : ℕ} (a b : Fin m → ℝ) (x : ℝ) (hx : x ∈ bands a b) :
    -(gapPoly a b).eval x ≤ depth a b := by
  have hc : IsCompact (bands a b) := isCompact_iUnion fun _ => isCompact_Icc
  apply le_csSup (hc.bddAbove_image (gapPoly a b).continuous.neg.continuousOn)
  exact Set.mem_image_of_mem _ hx

theorem degree_bound {m : ℕ} (a b : Fin m → ℝ) : (gapPoly a b).natDegree ≤ 2*m := by
  classical
  let g (i : Fin m) : ℝ[X] := (X - C (a i)) * (X - C (b i))
  have hd (i : Fin m) : (g i).natDegree ≤ 2 := by
    change ((X - C (a i)) * (X - C (b i))).natDegree ≤ 2
    have H := @Polynomial.natDegree_mul_le ℝ _ ((X : ℝ[X]) - C (a i)) (X - C (b i))
    rw [Polynomial.natDegree_X_sub_C,Polynomial.natDegree_X_sub_C] at H
    exact H
  calc
    _ ≤ ∑ i, (g i).natDegree := Polynomial.natDegree_prod_le Finset.univ g
    _ ≤ ∑ _ : Fin m, 2 := Finset.sum_le_sum fun i _ => hd i
    _ = _ := by simp [Nat.mul_comm]

end ClusteredCG

theorem OMA.solution : type_of% @OMA.S_mo_471804.main := by
  classical
  intro m n a b ev e₀ hm hr hs hEv
  let G := gapPoly a b
  let D := depth a b
  have H := ClusteredCG.signs a b hr hs
  have hg : 0 < G.eval 0 := H.1
  have hD₀ : 0 ≤ D := by
    let i : Fin m := ⟨0,hm⟩
    have h : a i ∈ bands a b := Set.mem_iUnion.mpr ⟨i,le_rfl,(hr i).2⟩
    exact (neg_nonneg.mpr (H.2 _ h)).trans (ClusteredCG.bounded _ _ _ h)
  have evPos (i) : 0 < ev i := by
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hEv i)
    exact (hr j).1.trans_le hj.1
  refine ⟨hg,hD₀,?_,?_⟩
  · intro hD e he
    let P := C (G.eval 0)⁻¹ * G
    have hdeg : P.natDegree ≤ 2*m := Polynomial.natDegree_mul_le.trans (by simpa using ClusteredCG.degree_bound a b)
    have hP₀ : P.eval 0 = 1 := by simp [P,hg.ne']
    have hv (i) : P.eval (ev i) = 0 := by
      have lo := ClusteredCG.bounded a b _ (hEv i)
      change -G.eval (ev i) ≤ D at lo
      change D = 0 at hD
      have hi := H.2 _ (hEv i)
      have hz : G.eval (ev i) = 0 := by change G.eval (ev i) ≤ 0 at hi; linarith
      simp [P,hz]
    have hener := he.2 P hdeg hP₀
    simp [hv,energy] at hener
    funext i
    have hl := Finset.single_le_sum (f:=fun i => ev i * e i ^ 2)
      (fun j _ => mul_nonneg (evPos j).le (sq_nonneg _)) (Finset.mem_univ i)
    have hz : ev i * (e i)^2 = 0 := le_antisymm (hl.trans hener) (by positivity [evPos i])
    simpa using (mul_eq_zero.mp hz).resolve_left (evPos i).ne'
  · intro hD k e he
    change 0 < D at hD
    let J := 1 + C (2/D)*G
    let Q := (Chebyshev.T ℝ (k:ℤ)).comp J
    let z := Q.eval 0
    let P := C z⁻¹ * Q
    have jeval (x) : J.eval x = 1+2*G.eval x/D := by simp [J]; ring
    have zval : z = (Chebyshev.T ℝ (k:ℤ)).eval (1+2*G.eval 0/D) := by simp [z,Q,jeval]
    have hz : 0 < z := by
      rw [zval]; apply lt_of_lt_of_le zero_lt_one (Chebyshev.one_le_eval_T_real _ _)
      linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<2) hg) hD]
    have degJ : J.natDegree ≤ 2*m := by
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · simp
      · exact Polynomial.natDegree_mul_le.trans (by simpa using ClusteredCG.degree_bound a b)
    have degQ : Q.natDegree ≤ 2*m*k := by
      apply Polynomial.natDegree_comp_le.trans
      simpa [Chebyshev.natDegree_T,Nat.mul_comm] using Nat.mul_le_mul_left k degJ
    have degP : P.natDegree ≤ 2*m*k :=
      Polynomial.natDegree_mul_le.trans (by simpa using degQ)
    have p₀ : P.eval 0 = 1 := by change (C z⁻¹*Q).eval 0 = 1; simp only [eval_mul,eval_C]; exact inv_mul_cancel₀ hz.ne'
    have hval (x : ℝ) (hx : x ∈ bands a b) : |P.eval x| ≤ z⁻¹ := by
      have hlu := ClusteredCG.bounded a b x hx
      have hup := H.2 x hx
      change -(G.eval x) ≤ D at hlu
      change G.eval x ≤ 0 at hup
      have hcoord : |J.eval x| ≤ 1 := by
        rw [jeval,abs_le]
        constructor
        · have hb : -2 ≤ 2*G.eval x/D := (le_div_iff₀ hD).mpr (by linarith)
          linarith
        · have hb : 2*G.eval x/D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
          linarith
      have hh := Chebyshev.abs_eval_T_real_le_one (k:ℤ) hcoord
      simpa [P,Q,abs_mul,abs_of_pos (inv_pos.mpr hz)] using
        mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hz.le)
    have bound : energy ev e ≤ z⁻¹^2 * energy ev e₀ := by
      apply (he.2 P degP p₀).trans
      simp only [energy,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hsq : (P.eval (ev i))^2 ≤ z⁻¹^2 := by rw [← sq_abs]; gcongr; exact hval _ (hEv i)
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (evPos i).le) (sq_nonneg (e₀ i))]
    have hroot := Real.sqrt_le_sqrt bound
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hz.le)] at hroot
    simpa [zval,div_eq_mul_inv,mul_comm] using hroot

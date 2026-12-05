import OMAStatements.S_oeis_a194554

open OMA.S_oeis_a194554 Complex

private noncomputable abbrev P : ℂ := (Real.pi : ℂ)
private noncomputable abbrev E : ℂ := (Real.exp Real.pi : ℂ)
private noncomputable abbrev algRank := AlgebraicIndependent.matroid ℚ ℂ

private theorem rank_bound {s t : Set ℂ}
    (h : ∀ x ∈ s, IsAlgebraic (Algebra.adjoin ℚ t) x) : algRank.eRk s ≤ t.encard := by
  calc
    _ ≤ algRank.eRk (algRank.closure t) := algRank.eRk_mono (by
      rw [AlgebraicIndependent.matroid_closure_eq]
      exact h)
    _ = algRank.eRk t := algRank.eRk_closure_eq t
    _ ≤ _ := algRank.eRk_le_encard t

private theorem gen {s : Set ℂ} {x : ℂ} (hx : x ∈ s) : IsAlgebraic (Algebra.adjoin ℚ s) x :=
  isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin hx⟩ : Algebra.adjoin ℚ s)

private theorem imag_alg (s : Set ℂ) : IsAlgebraic (Algebra.adjoin ℚ s) I := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [I_sq]
  exact (isAlgebraic_one (R := Algebra.adjoin ℚ s)).neg

private theorem indep_two : LinearIndependent ℚ (![P, P*I] : Fin 2 → ℂ) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, 
    Algebra.smul_def] at hf
  have hre := congrArg Complex.re hf
  have him := congrArg Complex.im hf
  simp [P, Complex.mul_re, Complex.mul_im] at hre him
  fin_cases i
  · exact hre
  · exact him

private theorem irrational_exp (sc : Schanuel) (r : ℚ) : E ≠ (r : ℂ) := by
  intro eq
  have h := sc 2 _ indep_two
  have hr := rank_bound (t := {P}) (s := Set.range ![P, P*I] ∪
      Set.range (Complex.exp ∘ ![P, P*I])) (by
    have hp : IsAlgebraic (Algebra.adjoin ℚ {P}) P := gen (by simp)
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩) <;> fin_cases i
    · exact hp
    · exact hp.mul (imag_alg _)
    · change IsAlgebraic _ (Complex.exp P)
      rw [show Complex.exp P = E from (Complex.ofReal_exp _).symm, eq]
      exact (isAlgebraic_ratCast ℚ r).extendScalars (FaithfulSMul.algebraMap_injective ℚ _)
    · change IsAlgebraic _ (Complex.exp (P*I))
      rw [Complex.exp_pi_mul_I]
      exact (isAlgebraic_one (R := Algebra.adjoin ℚ {P})).neg)
  have bad := h.trans hr
  simpa using bad

private theorem indep_three (sc : Schanuel) :
    LinearIndependent ℚ (![P, P*I, P*I*E] : Fin 3 → ℂ) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two,  Algebra.smul_def] at hf
  have hre := congrArg Complex.re hf
  have him := congrArg Complex.im hf
  simp [P, E, Complex.mul_re, Complex.mul_im] at hre him
  have f0 : f 0 = 0 := hre
  rw [← Complex.ofReal_exp, Complex.ofReal_re] at him
  have rel : (f 1 : ℝ) + (f 2 : ℝ) * Real.exp Real.pi = 0 := by
    apply (mul_eq_zero.mp (show ((f 1 : ℝ) + (f 2 : ℝ)*Real.exp Real.pi)*Real.pi = 0 by nlinarith only [him])).resolve_right Real.pi_ne_zero
  have f2 : f 2 = 0 := by
    by_contra hn
    have hne : (f 2 : ℝ) ≠ 0 := by exact_mod_cast hn
    apply irrational_exp sc (-f 1 / f 2)
    have er : Real.exp Real.pi = -(f 1 : ℝ) / (f 2 : ℝ) := (eq_div_iff hne).2 (by linarith [rel, mul_comm (f 2 : ℝ) (Real.exp Real.pi)])
    change ((Real.exp Real.pi : ℝ) : ℂ) = _
    rw [er]
    push_cast
    rfl
  have f1 : f 1 = 0 := by simpa [f2] using rel
  fin_cases i <;> assumption

theorem OMA.solution : type_of% @OMA.S_oeis_a194554.main := by
  intro sc halg
  have h := sc 3 _ (indep_three sc)
  let t : Set ℂ := {P,E}
  have hp : IsAlgebraic (Algebra.adjoin ℚ t) P := gen (by simp [t])
  have he : IsAlgebraic (Algebra.adjoin ℚ t) E := gen (by simp [t])
  have hi := imag_alg t
  have hz : Complex.exp (P*I*E) = (I ^ E)^2 := by
    rw [Complex.cpow_def_of_ne_zero I_ne_zero, Complex.log_I, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hr := rank_bound (t := t) (s := Set.range ![P,P*I,P*I*E] ∪
      Set.range (Complex.exp ∘ ![P,P*I,P*I*E])) (by
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩) <;> fin_cases i
    · exact hp
    · exact hp.mul hi
    · exact (hp.mul hi).mul he
    · change IsAlgebraic _ (Complex.exp P)
      rw [show Complex.exp P = E from (Complex.ofReal_exp _).symm]
      exact he
    · change IsAlgebraic _ (Complex.exp (P*I))
      rw [Complex.exp_pi_mul_I]
      exact (isAlgebraic_one (R := Algebra.adjoin ℚ t)).neg
    · change IsAlgebraic _ (Complex.exp (P*I*E))
      rw [hz]
      exact (halg.extendScalars (FaithfulSMul.algebraMap_injective ℚ (Algebra.adjoin ℚ t))).pow 2)
  have card : t.encard ≤ 2 := by
    have hh := Set.encard_insert_le ({E} : Set ℂ) P
    rw [Set.encard_singleton] at hh
    exact hh.trans (by norm_num)
  have bad := (h.trans hr).trans card
  norm_num at bad

import OMAStatements.S_arxiv_2203_01487

open OMA.S_arxiv_2203_01487 Matrix

theorem key_2203 {m : ℕ} (n : ℕ) (K Sig S : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (hc : 0 < c)
    (hK : 0 < K.det) (h : Sig⁻¹ = c • K) :
    logLik n Sig S
      = ((n : ℝ) / 2) * ((m : ℝ) * Real.log c + Real.log K.det - c * (S * K).trace) := by
  have h1 : Sig.det⁻¹ = c ^ m * K.det := by
    rw [← Ring.inverse_eq_inv', ← Matrix.det_nonsing_inv, h, Matrix.det_smul, Fintype.card_fin]
  have h2 : Real.log Sig.det = -((m : ℝ) * Real.log c + Real.log K.det) := by
    rw [← inv_inv Sig.det, Real.log_inv, h1, Real.log_mul (pow_pos hc m).ne' hK.ne',
      Real.log_pow]
  unfold logLik
  rw [h2, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem mem_2203 {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (hK : K.PosDef) (c : ℝ) (hc : 0 < c) :
    ((1 / c) • K⁻¹) ∈ concentrationModel K ∧ ((1 / c) • K⁻¹)⁻¹ = c • K := by
  have hu : IsUnit K.det := hK.det_pos.ne'.isUnit
  have hinv : ((1 / c) • K⁻¹)⁻¹ = c • K := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_smul_comm, Matrix.nonsing_inv_mul K hu, one_div, inv_mul_cancel₀ hc.ne',
      one_smul]
  exact ⟨⟨hK.inv.smul (by positivity), c, hinv⟩, hinv⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_01487.main := by
  intro m n hn
  have hn2 : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  refine ⟨?_, ?_⟩
  · intro Θ Sig _ _ S hS T hT a b ha hb hab
    have haff : ∀ U : Matrix (Fin m) (Fin m) ℝ,
        logLik n U (a • S + b • T) = a * logLik n U S + b * logLik n U T := by
      intro U
      unfold logLik
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      have hb1 : b = 1 - a := by linarith
      subst hb1
      ring
    refine ⟨?_, ?_⟩
    · rcases ha.eq_or_lt with h0 | h0
      · subst h0
        have : b = 1 := by linarith
        subst this
        simpa using hT.1
      · exact (hS.1.smul h0).add_posSemidef (hT.1.posSemidef.smul hb)
    · intro U hU
      rw [haff, haff]
      have h1 := hS.2 U hU
      have h2 := hT.2 U hU
      nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · intro K lam hK hlam
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      ext S
      have hS : S.PosDef := by
        rw [Subsingleton.elim S 1]
        exact Matrix.PosDef.one
      simp only [logVor, Set.mem_ofPred_eq, hS, true_and]
      constructor
      · intro _
        simp [Matrix.trace]
      · intro _ U _
        rw [Subsingleton.elim U ((1 / lam) • K⁻¹)]
    · have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hKd : 0 < K.det := hK.det_pos
      ext S
      simp only [logVor, Set.mem_ofPred_eq]
      refine and_congr_right fun hS => ?_
      set t := (S * K).trace with ht
      have e0 := key_2203 n K _ S lam hlam hKd (mem_2203 K hK lam hlam).2
      constructor
      · intro h
        have ineq : ∀ c : ℝ, 0 < c →
            (m : ℝ) * Real.log c - c * t ≤ (m : ℝ) * Real.log lam - lam * t := by
          intro c hc
          have h1 := h _ (mem_2203 K hK c hc).1
          rw [e0, key_2203 n K _ S c hc hKd (mem_2203 K hK c hc).2] at h1
          have := le_of_mul_le_mul_left h1 hn2
          linarith
        rcases le_or_gt t 0 with ht0 | ht0
        · exfalso
          have h1 := ineq (lam * Real.exp 1) (by positivity)
          rw [Real.log_mul hlam.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
          have he : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
          have : lam * t * (Real.exp 1 - 1) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlam.le ht0)
              (by linarith)
          nlinarith
        · have hx : 0 < lam * t / m := by positivity
          have h1 := ineq ((m : ℝ) / t) (by positivity)
          have h2 : (m : ℝ) / t = lam / (lam * t / m) := by
            field_simp
          rw [h2, Real.log_div hlam.ne' hx.ne'] at h1
          have h3 : lam / (lam * t / m) * t = m := by field_simp
          rw [h3] at h1
          have h4 : lam * t = m * (lam * t / m) := by field_simp
          by_contra hne
          have hx1 : lam * t / m ≠ 1 := by
            intro h5
            apply hne
            rw [eq_div_iff hlam.ne']
            rw [div_eq_one_iff_eq hmR.ne'] at h5
            linarith
          have h6 := Real.log_lt_sub_one_of_pos hx hx1
          have h1b : (m : ℝ) * (Real.log lam - Real.log (lam * t / m)) - m
              ≤ m * Real.log lam - m * (lam * t / m) := by
            rw [← h4]; exact h1
          nlinarith [mul_pos hmR (sub_pos.2 h6)]
      · intro htm U hU
        obtain ⟨hPD, c, hcK⟩ := hU
        have hc : 0 < c := by
          have h1 : 0 < (U⁻¹).trace := hPD.inv.trace_pos
          rw [hcK, Matrix.trace_smul, smul_eq_mul] at h1
          have h2 : 0 < K.trace := hK.trace_pos
          by_contra hneg
          have hneg := not_lt.1 hneg
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg h2.le]
        rw [e0, key_2203 n K U S c hc hKd hcK]
        apply mul_le_mul_of_nonneg_left _ hn2.le
        have hx : 0 < c / lam := by positivity
        have h1 := Real.log_le_sub_one_of_pos hx
        rw [Real.log_div hc.ne' hlam.ne'] at h1
        have h2 : c * t = m * (c / lam) := by rw [htm]; field_simp
        have h3 : lam * t = m := by rw [htm]; field_simp
        rw [h2, h3]
        nlinarith

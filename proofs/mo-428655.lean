import OMAStatements.S_mo_428655

open OMA.S_mo_428655 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_428655.main := by
  have rdet {n} (B : Mat n) : (realify B).det = (B.det : ℝ) := by
    simpa [realify] using ((Int.castRingHom ℝ).map_det B).symm
  have dnz {n} {B : Mat n} (h : (realify B).PosDef) : B.det ≠ 0 := fun hd => by
    have ⟨v, hv, hm⟩ := exists_mulVec_eq_zero_iff.2 (show (realify B).det = 0 by rw [rdet, hd, Int.cast_zero])
    have hp := h.dotProduct_mulVec_pos hv; rw [hm, dotProduct_zero] at hp; exact lt_irrefl 0 hp
  refine ⟨⟨!![-1, 0; 0, 0], by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    ⟨-1, by norm_num, ![1, 0], fun h => by simpa using congr_fun h 0, by ext i; fin_cases i <;> simp [realify, mulVec, dotProduct]⟩,
    by simp [det_fin_two], fun _ _ ⟨hpd, hd⟩ => dnz hpd (by simpa [det_fin_two] using hd)⟩, ?_, fun n A hdet => ?_⟩
  · intro m C L
    let A0 : Mat 2 := !![1, 0; 0, -1]
    have hA (k : ℤ) (hk : k ≠ 0) : (k • A0).IsSymm ∧ hasNegative (k • A0) ∧ hasNegative (-(k • A0)) ∧ (k • A0).det ≠ 0 :=
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A0],
       (lt_or_gt_of_ne hk).elim
         (fun h => ⟨k, Int.cast_lt_zero.2 h, ![1, 0], fun e => by simpa using congr_fun e 0, by ext i; fin_cases i <;> simp [A0, realify, mulVec, dotProduct]⟩)
         (fun h => ⟨-k, neg_lt_zero.2 (Int.cast_pos.2 h), ![0, 1], fun e => by simpa using congr_fun e 1, by ext i; fin_cases i <;> simp [A0, realify, mulVec, dotProduct]⟩),
       (lt_or_gt_of_ne hk).elim
         (fun h => ⟨k, Int.cast_lt_zero.2 h, ![0, 1], fun e => by simpa using congr_fun e 1, by ext i; fin_cases i <;> simp [A0, realify, mulVec, dotProduct]⟩)
         (fun h => ⟨-k, neg_lt_zero.2 (Int.cast_pos.2 h), ![1, 0], fun e => by simpa using congr_fun e 0, by ext i; fin_cases i <;> simp [A0, realify, mulVec, dotProduct]⟩),
       by simp [A0, det_fin_two, hk]⟩
    let M : Mat m := L A0
    by_cases hM0 : M = 0
    · let k : ℤ := (C.det.natAbs : ℤ) + 2
      have ⟨s, n1, n2, d⟩ := hA k (by positivity)
      refine ⟨k • A0, s, n1, n2, d, fun ⟨hpd, hd⟩ => ?_⟩
      have e : C + L (k • A0) = C := by rw [L.map_smul, show L A0 = M from rfl, hM0, smul_zero, add_zero]
      rw [e] at hpd hd
      have hle : k.natAbs * k.natAbs ≤ C.det.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.2 (dnz hpd)) (by simpa [A0, det_fin_two, Int.natAbs_mul] using Int.natAbs_dvd_natAbs.2 hd)
      have : k.natAbs = C.det.natAbs + 2 := by dsimp [k]; omega
      rw [this] at hle; nlinarith
    · by_cases hMs : M.IsSymm
      · have ⟨v, hv, hqM⟩ : ∃ v : Fin m → ℤ, v ≠ 0 ∧ v ⬝ᵥ M *ᵥ v ≠ 0 := by
          by_cases hd : ∃ i, M i i ≠ 0
          · have ⟨i, hi⟩ := hd
            exact ⟨Pi.single i 1, fun e => by simpa using congr_fun e i, by simp [dotProduct, mulVec, Pi.single_apply, hi]⟩
          · push Not at hd
            have ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by by_contra h; push Not at h; exact hM0 (ext h)
            have hne : i ≠ j := fun e => hij (e ▸ hd i)
            refine ⟨Pi.single i 1 + Pi.single j 1, fun e => by have := congr_fun e i; simp [hne.symm] at this, ?_⟩
            have hji : M j i = M i j := (congr_arg (fun X => X j i) hMs.eq).symm
            have hval : (Pi.single i (1 : ℤ) + Pi.single j 1) ⬝ᵥ M *ᵥ (Pi.single i 1 + Pi.single j 1) = 2 * M i j := by
              simp only [dotProduct_add, add_dotProduct, mulVec_add, mulVec_single]; simp [hd i, hd j, hji]; ring
            rw [hval]; exact mul_ne_zero (by norm_num) hij
        let qC := v ⬝ᵥ C *ᵥ v; let qM := v ⬝ᵥ M *ᵥ v
        let k : ℤ := if 0 < qM then -((qC.natAbs : ℤ) + 1) else (qC.natAbs : ℤ) + 1
        have hk : k ≠ 0 := by dsimp [k]; split_ifs <;> omega
        have ⟨s, n1, n2, d⟩ := hA k hk
        refine ⟨k • A0, s, n1, n2, d, fun ⟨hpd, _⟩ => ?_⟩
        let vr : Fin m → ℝ := fun i => v i
        have hpos := hpd.dotProduct_mulVec_pos (fun e => hv (funext fun i => Int.cast_injective (by simpa [vr] using congr_fun e i)))
        have hCeq : realify (C + L (k • A0)) = realify C + (k : ℝ) • realify M := by
          rw [L.map_smul]; ext i j
          simp only [M, realify, map_apply, Matrix.add_apply, Matrix.smul_apply, Int.coe_castRingHom, smul_eq_mul, Int.cast_add, Int.cast_mul]
        have vcd (X : Mat m) : vr ⬝ᵥ realify X *ᵥ vr = ((v ⬝ᵥ X *ᵥ v : ℤ) : ℝ) := by
          simp only [dotProduct, mulVec, realify, map_apply, Int.coe_castRingHom, vr]; push_cast; rfl
        rw [hCeq, star_trivial, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, vcd, vcd, smul_eq_mul] at hpos
        have hlt : qC + k * qM < 0 := by
          have : -(qC.natAbs : ℤ) ≤ qC ∧ qC ≤ (qC.natAbs : ℤ) := by rcases Int.natAbs_eq qC with h | h <;> omega
          dsimp [k]; split_ifs with h
          · nlinarith [show (1 : ℤ) ≤ qM by omega]
          · nlinarith [show qM ≤ -1 by omega]
        have hlt' : ((qC + k * qM : ℤ) : ℝ) < 0 := Int.cast_lt_zero.2 hlt
        push_cast at hlt'; dsimp [qC, qM] at hlt'; linarith
      · by_cases h1 : works ((1 : ℤ) • A0) (C + L ((1 : ℤ) • A0))
        · have ⟨s, n1, n2, d⟩ := hA 2 (by norm_num)
          refine ⟨(2 : ℤ) • A0, s, n1, n2, d, fun h2 => hMs (ext fun i j => ?_)⟩
          have hs (c : ℤ) (hc : (realify (C + L (c • A0))).IsHermitian) : (C + c • M).IsSymm := by
            rw [L.map_smul] at hc; ext a b
            have := congr_arg (fun X => X a b) hc.eq
            simp only [conjTranspose_apply, star_trivial, realify, map_apply, Int.coe_castRingHom] at this
            exact Int.cast_injective this
          have e1 := congr_arg (fun X => X i j) (hs 1 h1.1.1).eq
          have e2 := congr_arg (fun X => X i j) (hs 2 h2.1.1).eq
          simp only [transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2; change M j i = M i j; linarith
        · have ⟨s, n1, n2, d⟩ := hA 1 (by norm_num); exact ⟨(1 : ℤ) • A0, s, n1, n2, d, h1⟩
  · have hds : (Aᵀ * A).det = A.det ^ 2 := by simp [det_mul, det_transpose, sq]
    refine ⟨⟨?_, hds ▸ dvd_pow_self A.det (by norm_num)⟩, hds⟩
    have hr : realify (Aᵀ * A) = (realify A)ᵀ * realify A := by ext i j; simp [realify, mul_apply]
    rw [hr]
    refine PosDef.of_dotProduct_mulVec_pos (by ext i j; simp [conjTranspose_apply, mul_apply, mul_comm]) fun x hx => ?_
    have hRx : realify A *ᵥ x ≠ 0 := fun hz => hx (eq_zero_of_mulVec_eq_zero (by rw [rdet]; exact Int.cast_ne_zero.2 hdet) hz)
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.1 hRx))

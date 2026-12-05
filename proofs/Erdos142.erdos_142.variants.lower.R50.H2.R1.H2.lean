import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R1

open Finset

private def unc {N q : ℕ} [NeZero N] (A : Finset (ZMod N)) (t : Fin q → ZMod N) : Finset (ZMod N) :=
  univ.filter fun x => ∀ i, x - t i ∉ A

private lemma pigeon {N : ℕ} [NeZero N] (A U : Finset (ZMod N)) :
    ∃ s : ZMod N, A.card * U.card ≤ N * (U.filter fun x => x - s ∈ A).card := by
  have hsum : ∑ s : ZMod N, (U.filter fun x => x - s ∈ A).card = A.card * U.card := by
    simp_rw [card_filter]
    rw [sum_comm]
    have h : ∀ x ∈ U, (∑ s : ZMod N, if x - s ∈ A then 1 else 0) = A.card := fun x _ => by
      rw [← card_filter, show (univ.filter fun s : ZMod N => x - s ∈ A) = A.image fun a => x - a by
        ext s; simp only [mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun h => ⟨x - s, h, by ring⟩, by rintro ⟨a, ha, rfl⟩; simpa using ha⟩,
        card_image_of_injective _ sub_right_injective]
    rw [sum_congr rfl h]
    simp [mul_comm]
  by_contra! h
  have h2 := sum_lt_sum_of_nonempty univ_nonempty fun s _ => h s
  rw [← mul_sum, hsum] at h2
  simp [ZMod.card] at h2

private lemma greedy {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (q : ℕ) :
    ∃ t : Fin q → ZMod N, ((unc A t).card : ℝ) ≤ N * (1 - (A.card : ℝ) / N) ^ q := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hm : (A.card : ℝ) ≤ N := by
    have h := card_le_univ A; rw [ZMod.card] at h; exact_mod_cast h
  have h0 : 0 ≤ 1 - (A.card : ℝ) / N := sub_nonneg.2 ((div_le_one hN).2 hm)
  induction q with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [pow_zero, mul_one]
    have h := card_le_univ (unc A Fin.elim0); rw [ZMod.card] at h; exact_mod_cast h
  | succ q ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := pigeon A (unc A t)
    refine ⟨Fin.cons s t, ?_⟩
    have hU : unc A (Fin.cons s t) = (unc A t).filter fun x => x - s ∉ A := by
      ext x; simp only [unc, mem_filter, mem_univ, true_and, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ]; tauto
    rw [hU]
    have hs' : (A.card : ℝ) * (unc A t).card ≤
        N * ((unc A t).filter fun x => x - s ∈ A).card := by exact_mod_cast hs
    have hsp : (((unc A t).filter fun x => x - s ∈ A).card : ℝ) +
        ((unc A t).filter fun x => x - s ∉ A).card = (unc A t).card := by
      exact_mod_cast card_filter_add_card_filter_not (s := unc A t) fun x => x - s ∈ A
    have h2 : (((unc A t).filter fun x => x - s ∉ A).card : ℝ) ≤
        (1 - (A.card : ℝ) / N) * (unc A t).card := by
      rw [← sub_nonneg, show (1 - (A.card : ℝ) / N) * (unc A t).card -
          ((unc A t).filter fun x => x - s ∉ A).card =
          ((N - A.card) * (unc A t).card -
            N * ((unc A t).filter fun x => x - s ∉ A).card) / N by field_simp]
      exact div_nonneg (by nlinarith) hN.le
    exact h2.trans ((mul_le_mul_of_nonneg_left ht h0).trans_eq (by ring))

private lemma cast_injOn (N : ℕ) : Set.InjOn (fun a : ℕ => (a : ZMod N)) (Icc 1 N : Set ℕ) := by
  intro a ha b hb hab
  have := mem_Icc.1 (mem_coe.1 ha); have := mem_Icc.1 (mem_coe.1 hb)
  have hmod := (ZMod.natCast_eq_natCast_iff a b N).1 hab
  rcases le_total a b with hle | hle
  · by_contra hne; have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hle).1 hmod); omega
  · by_contra hne; have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hle).1 hmod.symm); omega

private lemma decay_lt {N m : ℝ} (q : ℕ) (hN : 0 < N) (hm : m ≤ N) (hq : N * Real.log N < q * m) :
    N * (1 - m / N) ^ q < 1 := by
  have h0 : 0 ≤ 1 - m / N := sub_nonneg.2 ((div_le_one hN).2 hm)
  have h1 : (1 - m / N) ^ q ≤ Real.exp (q * -(m / N)) :=
    (pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) q).trans_eq (Real.exp_nat_mul _ q).symm
  have h3 : (q : ℝ) * -(m / N) < -Real.log N := by
    rw [show (q : ℝ) * -(m / N) = -(q * m / N) by ring, neg_lt_neg_iff, lt_div_iff₀ hN]; linarith
  have h6 : (1 - m / N) ^ q < N⁻¹ :=
    (h1.trans_lt (Real.exp_lt_exp.2 h3)).trans_eq (by rw [Real.exp_neg, Real.exp_log hN])
  exact (mul_lt_mul_of_pos_left h6 hN).trans_eq (mul_inv_cancel₀ hN.ne')

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1.H2 := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    Filter.eventually_ge_atTop 1] with N hL hN A hA hne
  dsimp at hL
  have : NeZero N := ⟨by omega⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set A' : Finset (ZMod N) := A.image fun a : ℕ => (a : ZMod N) with hA'
  have hcardA : A'.card = A.card := card_image_of_injOn ((cast_injOn N).mono (by exact_mod_cast hA))
  have hm1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hne.card_pos
  have hmN : (A.card : ℝ) ≤ N := by
    have h := card_le_card hA; rw [Nat.card_Icc] at h; exact_mod_cast (by omega : A.card ≤ N)
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℕ, q₀ = ⌊(N : ℝ) * Real.log N / A.card⌋₊ + 1 := ⟨_, rfl⟩
  have hx0 : 0 ≤ (N : ℝ) * Real.log N / A.card := div_nonneg (mul_nonneg hNr.le (by linarith)) (by linarith)
  have hq_lt : (N : ℝ) * Real.log N / A.card < q₀ := by rw [hq₀]; push_cast; exact Nat.lt_floor_add_one _
  have hq_le : (q₀ : ℝ) ≤ N * Real.log N / A.card + 1 := by rw [hq₀]; push_cast; linarith [Nat.floor_le hx0]
  obtain ⟨t', ht'⟩ := greedy A' q₀
  have hempty : unc A' t' = ∅ := by
    have hd := decay_lt (N := (N : ℝ)) (m := (A'.card : ℝ)) q₀ hNr (hcardA ▸ hmN)
      (by rw [hcardA]; linarith [(div_lt_iff₀ (by linarith : (0 : ℝ) < A.card)).1 hq_lt])
    have hlt : (unc A' t').card < 1 := by exact_mod_cast ht'.trans_lt hd
    exact card_eq_zero.1 (by omega)
  have key : ∀ x ∈ Icc 1 N, ∃ c : Fin q₀ × Fin 2,
      ∃ y ∈ A, x + (if c.2 = 0 then 0 else N) = y + (t' c.1).val := by
    intro x hx
    have hxu : (x : ZMod N) ∉ unc A' t' := by simp [hempty]
    simp only [unc, mem_filter, mem_univ, true_and, not_forall, not_not] at hxu
    obtain ⟨i, hi⟩ := hxu
    obtain ⟨a, ha, hax⟩ := mem_image.1 hi
    have := mem_Icc.1 hx; have := mem_Icc.1 (hA ha); have := ZMod.val_lt (t' i)
    have hmod : a + (t' i).val ≡ x [MOD N] := (ZMod.natCast_eq_natCast_iff _ _ N).1
      (by push_cast; rw [ZMod.natCast_zmod_val, hax]; ring)
    rcases Nat.lt_or_ge (a + (t' i).val) x with hlt | hge
    · exfalso; have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hlt.le).1 hmod); omega
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hge).1 hmod.symm
      have : k < 2 := by by_contra!; have := Nat.mul_le_mul_left N this; omega
      interval_cases k
      · exact ⟨(i, 0), a, ha, by simp; omega⟩
      · exact ⟨(i, 1), a, ha, by simp; omega⟩
  have : Nonempty (Fin q₀ × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
  choose! col hcol using key
  refine ⟨q₀ * 2, fun x => finProdFinEquiv (col x), ?_, fun c' =>
    ⟨if (finProdFinEquiv.symm c').2 = 0 then 0 else N, (t' (finProdFinEquiv.symm c').1).val,
      fun x hx hcx => by convert hcol x hx <;> simp [← hcx]⟩⟩
  push_cast
  have h := mul_le_mul_of_nonneg_right hq_le (by linarith : (0 : ℝ) ≤ A.card)
  have e : ((N : ℝ) * Real.log N / A.card + 1) * A.card = N * Real.log N + A.card := by field_simp
  linarith [mul_le_mul_of_nonneg_left hL hNr.le]

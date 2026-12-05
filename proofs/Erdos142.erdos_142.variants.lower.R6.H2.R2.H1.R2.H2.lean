import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R2
import Mathlib

/-! Greedy translate cover for Erdos142.erdos_142.variants.lower.R6.H2.R2.H1.R2.H2. -/

open Real Finset

private lemma greedy_translate_cover_r6 {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hAN : A ⊆ Finset.Icc 1 N) (hAne : A.Nonempty) :
    ∀ k : ℕ, ∀ U : Finset ℕ, U.card = k → U ⊆ Finset.Icc 1 N → U.Nonempty →
      ∃ T : Finset ℤ,
        (∀ x ∈ U, ∃ t ∈ T, ∃ y ∈ A, (x : ℤ) + t = y) ∧
        1 ≤ T.card ∧
        (1 : ℝ) ≤ (U.card : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (T.card - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U hk hUN hUne
    let S : Finset ℤ := Finset.Ico (1 - (N : ℤ)) (N : ℤ)
    let cov : ℤ → Finset ℕ := fun t => U.filter (fun x => ∃ y ∈ A, (x : ℤ) + t = y)
    have h0S : (0 : ℤ) ∈ S := by
      simp only [S, Finset.mem_Ico]
      omega
    have hsum : ∑ t ∈ S, (cov t).card = U.card * A.card := by
      have hcard : (U ×ˢ A).card = U.card * A.card := Finset.card_product U A
      rw [← hcard]
      let f : ℕ × ℕ → ℤ := fun p => (p.2 : ℤ) - p.1
      have hmaps : ∀ p ∈ U ×ˢ A, f p ∈ S := by
        intro p hp
        simp only [Finset.mem_product] at hp
        have hx := Finset.mem_Icc.mp (hUN hp.1)
        have hy := Finset.mem_Icc.mp (hAN hp.2)
        simp only [S, Finset.mem_Ico, f]
        omega
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun t _ => Eq.symm ?_
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, f] at hp
        simp only [cov, Finset.mem_filter]
        exact ⟨hp.1.1, p.2, hp.1.2, by omega⟩
      · intro p hp q hq hpq
        simp only [Finset.mem_filter, Finset.mem_product, f] at hp hq
        ext
        · exact hpq
        · omega
      · intro x hx
        simp only [cov, Finset.mem_filter] at hx
        rcases hx with ⟨hxU, y, hyA, hxy⟩
        exact ⟨(x, y), by simp only [Finset.mem_filter, Finset.mem_product, f]; exact ⟨⟨hxU, hyA⟩, by omega⟩, rfl⟩
    obtain ⟨t, _, htmax⟩ := Finset.exists_max_image S (fun t => (cov t).card) ⟨0, h0S⟩
    have hScard : S.card ≤ 2 * N := by
      have hco : S.card = ((N : ℤ) - (1 - (N : ℤ))).toNat := by simp [S, Int.card_Ico]
      omega
    have hcov_bound : U.card * A.card ≤ 2 * N * (cov t).card := by
      calc U.card * A.card = ∑ s ∈ S, (cov s).card := hsum.symm
        _ ≤ ∑ _s ∈ S, (cov t).card := Finset.sum_le_sum fun s hs => htmax s hs
        _ = S.card * (cov t).card := by simp
        _ ≤ 2 * N * (cov t).card := Nat.mul_le_mul_right _ hScard
    have hcov_pos : 0 < (cov t).card := by
      have hpos : 0 < U.card * A.card := Nat.mul_pos hUne.card_pos hAne.card_pos
      nlinarith
    let U' := U \ cov t
    have hcov_sub : cov t ⊆ U := Finset.filter_subset _ U
    have hU'card : U'.card = U.card - (cov t).card := by
      simpa [U'] using Finset.card_sdiff_of_subset hcov_sub
    have hcov_le : (cov t).card ≤ U.card := Finset.card_le_card hcov_sub
    have hr_nonneg : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
      have hAN_le : A.card ≤ N := by
        have h1 : A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hAN
        simp only [Nat.card_Icc] at h1
        omega
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      rw [sub_nonneg, div_le_one (by positivity)]
      have : (A.card : ℝ) ≤ N := by exact_mod_cast hAN_le
      linarith
    have hr_le1 : 1 - (A.card : ℝ) / (2 * (N : ℝ)) ≤ 1 := by
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      rw [sub_le_self_iff]
      positivity
    by_cases hU'empty : U' = ∅
    · refine ⟨{t}, ?_, by simp, ?_⟩
      · intro x hxU
        have hx : x ∈ cov t := by
          by_contra hxnot
          have hxU' : x ∈ U' := Finset.mem_sdiff.mpr ⟨hxU, hxnot⟩
          rw [hU'empty] at hxU'
          simp at hxU'
        simp only [cov, Finset.mem_filter] at hx
        rcases hx.2 with ⟨y, hyA, hxy⟩
        exact ⟨t, Finset.mem_singleton_self t, y, hyA, hxy⟩
      · simp only [Finset.card_singleton, Nat.sub_self, pow_zero, mul_one]
        exact_mod_cast hUne.card_pos
    · have hU'ne : U'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU'empty
      have hU'lt : U'.card < k := by omega
      have hU'sub : U' ⊆ Finset.Icc 1 N := Finset.sdiff_subset.trans hUN
      obtain ⟨T', hT'cov, hT'card, hT'inv⟩ := ih U'.card hU'lt U' rfl hU'sub hU'ne
      refine ⟨insert t T', ?_, ?_, ?_⟩
      · intro x hxU
        by_cases hx : x ∈ cov t
        · simp only [cov, Finset.mem_filter] at hx
          rcases hx.2 with ⟨y, hyA, hxy⟩
          exact ⟨t, Finset.mem_insert_self t T', y, hyA, hxy⟩
        · have hxU' : x ∈ U' := Finset.mem_sdiff.mpr ⟨hxU, hx⟩
          obtain ⟨t', ht', y, hyA, hxy⟩ := hT'cov x hxU'
          exact ⟨t', Finset.mem_insert_of_mem ht', y, hyA, hxy⟩
      · exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨t, Finset.mem_insert_self t T'⟩)
      · have hU'real : (U'.card : ℝ) ≤ (U.card : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := by
          have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
          have hsub : (U'.card : ℝ) = (U.card : ℝ) - (cov t).card := by
            have : (U'.card : ℝ) + (cov t).card = U.card := by
              rw [hU'card]
              exact_mod_cast Nat.sub_add_cancel hcov_le
            linarith
          have hmul : (2 * (N : ℝ)) * (U'.card : ℝ) = (2 * (N : ℝ)) * (U.card : ℝ) - 2 * (N : ℝ) * (cov t).card := by
            rw [hsub]
            ring
          have hcov_r : (U.card : ℝ) * A.card ≤ 2 * (N : ℝ) * (cov t).card := by exact_mod_cast hcov_bound
          have h2N : (2 * (N : ℝ)) * (U'.card : ℝ) ≤ (2 * (N : ℝ)) * (U.card : ℝ) - (U.card : ℝ) * A.card := by
            linarith
          have hrhs : (2 * (N : ℝ)) * ((U.card : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ)))) =
              (2 * (N : ℝ)) * (U.card : ℝ) - (U.card : ℝ) * (A.card : ℝ) := by
            field_simp
          nlinarith
        have hcard_le : (insert t T').card - 1 ≤ T'.card := by
          have := Finset.card_insert_le t T'
          omega
        have hpow_le : (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ T'.card ≤
            (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ ((insert t T').card - 1) :=
          pow_le_pow_of_le_one hr_nonneg hr_le1 hcard_le
        calc (1 : ℝ) ≤ (U'.card : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (T'.card - 1) := hT'inv
          _ ≤ ((U.card : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ)))) *
              (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (T'.card - 1) := by
            exact mul_le_mul_of_nonneg_right hU'real (pow_nonneg hr_nonneg _)
          _ = (U.card : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ T'.card := by
            rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hT'card]
          _ ≤ (U.card : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ ((insert t T').card - 1) := by
            exact mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R2.H2 := by
  classical
  intro N A hN hAN hApos
  have hAne : A.Nonempty := Finset.card_pos.mp hApos
  have hIcc_ne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨T, hTcov, hTcard, hTinv⟩ :=
    greedy_translate_cover_r6 hN hAN hAne (Finset.Icc 1 N).card (Finset.Icc 1 N) rfl Subset.rfl hIcc_ne
  have hIcc_card : (Finset.Icc 1 N).card = N := by simp
  rw [hIcc_card] at hTinv
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hAposR : (0 : ℝ) < A.card := by exact_mod_cast hApos
  have hAN_le : A.card ≤ N := by
    have h1 := Finset.card_le_card hAN
    simp only [Nat.card_Icc] at h1
    omega
  have hr_nonneg : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    have : (A.card : ℝ) ≤ N := by exact_mod_cast hAN_le
    linarith
  have hexp_le : 1 - (A.card : ℝ) / (2 * (N : ℝ)) ≤ Real.exp (-(A.card : ℝ) / (2 * (N : ℝ))) := by
    have h := Real.add_one_le_exp (-(A.card : ℝ) / (2 * (N : ℝ)))
    rw [neg_div] at h ⊢
    linarith
  have hpow_exp : (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (T.card - 1) ≤
      Real.exp (-((T.card - 1 : ℕ) : ℝ) * (A.card : ℝ) / (2 * (N : ℝ))) := by
    calc (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (T.card - 1)
        ≤ (Real.exp (-(A.card : ℝ) / (2 * (N : ℝ)))) ^ (T.card - 1) :=
          pow_le_pow_left₀ hr_nonneg hexp_le _
      _ = Real.exp (((T.card - 1 : ℕ) : ℝ) * (-(A.card : ℝ) / (2 * (N : ℝ)))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (-((T.card - 1 : ℕ) : ℝ) * (A.card : ℝ) / (2 * (N : ℝ))) := by
          exact congrArg Real.exp (by ring)
  have h1_le : (1 : ℝ) ≤ (N : ℝ) * Real.exp (-((T.card - 1 : ℕ) : ℝ) * (A.card : ℝ) / (2 * (N : ℝ))) :=
    hTinv.trans (mul_le_mul_of_nonneg_left hpow_exp (Nat.cast_nonneg _))
  have hlog : ((T.card - 1 : ℕ) : ℝ) * (A.card : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) := by
    have hexp_mul : Real.exp (((T.card - 1 : ℕ) : ℝ) * (A.card : ℝ) / (2 * (N : ℝ))) ≤ N := by
      let e := Real.exp (((T.card - 1 : ℕ) : ℝ) * (A.card : ℝ) / (2 * (N : ℝ)))
      have he_pos : 0 < e := Real.exp_pos _
      have heq : Real.exp (-((T.card - 1 : ℕ) : ℝ) * (A.card : ℝ) / (2 * (N : ℝ))) = e⁻¹ := by
        dsimp only [e]
        rw [← Real.exp_neg]
        exact congrArg Real.exp (by ring)
      rw [heq] at h1_le
      have hmul := mul_le_mul_of_nonneg_right h1_le he_pos.le
      simpa [mul_assoc, inv_mul_cancel₀ he_pos.ne'] using hmul
    have hlog1 : ((T.card - 1 : ℕ) : ℝ) * (A.card : ℝ) / (2 * (N : ℝ)) ≤ Real.log (N : ℝ) := by
      calc ((T.card - 1 : ℕ) : ℝ) * (A.card : ℝ) / (2 * (N : ℝ))
          = Real.log (Real.exp (((T.card - 1 : ℕ) : ℝ) * (A.card : ℝ) / (2 * (N : ℝ)))) :=
            (Real.log_exp _).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_mul
    have hmul_log := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))).mp hlog1
    linarith
  have hA_le : (A.card : ℝ) ≤ N := by exact_mod_cast hAN_le
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hTcard_eq : (T.card : ℝ) = ((T.card - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hTcard).symm
  have hTmul : (T.card : ℝ) * (A.card : ℝ) ≤ 2 * (N : ℝ) * (2 * (1 + Real.log (N : ℝ))) := by
    rw [hTcard_eq, add_mul, one_mul]
    nlinarith
  have hTdiv : (T.card : ℝ) ≤ (2 * (N : ℝ) / (A.card : ℝ)) * (2 * (1 + Real.log (N : ℝ))) := by
    have h1 : (T.card : ℝ) ≤ (2 * (N : ℝ) * (2 * (1 + Real.log (N : ℝ)))) / (A.card : ℝ) :=
      (le_div_iff₀ hAposR).mpr hTmul
    linarith [mul_div_right_comm (2 * (N : ℝ)) (2 * (1 + Real.log (N : ℝ))) (A.card : ℝ)]
  let r := T.card
  let e : T ≃ Fin r := T.equivFin
  let t : Fin r → ℤ := fun i => (e.symm i).val
  let f : ℕ → Fin r := fun x =>
    if hx : ∃ u ∈ T, ∃ s ∈ A, (x : ℤ) + u = s then
      e ⟨Classical.choose hx, (Classical.choose_spec hx).1⟩
    else
      ⟨0, hTcard⟩
  refine ⟨r, f, t, hTdiv, ?_⟩
  intro x hxIcc
  have hx : ∃ u ∈ T, ∃ s ∈ A, (x : ℤ) + u = s := hTcov x hxIcc
  have hfx : f x = e ⟨Classical.choose hx, (Classical.choose_spec hx).1⟩ := dif_pos hx
  have htfx : t (f x) = Classical.choose hx := by
    dsimp only [t]
    rw [hfx, Equiv.symm_apply_apply]
  rcases (Classical.choose_spec hx).2 with ⟨s, hsA, hxs⟩
  exact ⟨s, hsA, by rw [htfx]; exact hxs.symm⟩

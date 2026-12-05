import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R2

namespace OMA.P_Erdos142_erdos_142_variants_lower_R41_H2_R2_H1

open Filter Real
open scoped Pointwise

private lemma sum_succ_ge_sq_div_two (A : Finset ℕ) :
    A.card ^ 2 ≤ 2 * ∑ a ∈ A, (a + 1) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hne : A.Nonempty
    · set m := A.max' hne
      have hm : m ∈ A := Finset.max'_mem A hne
      set A' := A.erase m
      have hss : A' ⊂ A := Finset.erase_ssubset hm
      have hih := ih A' hss
      have hcard : A.card = A'.card + 1 := (Finset.card_erase_add_one hm).symm
      have hsum : ∑ a ∈ A, (a + 1) = (∑ a ∈ A', (a + 1)) + (m + 1) := by
        rw [← Finset.add_sum_erase A (fun a => a + 1) hm, add_comm]
      have hm_ge : A'.card ≤ m := by
        have hsub : A' ⊆ Finset.range m := by
          intro x hx
          have hxA := Finset.mem_of_mem_erase hx
          have hxne := Finset.ne_of_mem_erase hx
          have hxle := Finset.le_max' A x hxA
          exact Finset.mem_range.mpr (by omega)
        simpa using Finset.card_le_card hsub
      rw [hcard, hsum]
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

private lemma greedy_distinct_sums {k : ℕ} (C S : Finset ℕ) (hC : C.card = k)
    (hS : k ^ 3 ≤ S.card) :
    ∀ r ≤ k, ∃ B : Finset ℕ, B ⊆ S ∧ B.card = r ∧ (B + C).card = r * k := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ r ih =>
    intro hr
    obtain ⟨B, hBS, hBcard, hBCcard⟩ := ih (by omega)
    let bad : Finset ℕ := (B ×ˢ C ×ˢ C).image (fun t => t.1 + t.2.1 - t.2.2)
    have hbad_card : bad.card ≤ r * k * k := by
      calc bad.card ≤ (B ×ˢ C ×ˢ C).card := Finset.card_image_le
        _ = B.card * (C.card * C.card) := by simp [Finset.card_product]
        _ = r * k * k := by rw [hBcard, hC]; ring
    have hlt : bad.card < S.card := by
      have : r * k * k < k ^ 3 := by
        have h1 : r + 1 ≤ k := hr
        nlinarith [show 0 < k * k by nlinarith]
      omega
    obtain ⟨b, hbS, hbbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hb_not_B : b ∉ B := by
      intro hbB
      have hCk : 0 < C.card := by omega
      obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hCk
      apply hbbad
      refine Finset.mem_image.mpr ⟨(b, c0, c0), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hbB, Finset.mem_product.mpr ⟨hc0, hc0⟩⟩
      · dsimp only; omega
    have hdisj : Disjoint (C.image (b + ·)) (B + C) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨b', hb'B, c', hc'C, hsum⟩ := Finset.mem_add.mp hx2
      apply hbbad
      refine Finset.mem_image.mpr ⟨(b', c', c), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hb'B, Finset.mem_product.mpr ⟨hc'C, hcC⟩⟩
      · dsimp only; omega
    refine ⟨insert b B, Finset.insert_subset hbS hBS, by rw [Finset.card_insert_of_notMem hb_not_B, hBcard], ?_⟩
    have hadd : insert b B + C = C.image (b + ·) ∪ (B + C) := by
      ext x
      simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨a, (rfl | haB), c, hcC, rfl⟩
        · left; exact ⟨c, hcC, rfl⟩
        · right; exact ⟨a, haB, c, hcC, rfl⟩
      · rintro (⟨c, hcC, rfl⟩ | ⟨a, haB, c, hcC, rfl⟩)
        · exact ⟨b, Or.inl rfl, c, hcC, rfl⟩
        · exact ⟨a, Or.inr haB, c, hcC, rfl⟩
    rw [hadd, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h), hC, hBCcard]
    ring

private lemma choose_ge_pow_sub (x k : ℕ) :
    (x - k) ^ k ≤ k.factorial * x.choose k := by
  have h1 : (x - k) ^ k ≤ x.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    calc (x - k) ^ k = ∏ _i ∈ Finset.range k, (x - k) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range k, (x - i) := by
        apply Finset.prod_le_prod'
        intro i hi
        have := Finset.mem_range.mp hi
        omega
  have h2 : x.descFactorial k = k.factorial * x.choose k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  omega

private lemma pow_le_mul_choose_add (x k : ℕ) :
    (x : ℝ) ^ k ≤ (2 : ℝ) ^ k * ((k.factorial : ℝ) * (x.choose k : ℝ) + (k : ℝ) ^ k) := by
  have hx : (x : ℝ) ≤ ((x - k : ℕ) : ℝ) + (k : ℝ) := by
    have : x ≤ (x - k) + k := by omega
    exact_mod_cast this
  have hpow : (x : ℝ) ^ k ≤ (2 : ℝ) ^ k * (((x - k : ℕ) : ℝ) ^ k + (k : ℝ) ^ k) := by
    have hmax : ((x - k : ℕ) : ℝ) + (k : ℝ) ≤ 2 * max (((x - k : ℕ) : ℝ)) (k : ℝ) := by
      have h1 := le_max_left (((x - k : ℕ) : ℝ)) (k : ℝ)
      have h2 := le_max_right (((x - k : ℕ) : ℝ)) (k : ℝ)
      linarith
    calc (x : ℝ) ^ k ≤ (2 * max (((x - k : ℕ) : ℝ)) (k : ℝ)) ^ k :=
          pow_le_pow_left₀ (by positivity) (hx.trans hmax) k
      _ = (2 : ℝ) ^ k * (max (((x - k : ℕ) : ℝ)) (k : ℝ)) ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * (((x - k : ℕ) : ℝ) ^ k + (k : ℝ) ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases le_total (((x - k : ℕ) : ℝ)) (k : ℝ) with h | h
          · rw [max_eq_right h]; linarith [show (0 : ℝ) ≤ ((x - k : ℕ) : ℝ) ^ k by positivity]
          · rw [max_eq_left h]; linarith [show (0 : ℝ) ≤ (k : ℝ) ^ k by positivity]
  have hch : (((x - k : ℕ) : ℝ) ^ k) ≤ (k.factorial : ℝ) * (x.choose k : ℝ) := by
    exact_mod_cast choose_ge_pow_sub x k
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]

theorem solution_aux : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2.H1 := by
  intro k hk p hp
  -- Eventually N / (log N)^(2*p*k) is huge
  have hlog_pow : Tendsto (fun N : ℕ => (N : ℝ) / log (N : ℝ) ^ (2 * p * k)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => log x ^ (2 * p * k) / x) atTop (nhds 0) := by
      simpa using isLittleO_log_rpow_rpow_atTop (2 * p * k) (show (0 : ℝ) < 1 by norm_num) |>.tendsto_div_nhds_zero
    have h2 : Tendsto (fun N : ℕ => log (N : ℝ) ^ (2 * p * k) / (N : ℝ)) atTop (nhds 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    have hpos : ∀ᶠ N : ℕ in atTop, 0 < log (N : ℝ) ^ (2 * p * k) / (N : ℝ) := by
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
      have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
      exact div_pos (rpow_pos_of_pos (log_pos hN1) _) (by positivity)
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 hpos)
    refine hinv.congr (fun N => ?_)
    simp only [Pi.inv_apply, inv_div]
  let hbound_const : ℝ := (2 : ℝ) ^ (4 * k) * ((k : ℝ) ^ k + (k : ℝ) ^ 3)
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    hlog_pow.eventually (eventually_gt_atTop hbound_const)] with N hN hNbig
  intro A hA hAcard
  set U := Finset.range (N + 1)
  let D : ℕ → Finset ℕ := fun b => U.filter (fun c => b + c ∈ A)
  -- Sum of |D(b)| over b ∈ U equals ∑_{a ∈ A} (a + 1) ≥ |A|^2 / 2
  have hsum_D : (A.card : ℝ) ^ 2 / 2 ≤ ∑ b ∈ U, ((D b).card : ℝ) := by
    have hnat : ∑ a ∈ A, (a + 1) ≤ ∑ b ∈ U, (D b).card := by
      calc ∑ a ∈ A, (a + 1)
          = ∑ a ∈ A, (Finset.range (a + 1)).card := by simp
        _ = ∑ a ∈ A, (U.filter (fun b => b ≤ a)).card := by
            apply Finset.sum_congr rfl
            intro a ha
            congr 1
            ext b
            have haN := (Finset.mem_Icc.mp (hA ha)).2
            simp only [U, Finset.mem_range, Finset.mem_filter]
            omega
        _ ≤ ∑ a ∈ A, ((U ×ˢ U).filter (fun bc => bc.1 + bc.2 = a)).card := by
            apply Finset.sum_le_sum
            intro a ha
            have haN := (Finset.mem_Icc.mp (hA ha)).2
            refine Finset.card_le_card_of_injOn (fun b => (b, a - b)) ?_ ?_
            · intro b hb
              have hbu := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
              have hba := (Finset.mem_filter.mp hb).2
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩,
                 by dsimp only; omega⟩
            · intro b1 _ b2 _ h
              exact congr_arg Prod.fst h
        _ = ((U ×ˢ U).filter (fun bc => bc.1 + bc.2 ∈ A)).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext bc
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun ⟨a, ha, hbc, heq⟩ => ⟨hbc, heq ▸ ha⟩,
                     fun ⟨hbc, hmem⟩ => ⟨bc.1 + bc.2, hmem, hbc, rfl⟩⟩
            · intro a1 _ a2 _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_filter]
              intro _ _ h1 h2; exact hne (h1.symm.trans h2)
        _ = ∑ b ∈ U, (D b).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.card_filter]
    have hsq := sum_succ_ge_sq_div_two A
    have hR : (A.card : ℝ) ^ 2 ≤ 2 * (∑ b ∈ U, ((D b).card : ℝ)) := by
      have : A.card ^ 2 ≤ 2 * ∑ b ∈ U, (D b).card := hsq.trans (Nat.mul_le_mul_left 2 hnat)
      exact_mod_cast this
    linarith
  -- Double count pairs (b, C) with b ∈ U, C ∈ powersetCard k (D b)
  let T : Finset (Finset ℕ) := U.powersetCard k
  have hdouble :
      ∑ C ∈ T, (U.filter (fun b => C ⊆ D b)).card =
      ∑ b ∈ U, (D b).card.choose k := by
    have h1 : ∑ C ∈ T, (U.filter (fun b => C ⊆ D b)).card =
        ∑ C ∈ T, ∑ b ∈ U, if C ⊆ D b then 1 else 0 := by
      apply Finset.sum_congr rfl; intro C _; rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.card_filter, ← Finset.card_powersetCard]
    congr 1
    ext C
    simp only [T, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, hCk⟩, hCD⟩ => ⟨hCD, hCk⟩,
           fun ⟨hCD, hCk⟩ => ⟨⟨hCD.trans (Finset.filter_subset _ _), hCk⟩, hCD⟩⟩
  -- Prove there exists C ∈ T with (U.filter (fun b => C ⊆ D b)).card ≥ k^3
  have hexC : ∃ C ∈ T, k ^ 3 ≤ (U.filter (fun b => C ⊆ D b)).card := by
    by_contra hall
    push Not at hall
    have hupper_nat : ∑ b ∈ U, (D b).card.choose k ≤ T.card * (k ^ 3) := by
      rw [← hdouble]
      calc ∑ C ∈ T, (U.filter (fun b => C ⊆ D b)).card
          ≤ ∑ _C ∈ T, k ^ 3 := Finset.sum_le_sum (fun C hC => le_of_lt (hall C hC))
        _ = T.card * k ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
    have hT_card : (k.factorial : ℝ) * (T.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ k := by
      have hnat : k.factorial * T.card ≤ (N + 1) ^ k := by
        rw [Finset.card_powersetCard, Finset.card_range, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow (N + 1) k
      exact_mod_cast hnat
    have hsum_pow :
        (∑ b ∈ U, ((D b).card : ℝ)) ^ k ≤
          ((N + 1 : ℕ) : ℝ) ^ (k - 1) * ∑ b ∈ U, ((D b).card : ℝ) ^ k := by
      have hk1 : 1 ≤ k := by omega
      have hcardU : (U.card : ℝ) = ((N + 1 : ℕ) : ℝ) := by simp [U]
      have hUpos : (0 : ℝ) < (U.card : ℝ) := by rw [hcardU]; positivity
      have hconv := (convexOn_pow k).map_sum_le (t := U)
        (w := fun _ => (1 : ℝ) / (U.card : ℝ))
        (p := fun b => ((D b).card : ℝ))
        (fun _ _ => by positivity)
        (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hUpos])
        (fun b _ => Set.mem_Ici.mpr (Nat.cast_nonneg _))
      simp only [smul_eq_mul] at hconv
      rw [← Finset.mul_sum, ← Finset.mul_sum, one_div, mul_pow, inv_pow] at hconv
      have hconv' : (∑ b ∈ U, ((D b).card : ℝ)) ^ k / (U.card : ℝ) ^ k ≤
          (∑ b ∈ U, ((D b).card : ℝ) ^ k) / (U.card : ℝ) := by
        simpa [div_eq_inv_mul] using hconv
      rw [div_le_iff₀ (pow_pos hUpos k)] at hconv'
      have hmul : (U.card : ℝ) ^ k / (U.card : ℝ) = (U.card : ℝ) ^ (k - 1) := by
        rw [div_eq_iff (ne_of_gt hUpos), ← pow_succ, Nat.sub_add_cancel hk1]
      calc (∑ b ∈ U, ((D b).card : ℝ)) ^ k
          ≤ (∑ b ∈ U, ((D b).card : ℝ) ^ k) / (U.card : ℝ) * (U.card : ℝ) ^ k := hconv'
        _ = (U.card : ℝ) ^ (k - 1) * ∑ b ∈ U, ((D b).card : ℝ) ^ k := by
            rw [div_mul_eq_mul_div, mul_comm _ ((U.card : ℝ) ^ k), mul_div_right_comm, hmul]
        _ = ((N + 1 : ℕ) : ℝ) ^ (k - 1) * ∑ b ∈ U, ((D b).card : ℝ) ^ k := by rw [hcardU]
    have hsum_x_le :
        ∑ b ∈ U, ((D b).card : ℝ) ^ k ≤
          (2 : ℝ) ^ k * ((k.factorial : ℝ) * (∑ b ∈ U, ((D b).card.choose k : ℝ)) +
            ((N + 1 : ℕ) : ℝ) * (k : ℝ) ^ k) := by
      calc ∑ b ∈ U, ((D b).card : ℝ) ^ k
          ≤ ∑ b ∈ U, (2 : ℝ) ^ k * ((k.factorial : ℝ) * ((D b).card.choose k : ℝ) + (k : ℝ) ^ k) :=
            Finset.sum_le_sum (fun b _ => pow_le_mul_choose_add (D b).card k)
        _ = (2 : ℝ) ^ k * ((k.factorial : ℝ) * (∑ b ∈ U, ((D b).card.choose k : ℝ)) +
              ((N + 1 : ℕ) : ℝ) * (k : ℝ) ^ k) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
    have hsum_ch_le :
        (k.factorial : ℝ) * (∑ b ∈ U, ((D b).card.choose k : ℝ)) ≤
          ((N + 1 : ℕ) : ℝ) ^ k * (k : ℝ) ^ 3 := by
      have hR : ∑ b ∈ U, ((D b).card.choose k : ℝ) ≤ (T.card : ℝ) * (k : ℝ) ^ 3 := by
        exact_mod_cast hupper_nat
      calc (k.factorial : ℝ) * (∑ b ∈ U, ((D b).card.choose k : ℝ))
          ≤ (k.factorial : ℝ) * ((T.card : ℝ) * (k : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hR (by positivity)
        _ = ((k.factorial : ℝ) * (T.card : ℝ)) * (k : ℝ) ^ 3 := by ring
        _ ≤ ((N + 1 : ℕ) : ℝ) ^ k * (k : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right hT_card (by positivity)
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have : N + 1 ≤ 2 * N := by omega
      exact_mod_cast this
    have hN1_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 1 by omega)
    have hN1_le_pow : ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ k :=
      le_self_pow₀ hN1_ge1 (by omega)
    have hRHS :
        (∑ b ∈ U, ((D b).card : ℝ)) ^ k ≤
          (2 : ℝ) ^ k * ((N + 1 : ℕ) : ℝ) ^ (2 * k - 1) * ((k : ℝ) ^ 3 + (k : ℝ) ^ k) := by
      have hpow_comb : ((N + 1 : ℕ) : ℝ) ^ (k - 1) * ((N + 1 : ℕ) : ℝ) ^ k =
          ((N + 1 : ℕ) : ℝ) ^ (2 * k - 1) := by
        rw [← pow_add]; congr 1; omega
      calc (∑ b ∈ U, ((D b).card : ℝ)) ^ k
          ≤ ((N + 1 : ℕ) : ℝ) ^ (k - 1) *
              ((2 : ℝ) ^ k * (((N + 1 : ℕ) : ℝ) ^ k * (k : ℝ) ^ 3 +
                ((N + 1 : ℕ) : ℝ) ^ k * (k : ℝ) ^ k)) := by
            apply hsum_pow.trans
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply hsum_x_le.trans
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h2 := mul_le_mul_of_nonneg_right hN1_le_pow (show (0 : ℝ) ≤ (k : ℝ) ^ k by positivity)
            linarith
        _ = (2 : ℝ) ^ k * (((N + 1 : ℕ) : ℝ) ^ (k - 1) * ((N + 1 : ℕ) : ℝ) ^ k) *
              ((k : ℝ) ^ 3 + (k : ℝ) ^ k) := by ring
        _ = (2 : ℝ) ^ k * ((N + 1 : ℕ) : ℝ) ^ (2 * k - 1) * ((k : ℝ) ^ 3 + (k : ℝ) ^ k) := by
            rw [hpow_comb]
    -- Lower bound on (∑ D(b))^k
    have hlog_pos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
    have hLHS :
        ((N : ℝ) ^ 2 / (2 * log (N : ℝ) ^ (2 * p))) ^ k ≤ (∑ b ∈ U, ((D b).card : ℝ)) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      have hA_sq : (N : ℝ) ^ 2 / log (N : ℝ) ^ (2 * p) ≤ (A.card : ℝ) ^ 2 := by
        have h1 : (N : ℝ) / log (N : ℝ) ^ p ≤ (A.card : ℝ) := le_of_lt hAcard
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        rw [div_pow, ← rpow_natCast (log (N : ℝ) ^ p) 2, ← rpow_mul (le_of_lt hlog_pos)] at hsq
        simpa [mul_comm, mul_assoc] using hsq
      have h2 : (N : ℝ) ^ 2 / (2 * log (N : ℝ) ^ (2 * p)) = ((N : ℝ) ^ 2 / log (N : ℝ) ^ (2 * p)) / 2 := by
        ring
      rw [h2]
      linarith
    have hchain := hLHS.trans hRHS
    -- Simplify powers of N and log N
    have hLHS_eq : ((N : ℝ) ^ 2 / (2 * log (N : ℝ) ^ (2 * p))) ^ k =
        (N : ℝ) ^ (2 * k) / ((2 : ℝ) ^ k * log (N : ℝ) ^ (2 * p * k)) := by
      rw [div_pow, ← pow_mul, mul_pow, ← rpow_natCast (log (N : ℝ) ^ (2 * p)) k,
        ← rpow_mul (le_of_lt hlog_pos)]
    have hN1_pow : ((N + 1 : ℕ) : ℝ) ^ (2 * k - 1) ≤ (2 : ℝ) ^ (2 * k - 1) * (N : ℝ) ^ (2 * k - 1) := by
      calc ((N + 1 : ℕ) : ℝ) ^ (2 * k - 1) ≤ (2 * (N : ℝ)) ^ (2 * k - 1) :=
            pow_le_pow_left₀ (by positivity) hN1_le _
        _ = (2 : ℝ) ^ (2 * k - 1) * (N : ℝ) ^ (2 * k - 1) := mul_pow _ _ _
    rw [hLHS_eq] at hchain
    have hchain2 :
        (N : ℝ) ^ (2 * k) / ((2 : ℝ) ^ k * log (N : ℝ) ^ (2 * p * k)) ≤
          (2 : ℝ) ^ k * ((2 : ℝ) ^ (2 * k - 1) * (N : ℝ) ^ (2 * k - 1)) *
            ((k : ℝ) ^ 3 + (k : ℝ) ^ k) := by
      apply hchain.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hN1_pow (by positivity)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hdenom_pos : (0 : ℝ) < (2 : ℝ) ^ k * log (N : ℝ) ^ (2 * p * k) :=
      mul_pos (by positivity) (rpow_pos_of_pos hlog_pos _)
    have hNsplit : (N : ℝ) ^ (2 * k) = (N : ℝ) ^ (2 * k - 1) * (N : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hNsplit, div_le_iff₀ hdenom_pos] at hchain2
    have hpow2 : (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k - 1) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (4 * k) := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ (2 * k - 1) := by positivity
    have hcancel : (N : ℝ) ≤ hbound_const * log (N : ℝ) ^ (2 * p * k) := by
      apply le_of_mul_le_mul_left _ hNpow_pos
      calc (N : ℝ) ^ (2 * k - 1) * (N : ℝ)
          ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (2 * k - 1) * (N : ℝ) ^ (2 * k - 1)) *
              ((k : ℝ) ^ 3 + (k : ℝ) ^ k) * ((2 : ℝ) ^ k * log (N : ℝ) ^ (2 * p * k)) := hchain2
        _ = (N : ℝ) ^ (2 * k - 1) *
              (((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k - 1) * (2 : ℝ) ^ k) *
                ((k : ℝ) ^ k + (k : ℝ) ^ 3) * log (N : ℝ) ^ (2 * p * k)) := by ring
        _ ≤ (N : ℝ) ^ (2 * k - 1) * (hbound_const * log (N : ℝ) ^ (2 * p * k)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hNpow_pos)
              apply mul_le_mul_of_nonneg_right _ (le_of_lt (rpow_pos_of_pos hlog_pos _))
              exact mul_le_mul_of_nonneg_right hpow2 (by positivity)
    have hcontr : (N : ℝ) / log (N : ℝ) ^ (2 * p * k) ≤ hbound_const :=
      (div_le_iff₀ (rpow_pos_of_pos hlog_pos _)).mpr hcancel
    linarith
  obtain ⟨C, hCT, hS⟩ := hexC
  have hCcard : C.card = k := (Finset.mem_powersetCard.mp hCT).2
  set S := U.filter (fun b => C ⊆ D b)
  obtain ⟨B, hBS, hBcard, hBCcard⟩ := greedy_distinct_sums C S hCcard hS k (le_refl k)
  refine ⟨B, C, hBcard, hCcard, hBCcard, ?_⟩
  intro x hx
  obtain ⟨b, hbB, c, hcC, rfl⟩ := Finset.mem_add.mp hx
  have hCD : C ⊆ D b := (Finset.mem_filter.mp (hBS hbB)).2
  exact (Finset.mem_filter.mp (hCD hcC)).2


end OMA.P_Erdos142_erdos_142_variants_lower_R41_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2.H1 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R41_H2_R2_H1.solution_aux

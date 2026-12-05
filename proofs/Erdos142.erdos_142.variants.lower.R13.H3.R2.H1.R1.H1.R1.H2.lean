import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1_H1_R1

/-!
Proof of `Erdos142.erdos_142.variants.lower.R13.H3.R2.H1.R1.H1.R1.H2`:
Greedy covering of `[0, 2^j)` by `(j + 1)^3` translates of a dense subset
`S ⊆ [2^j, 2^(j + 1))` with `|S| > 2 * 2^j / (j + 1)^2`.
-/

private lemma exists_good_shift (j : ℕ) (S U : Finset ℕ)
    (hS : S ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)))
    (hU : U ⊆ Finset.range (2 ^ j))
    (hcard : 2 * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2 < (S.card : ℝ)) :
    ∃ t : ℕ,
      ((U.filter (fun x => x + t ∉ S)).card : ℝ) ≤
        (U.card : ℝ) * (1 - 1 / ((j : ℝ) + 1) ^ 2) := by
  let M : ℕ := 2 ^ (j + 1)
  have hM_pos : 0 < M := by positivity
  have hsum_ge : U.card * S.card ≤ ∑ t ∈ Finset.range M, (U.filter (fun x => x + t ∈ S)).card := by
    have hswap :
        ∑ t ∈ Finset.range M, (U.filter (fun x => x + t ∈ S)).card =
          ∑ x ∈ U, ((Finset.range M).filter (fun t => x + t ∈ S)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc
      U.card * S.card = ∑ _x ∈ U, S.card := by simp
      _ ≤ ∑ x ∈ U, ((Finset.range M).filter (fun t => x + t ∈ S)).card := by
        apply Finset.sum_le_sum
        intro x hx
        have hx_lt : x < 2 ^ j := Finset.mem_range.mp (hU hx)
        have hinj : Set.InjOn (fun y : ℕ => y - x) (S : Set ℕ) := by
          intro y₁ hy₁ y₂ hy₂ heq
          dsimp only at heq
          have h1 : 2 ^ j ≤ y₁ := (Finset.mem_Ico.mp (hS hy₁)).1
          have h2 : 2 ^ j ≤ y₂ := (Finset.mem_Ico.mp (hS hy₂)).1
          omega
        have himg : S.image (fun y => y - x) ⊆ (Finset.range M).filter (fun t => x + t ∈ S) := by
          intro t ht
          obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp ht
          have hy := Finset.mem_Ico.mp (hS hyS)
          simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨by dsimp [M]; omega, ?_⟩
          have heq : x + (y - x) = y := by omega
          rwa [heq]
        calc
          S.card = (S.image (fun y => y - x)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.range M).filter (fun t => x + t ∈ S)).card := Finset.card_le_card himg
  have hex : ∃ t ∈ Finset.range M, U.card * S.card ≤ M * (U.filter (fun x => x + t ∈ S)).card := by
    by_contra hall
    push Not at hall
    have hlt :
        ∑ t ∈ Finset.range M, M * (U.filter (fun x => x + t ∈ S)).card <
          ∑ _t ∈ Finset.range M, U.card * S.card := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨0, Finset.mem_range.mpr hM_pos⟩
      · intro t ht
        exact hall t ht
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
    have hle : M * (U.card * S.card) ≤ M * ∑ t ∈ Finset.range M, (U.filter (fun x => x + t ∈ S)).card :=
      Nat.mul_le_mul_left M hsum_ge
    omega
  obtain ⟨t, -, ht⟩ := hex
  refine ⟨t, ?_⟩
  have hpart : (U.filter (fun x => x + t ∈ S)).card + (U.filter (fun x => x + t ∉ S)).card = U.card :=
    Finset.card_filter_add_card_filter_not _
  have hpartR :
      ((U.filter (fun x => x + t ∈ S)).card : ℝ) + ((U.filter (fun x => x + t ∉ S)).card : ℝ) =
        (U.card : ℝ) := by
    exact_mod_cast hpart
  have htR : (U.card : ℝ) * (S.card : ℝ) ≤ (M : ℝ) * ((U.filter (fun x => x + t ∈ S)).card : ℝ) := by
    exact_mod_cast ht
  have hM_eq : (M : ℝ) = 2 * (2 : ℝ) ^ j := by
    dsimp [M]
    push_cast
    rw [pow_succ, mul_comm]
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hhit : (U.card : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ ((U.filter (fun x => x + t ∈ S)).card : ℝ) := by
    have h1 : (M : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ (S.card : ℝ) := by
      rw [hM_eq]
      exact hcard.le
    have h2 : (M : ℝ) * ((U.card : ℝ) / ((j : ℝ) + 1) ^ 2) ≤ (U.card : ℝ) * (S.card : ℝ) := by
      calc
        (M : ℝ) * ((U.card : ℝ) / ((j : ℝ) + 1) ^ 2)
            = (U.card : ℝ) * ((M : ℝ) / ((j : ℝ) + 1) ^ 2) := by ring
        _ ≤ (U.card : ℝ) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h3 : (M : ℝ) * ((U.card : ℝ) / ((j : ℝ) + 1) ^ 2) ≤
        (M : ℝ) * ((U.filter (fun x => x + t ∈ S)).card : ℝ) := h2.trans htR
    exact le_of_mul_le_mul_left h3 hM_rpos
  have hring : (U.card : ℝ) * (1 - 1 / ((j : ℝ) + 1) ^ 2) =
      (U.card : ℝ) - (U.card : ℝ) / ((j : ℝ) + 1) ^ 2 := by ring
  linarith

private lemma greedy_cover_step (j : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)))
    (hcard : 2 * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2 < (S.card : ℝ)) :
    ∀ k : ℕ, ∃ ts : Fin k → ℕ,
      (((Finset.range (2 ^ j)).filter (fun x => ∀ i : Fin k, x + ts i ∉ S)).card : ℝ) ≤
        (2 : ℝ) ^ j * (1 - 1 / ((j : ℝ) + 1) ^ 2) ^ k := by
  intro k
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨ts, hts⟩ := ih
    let U := (Finset.range (2 ^ j)).filter (fun x => ∀ i : Fin m, x + ts i ∉ S)
    have hU : U ⊆ Finset.range (2 ^ j) := Finset.filter_subset _ _
    obtain ⟨tnew, htnew⟩ := exists_good_shift j S U hS hU hcard
    refine ⟨Fin.snoc (α := fun _ => ℕ) ts tnew, ?_⟩
    have hfilt :
        (Finset.range (2 ^ j)).filter (fun x => ∀ i : Fin (m + 1), x + Fin.snoc (α := fun _ => ℕ) ts tnew i ∉ S) =
          U.filter (fun x => x + tnew ∉ S) := by
      ext x
      simp only [U, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hall⟩
        refine ⟨⟨hx, fun i => ?_⟩, ?_⟩
        · simpa [Fin.snoc_castSucc] using hall i.castSucc
        · simpa [Fin.snoc_last] using hall (Fin.last m)
      · rintro ⟨⟨hx, hall⟩, hlast⟩
        refine ⟨hx, fun i => ?_⟩
        refine Fin.lastCases ?_ ?_ i
        · simpa [Fin.snoc_last] using hlast
        · intro i0
          simpa [Fin.snoc_castSucc] using hall i0
    rw [hfilt]
    have hq_nn : 0 ≤ 1 - 1 / ((j : ℝ) + 1) ^ 2 := by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hj1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ hj1 (by positivity)
      linarith
    calc
      ((U.filter (fun x => x + tnew ∉ S)).card : ℝ)
          ≤ (U.card : ℝ) * (1 - 1 / ((j : ℝ) + 1) ^ 2) := htnew
      _ ≤ ((2 : ℝ) ^ j * (1 - 1 / ((j : ℝ) + 1) ^ 2) ^ m) * (1 - 1 / ((j : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hts hq_nn
      _ = (2 : ℝ) ^ j * (1 - 1 / ((j : ℝ) + 1) ^ 2) ^ (m + 1) := by rw [pow_succ]; ring

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1_H1_R1.H2 := by
  refine ⟨2, ?_⟩
  intro j S hS hcard
  let K : ℕ := (j + 1) ^ 3
  have hK_pos : 0 < K := by positivity
  obtain ⟨ts, hts⟩ := greedy_cover_step j S hS hcard K
  have hq_nn : 0 ≤ 1 - 1 / ((j : ℝ) + 1) ^ 2 := by
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
    have hdiv : 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ hj1 (by positivity)
    linarith
  have hexp_step : 1 - 1 / ((j : ℝ) + 1) ^ 2 ≤ Real.exp (-(1 / ((j : ℝ) + 1) ^ 2)) := by
    have h := Real.add_one_le_exp (-(1 / ((j : ℝ) + 1) ^ 2))
    linarith
  have hpow_exp :
      (1 - 1 / ((j : ℝ) + 1) ^ 2) ^ K ≤ Real.exp (-((j : ℝ) + 1)) := by
    calc
      (1 - 1 / ((j : ℝ) + 1) ^ 2) ^ K
          ≤ (Real.exp (-(1 / ((j : ℝ) + 1) ^ 2))) ^ K :=
            pow_le_pow_left₀ hq_nn hexp_step K
      _ = Real.exp ((K : ℝ) * (-(1 / ((j : ℝ) + 1) ^ 2))) := (Real.exp_nat_mul _ K).symm
      _ = Real.exp (-((j : ℝ) + 1)) := by
            congr 1
            have hjne : ((j : ℝ) + 1) ≠ 0 := by positivity
            have hKcast : (K : ℝ) = ((j : ℝ) + 1) ^ 3 := by dsimp [K]; push_cast; rfl
            rw [hKcast]
            field_simp [hjne]
  have hlt_one : (2 : ℝ) ^ j * Real.exp (-((j : ℝ) + 1)) < 1 := by
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2lt : (2 : ℝ) ^ j < Real.exp ((j : ℝ) + 1) := by
      calc
        (2 : ℝ) ^ j < (2 : ℝ) ^ (j + 1) := by
          rw [pow_succ]
          have : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          linarith
        _ < (Real.exp 1) ^ (j + 1) := pow_lt_pow_left₀ he2 (by norm_num) (by omega)
        _ = Real.exp ((j : ℝ) + 1) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp ((j : ℝ) + 1) := Real.exp_pos _
    rw [← div_eq_mul_inv, div_lt_one hexp_pos]
    exact h2lt
  have hcard_lt :
      (((Finset.range (2 ^ j)).filter (fun x => ∀ i : Fin K, x + ts i ∉ S)).card : ℝ) < 1 := by
    calc
      (((Finset.range (2 ^ j)).filter (fun x => ∀ i : Fin K, x + ts i ∉ S)).card : ℝ)
          ≤ (2 : ℝ) ^ j * (1 - 1 / ((j : ℝ) + 1) ^ 2) ^ K := hts
      _ ≤ (2 : ℝ) ^ j * Real.exp (-((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hpow_exp (by positivity)
      _ < 1 := hlt_one
  have hcard_zero :
      ((Finset.range (2 ^ j)).filter (fun x => ∀ i : Fin K, x + ts i ∉ S)).card = 0 := by
    have : ((Finset.range (2 ^ j)).filter (fun x => ∀ i : Fin K, x + ts i ∉ S)).card < 1 := by
      exact_mod_cast hcard_lt
    omega
  have hempty :
      (Finset.range (2 ^ j)).filter (fun x => ∀ i : Fin K, x + ts i ∉ S) = ∅ :=
    Finset.card_eq_zero.mp hcard_zero
  have hcov : ∀ x < 2 ^ j, ∃ i : Fin K, x + ts i ∈ S := by
    intro x hx
    by_contra hno
    push Not at hno
    have hmem : x ∈ (Finset.range (2 ^ j)).filter (fun x => ∀ i : Fin K, x + ts i ∉ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hno⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty x hmem
  classical
  refine ⟨fun x => if h : x < 2 ^ j then (hcov x h).choose else ⟨0, hK_pos⟩,
    fun i => (ts i : ℤ), ?_⟩
  intro x hx
  simp only [dif_pos hx]
  refine ⟨x + ts (hcov x hx).choose, (hcov x hx).choose_spec, ?_⟩
  push_cast
  rfl

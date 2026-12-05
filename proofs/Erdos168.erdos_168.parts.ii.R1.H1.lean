import OMAReductions.R_Erdos168_erdos_168_parts_ii_R1

-- Credit: @Oceanswave
/-! 1-Lipschitz monotonicity and quadratic-subsequence `limsup` equality bridge
(`Erdos168.erdos_168.parts.ii.R1.H1`). -/

open Filter
open scoped Topology Classical

private lemma nonTernary_subset {S T : Finset ℕ} (hST : S ⊆ T) (hT : Erdos168.NonTernary T) :
    Erdos168.NonTernary S := by
  intro n
  rcases hT n with h1 | h2 | h3
  · exact Or.inl fun h => h1 (hST h)
  · exact Or.inr (Or.inl fun h => h2 (hST h))
  · exact Or.inr (Or.inr fun h => h3 (hST h))

private lemma F_le_self (N : ℕ) : Erdos168.F N ≤ N := by
  refine Finset.sup_le fun S hS => ?_
  have hsub := (Erdos168.mem_IntervalNonTernarySets_iff N S).mp hS
  calc S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub.2
    _ = N := by simp

private lemma F_le_succ (N : ℕ) : Erdos168.F N ≤ Erdos168.F (N + 1) := by
  refine Finset.sup_le fun S hS => ?_
  have hS' := (Erdos168.mem_IntervalNonTernarySets_iff N S).mp hS
  have hmem : S ∈ Erdos168.IntervalNonTernarySets (N + 1) :=
    (Erdos168.mem_IntervalNonTernarySets_iff (N + 1) S).mpr
      ⟨hS'.1, hS'.2.trans (Finset.Icc_subset_Icc_right (Nat.le_succ N))⟩
  exact Finset.le_sup (f := Finset.card) hmem

private lemma F_succ_le (N : ℕ) : Erdos168.F (N + 1) ≤ Erdos168.F N + 1 := by
  refine Finset.sup_le fun S hS => ?_
  have hS' := (Erdos168.mem_IntervalNonTernarySets_iff (N + 1) S).mp hS
  let S' := S.erase (N + 1)
  have hS'_sub : S' ⊆ Finset.Icc 1 N := by
    intro x hx
    have hxS : x ∈ S := Finset.mem_of_mem_erase hx
    have hxne : x ≠ N + 1 := Finset.ne_of_mem_erase hx
    have hxI := Finset.mem_Icc.mp (hS'.2 hxS)
    exact Finset.mem_Icc.mpr ⟨hxI.1, by omega⟩
  have hS'_nt : Erdos168.NonTernary S' := nonTernary_subset (Finset.erase_subset _ _) hS'.1
  have hS'_mem : S' ∈ Erdos168.IntervalNonTernarySets N :=
    (Erdos168.mem_IntervalNonTernarySets_iff N S').mpr ⟨hS'_nt, hS'_sub⟩
  have hle : S'.card ≤ Erdos168.F N := Finset.le_sup (f := Finset.card) hS'_mem
  have hcard : S.card ≤ S'.card + 1 := by
    dsimp only [S']
    by_cases hm : N + 1 ∈ S
    · have := Finset.card_erase_add_one hm
      omega
    · rw [Finset.erase_eq_of_notMem hm]
      omega
  omega

private lemma F_add_bounds (m : ℕ) :
    ∀ d : ℕ, Erdos168.F m ≤ Erdos168.F (m + d) ∧ Erdos168.F (m + d) ≤ Erdos168.F m + d
  | 0 => ⟨le_rfl, le_rfl⟩
  | d + 1 => by
    have ih := F_add_bounds m d
    have h1 := F_le_succ (m + d)
    have h2 := F_succ_le (m + d)
    have heq : m + (d + 1) = (m + d) + 1 := by omega
    rw [heq]
    exact ⟨ih.1.trans h1, by omega⟩

private lemma F_mono_lip {m n : ℕ} (hmn : m ≤ n) :
    Erdos168.F m ≤ Erdos168.F n ∧ Erdos168.F n ≤ Erdos168.F m + (n - m) := by
  have h := F_add_bounds m (n - m)
  rwa [Nat.add_sub_of_le hmn] at h

private lemma ratio_mem_Icc (N : ℕ) :
    (0 : ℝ) ≤ (Erdos168.F N : ℝ) / (N : ℝ) ∧ (Erdos168.F N : ℝ) / (N : ℝ) ≤ 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hle : (Erdos168.F N : ℝ) ≤ (N : ℝ) := by exact_mod_cast F_le_self N
    exact (div_le_one (by exact_mod_cast hN : (0 : ℝ) < (N : ℝ))).mpr hle

theorem OMA.solution : OMA.R_Erdos168_erdos_168_parts_ii_R1.H1 := by
  intro h2
  let g : ℕ → ℝ := fun N => (Erdos168.F N : ℝ) / (N : ℝ)
  let gsq : ℕ → ℝ := fun k => (Erdos168.F (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)
  have hg_bdd : IsBoundedUnder (· ≤ ·) atTop g :=
    ⟨1, eventually_map.mpr (Filter.Eventually.of_forall fun N => (ratio_mem_Icc N).2)⟩
  have hg_cobdd : IsCoboundedUnder (· ≤ ·) atTop g :=
    ⟨0, fun a ha => by
      obtain ⟨N, hN⟩ := (eventually_map.mp ha).exists
      exact (ratio_mem_Icc N).1.trans hN⟩
  have hgsq_bdd : IsBoundedUnder (· ≤ ·) atTop gsq :=
    ⟨1, eventually_map.mpr (Filter.Eventually.of_forall fun k => (ratio_mem_Icc (k ^ 2)).2)⟩
  have hgsq_cobdd : IsCoboundedUnder (· ≤ ·) atTop gsq :=
    ⟨0, fun a ha => by
      obtain ⟨k, hk⟩ := (eventually_map.mp ha).exists
      exact (ratio_mem_Icc (k ^ 2)).1.trans hk⟩
  have hsq_top : Tendsto (fun k : ℕ => k ^ 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    exact ⟨M, fun k hk => by nlinarith⟩
  have hsqrt_top : Tendsto Nat.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    exact ⟨M ^ 2, fun N hN => Nat.le_sqrt.mpr (by simpa [sq] using hN)⟩
  have hle1 : atTop.limsup gsq ≤ atTop.limsup g := by
    refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    have hev : ∀ᶠ N in atTop, g N < b := eventually_lt_of_limsup_lt hb hg_bdd
    have hev_sq : ∀ᶠ k in atTop, gsq k ≤ b :=
      (hsq_top.eventually hev).mono fun k hk => hk.le
    exact limsup_le_of_le hgsq_cobdd hev_sq
  have hle2 : atTop.limsup g ≤ atTop.limsup gsq := by
    refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    set m : ℝ := (atTop.limsup gsq + b) / 2 with hm_def
    have hm1 : atTop.limsup gsq < m := by linarith
    have hδ : 0 < b - m := by linarith
    have hev_sq : ∀ᶠ k in atTop, gsq k < m := eventually_lt_of_limsup_lt hm1 hgsq_bdd
    have hinv_zero : Tendsto (fun k : ℕ => (2 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hev_small : ∀ᶠ k : ℕ in atTop, (2 : ℝ) / (k : ℝ) < b - m :=
      hinv_zero.eventually (gt_mem_nhds hδ)
    have hev_N : ∀ᶠ N in atTop, g N ≤ b := by
      filter_upwards [eventually_ge_atTop 1,
          hsqrt_top.eventually hev_sq, hsqrt_top.eventually hev_small] with N hN hgsq_lt hsmall
      set k := Nat.sqrt N
      have hk_pos : 1 ≤ k := Nat.le_sqrt.mpr (by omega)
      have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have hksq_le : k ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
      have hN_lt : N < (k + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
      have hN_le : N ≤ k ^ 2 + 2 * k := by nlinarith
      have hdiff_le : N - k ^ 2 ≤ 2 * k := by omega
      have hF_lip : Erdos168.F N ≤ Erdos168.F (k ^ 2) + 2 * k :=
        (F_mono_lip hksq_le).2.trans (Nat.add_le_add_left hdiff_le _)
      have hF_lip_r : (Erdos168.F N : ℝ) ≤ (Erdos168.F (k ^ 2) : ℝ) + 2 * (k : ℝ) := by
        exact_mod_cast hF_lip
      have hksq_rpos : (0 : ℝ) < ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < k ^ 2)
      have hksq_le_r : ((k ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hksq_le
      have hg_bound : g N ≤ gsq k + (2 : ℝ) / (k : ℝ) := by
        calc (Erdos168.F N : ℝ) / (N : ℝ)
            ≤ (Erdos168.F N : ℝ) / ((k ^ 2 : ℕ) : ℝ) := by gcongr
          _ ≤ ((Erdos168.F (k ^ 2) : ℝ) + 2 * (k : ℝ)) / ((k ^ 2 : ℕ) : ℝ) := by gcongr
          _ = (Erdos168.F (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ) + (2 : ℝ) / (k : ℝ) := by
              push_cast
              field_simp
      linarith
    exact limsup_le_of_le hg_cobdd hev_N
  have heq : atTop.limsup g = atTop.limsup gsq := le_antisymm hle2 hle1
  simpa [g, gsq, heq] using h2

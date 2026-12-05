import OMAReductions.R_Erdos1072_erdos_1072_parts_ii_R1

-- Credit: @Oceanswave
/-! Pure-`ℕ` relative-prime-density diagonalization bridge (`Erdos1072.erdos_1072.parts.ii.R1.H1`). -/

open Nat Filter Finset Set
open scoped Topology Classical

private def sched (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (sched M k + 1) (M (k + 1))

private lemma sched_strictMono (M : ℕ → ℕ) : StrictMono (sched M) :=
  strictMono_nat_of_lt_succ fun _k => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma sched_ge_M (M : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) : M k ≤ sched M k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact le_max_right _ _

private lemma sched_ge_id (M : ℕ → ℕ) (k : ℕ) : k ≤ sched M k :=
  (sched_strictMono M).id_le k

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_ii_R1.H1 := by
  intro h2
  let M : ℕ → ℕ := fun k =>
    if hk : 1 ≤ k then Classical.choose (h2 k k hk hk) else 0
  have hM : ∀ k, 1 ≤ k → ∀ N, M k ≤ N →
      k * ((Finset.range N).filter (fun p => p.Prime ∧ p < k * Erdos1072.f p)).card ≤
        ((Finset.range N).filter Nat.Prime).card := by
    intro k hk
    have hMeq : M k = Classical.choose (h2 k k hk hk) := dif_pos hk
    rw [hMeq]
    exact Classical.choose_spec (h2 k k hk hk)
  let T : ℕ → ℕ := sched M
  let blk : ℕ → ℕ := fun n => Nat.findGreatest (fun k => T k ≤ n) n
  have hblk_mono : Monotone blk := by
    intro a b hab
    refine Nat.le_findGreatest ?_ ?_
    · exact (Nat.findGreatest_le a).trans hab
    · have hTa : T (blk a) ≤ a :=
        Nat.findGreatest_spec (P := fun k => T k ≤ a) (Nat.zero_le a) (Nat.zero_le a)
      exact hTa.trans hab
  have hblk_top : Tendsto blk atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨T K, fun n hn => ?_⟩
    exact Nat.le_findGreatest ((sched_ge_id M K).trans hn) hn
  let P : Set ℕ := {p : ℕ | p.Prime ∧ blk p * Erdos1072.f p ≤ p}
  have hP_sub : P ⊆ {p : ℕ | p.Prime} := fun _ hp => hp.1
  refine ⟨P, hP_sub, ?_, ?_⟩
  · unfold Set.HasDensity Set.partialDensity
    have hlo : Tendsto (fun N : ℕ => 1 - 1 / (blk N : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (blk N : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hblk_top
      simpa using tendsto_const_nhds.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hblk_top.eventually (eventually_ge_atTop 1), eventually_ge_atTop 3] with N hblk1 hN3
      have hTN : T (blk N) ≤ N :=
        Nat.findGreatest_spec (P := fun k => T k ≤ N) (Nat.zero_le N) (Nat.zero_le N)
      have hMN : M (blk N) ≤ N := (sched_ge_M M hblk1).trans hTN
      let allP : Finset ℕ := (Finset.range N).filter Nat.Prime
      let goodP : Finset ℕ := (Finset.range N).filter (fun p => p.Prime ∧ blk p * Erdos1072.f p ≤ p)
      let badP : Finset ℕ := (Finset.range N).filter (fun p => p.Prime ∧ p < blk p * Erdos1072.f p)
      have hdisj : Disjoint goodP badP := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [goodP, badP, Finset.mem_filter] at hp1 hp2
        omega
      have hunion : goodP ∪ badP = allP := by
        ext p
        simp only [goodP, badP, allP, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hle : blk p * Erdos1072.f p ≤ p
          · exact Or.inl ⟨h1, h2, hle⟩
          · exact Or.inr ⟨h1, h2, by omega⟩
      have hcard_sum : goodP.card + badP.card = allP.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hbad_sub : badP ⊆ (Finset.range N).filter (fun p => p.Prime ∧ p < blk N * Erdos1072.f p) := by
        intro p hp
        simp only [badP, Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨hp.1, hp.2.1, lt_of_lt_of_le hp.2.2 (Nat.mul_le_mul_right _ (hblk_mono hp.1.le))⟩
      have hbad_bound : blk N * badP.card ≤ allP.card :=
        (Nat.mul_le_mul_left (blk N) (Finset.card_le_card hbad_sub)).trans (hM (blk N) hblk1 N hMN)
      have hall_pos : 0 < allP.card :=
        Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
      have hall_rpos : (0 : ℝ) < (allP.card : ℝ) := by exact_mod_cast hall_pos
      have hblk_rpos : (0 : ℝ) < (blk N : ℝ) := by exact_mod_cast (by omega : 0 < blk N)
      have hncard_good : ((P ∩ {p | p.Prime}) ∩ Set.Iio N).ncard = goodP.card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext p
        simp only [P, goodP, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.mem_coe,
          Finset.mem_filter, Finset.mem_range]
        tauto
      have hncard_all : ({p | p.Prime} ∩ Set.Iio N).ncard = allP.card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext p
        simp only [allP, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.mem_coe,
          Finset.mem_filter, Finset.mem_range]
        tauto
      rw [hncard_good, hncard_all]
      have hbad_r : (badP.card : ℝ) / (allP.card : ℝ) ≤ 1 / (blk N : ℝ) := by
        have h1 : (blk N : ℝ) * (badP.card : ℝ) ≤ (allP.card : ℝ) := by exact_mod_cast hbad_bound
        rw [div_le_div_iff₀ hall_rpos hblk_rpos]
        linarith
      have hsum_r : (goodP.card : ℝ) / (allP.card : ℝ) = 1 - (badP.card : ℝ) / (allP.card : ℝ) := by
        have h1 : (goodP.card : ℝ) + (badP.card : ℝ) = (allP.card : ℝ) := by exact_mod_cast hcard_sum
        field_simp
        linarith
      linarith
    · exact Filter.Eventually.of_forall fun N => Set.partialDensity_le_one P {p | p.Prime} N
  · rw [Metric.tendsto_nhds]
    intro ε hε
    set K : ℕ := max 1 ⌈2 / ε⌉₊
    have hK1 : 1 ≤ K := le_max_left _ _
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hK_inv : 1 / (K : ℝ) ≤ ε / 2 := by
      have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : (⌈2 / ε⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 _
      have h3 : 2 / ε ≤ (K : ℝ) := h1.trans h2'
      rw [div_le_iff₀ hε] at h3
      rw [div_le_iff₀ hK_pos]
      linarith
    rw [Filter.eventually_inf_principal]
    filter_upwards [eventually_ge_atTop (T K)] with p hpT hpP
    have hK_le : K ≤ blk p := Nat.le_findGreatest ((sched_ge_id M K).trans hpT) hpT
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.1.pos
    have hmul : K * Erdos1072.f p ≤ p := (Nat.mul_le_mul_right _ hK_le).trans hpP.2
    have hmul_r : (K : ℝ) * (Erdos1072.f p : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmul
    have hdiv : (Erdos1072.f p : ℝ) / (p : ℝ) ≤ 1 / (K : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hK_pos]
      linarith
    have hnn : (0 : ℝ) ≤ (Erdos1072.f p : ℝ) / (p : ℝ) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith

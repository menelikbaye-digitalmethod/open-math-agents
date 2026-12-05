import OMAReductions.R_Erdos456_erdos_456_parts_ii_R1

-- Credit: @Oceanswave
/-! Pure-`ℕ` density-1 diagonalization and `0 < m n` bridge (`Erdos456.erdos_456.parts.ii.R1.H1`). -/

open Nat Filter
open scoped Topology Classical

private lemma m_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Erdos456.m n := by
  unfold Erdos456.m
  have hne : {k : ℕ | 0 < k ∧ n ∣ Nat.totient k}.Nonempty := by
    obtain ⟨q, _, hq, hmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 0 (by omega : n ≠ 0) (Nat.coprime_one_left n)
    refine ⟨q, hq.pos, ?_⟩
    rw [Nat.totient_prime hq]
    exact (Nat.modEq_iff_dvd' hq.pos).mp hmod.symm
  exact (Nat.sInf_mem hne).1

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

private lemma count_compl_add (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    Nat.count P N + Nat.count (fun n => ¬ P n) N = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases h : P N <;> simp [h] <;> omega

private lemma count_mono_pred {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] {N : ℕ}
    (h : ∀ n < N, P n → Q n) :
    Nat.count P N ≤ Nat.count Q N := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  refine Finset.card_le_card fun n hn => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hn ⊢
  exact ⟨hn.1, h n hn.1 hn.2⟩

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_ii_R1.H1 := by
  intro h2
  let M : ℕ → ℕ := fun k =>
    if hk : 1 ≤ k then Classical.choose (h2 k k hk hk) else 0
  have hM : ∀ k, 1 ≤ k → ∀ N, M k ≤ N →
      k * Nat.count (fun n => Erdos456.p n < k * Erdos456.m n) N ≤ N := by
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
  let A : Set ℕ := {n : ℕ | blk n * Erdos456.m n ≤ Erdos456.p n}
  refine ⟨A, ?_, ?_⟩
  · have hlo : Tendsto (fun N : ℕ => 1 - 1 / (blk N : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (blk N : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hblk_top
      simpa using tendsto_const_nhds.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hblk_top.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with N hblk1 hN1
      have hTN : T (blk N) ≤ N :=
        Nat.findGreatest_spec (P := fun k => T k ≤ N) (Nat.zero_le N) (Nat.zero_le N)
      have hMN : M (blk N) ≤ N := (sched_ge_M M hblk1).trans hTN
      have hbad_le : Nat.count (fun n => ¬ (n ∈ A)) N ≤
          Nat.count (fun n => Erdos456.p n < blk N * Erdos456.m n) N := by
        refine count_mono_pred fun n hn hnotA => ?_
        have hlt : Erdos456.p n < blk n * Erdos456.m n := by
          simp only [A, Set.mem_ofPred_eq, not_le] at hnotA
          exact hnotA
        exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ (hblk_mono hn.le))
      have hbad_bound : blk N * Nat.count (fun n => ¬ (n ∈ A)) N ≤ N :=
        (Nat.mul_le_mul_left (blk N) hbad_le).trans (hM (blk N) hblk1 N hMN)
      have hsum : Nat.count (· ∈ A) N + Nat.count (fun n => ¬ (n ∈ A)) N = N :=
        count_compl_add (· ∈ A) N
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hblk_pos : (0 : ℝ) < (blk N : ℝ) := by exact_mod_cast (by omega : 0 < blk N)
      have hbad_r : (Nat.count (fun n => ¬ (n ∈ A)) N : ℝ) / (N : ℝ) ≤ 1 / (blk N : ℝ) := by
        have h1 : (blk N : ℝ) * (Nat.count (fun n => ¬ (n ∈ A)) N : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast hbad_bound
        rw [div_le_div_iff₀ hN_pos hblk_pos]
        linarith
      have hsum_r : (Nat.count (· ∈ A) N : ℝ) / (N : ℝ) =
          1 - (Nat.count (fun n => ¬ (n ∈ A)) N : ℝ) / (N : ℝ) := by
        have hs : (Nat.count (· ∈ A) N : ℝ) + (Nat.count (fun n => ¬ (n ∈ A)) N : ℝ) = (N : ℝ) := by
          exact_mod_cast hsum
        field_simp
        linarith
      have hgoal : 1 - 1 / (blk N : ℝ) ≤ (Nat.count (· ∈ A) N : ℝ) / (N : ℝ) := by linarith
      have hcnt : @Nat.count (· ∈ A) (fun a => Classical.propDecidable (a ∈ A)) N =
          Nat.count (· ∈ A) N := by congr 1
      change 1 - 1 / (blk N : ℝ) ≤
        (@Nat.count (· ∈ A) (fun a => Classical.propDecidable (a ∈ A)) N : ℝ) / (N : ℝ)
      rwa [hcnt]
    · filter_upwards [eventually_ge_atTop 1] with N hN1
      have hle : Nat.count (· ∈ A) N ≤ N := by
        rw [Nat.count_eq_card_filter_range]
        exact (Finset.card_filter_le _ _).trans (by simp)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hgoal : (Nat.count (· ∈ A) N : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one hN_pos).mpr (by exact_mod_cast hle)
      have hcnt : @Nat.count (· ∈ A) (fun a => Classical.propDecidable (a ∈ A)) N =
          Nat.count (· ∈ A) N := by congr 1
      change (@Nat.count (· ∈ A) (fun a => Classical.propDecidable (a ∈ A)) N : ℝ) / (N : ℝ) ≤ 1
      rwa [hcnt]
  · rw [tendsto_atTop]
    intro b
    set K : ℕ := ⌈b⌉₊
    rw [Filter.eventually_inf_principal]
    filter_upwards [eventually_ge_atTop (max (T K) 1)] with n hn hnA
    have hnT : T K ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hK_le : K ≤ blk n := Nat.le_findGreatest ((sched_ge_id M K).trans hnT) hnT
    have hm_rpos : (0 : ℝ) < (Erdos456.m n : ℝ) := by exact_mod_cast m_pos hn1
    have hmul : K * Erdos456.m n ≤ Erdos456.p n :=
      (Nat.mul_le_mul_right _ hK_le).trans hnA
    have hmul_r : (K : ℝ) * (Erdos456.m n : ℝ) ≤ (Erdos456.p n : ℝ) := by exact_mod_cast hmul
    have hK_le_div : (K : ℝ) ≤ (Erdos456.p n : ℝ) / (Erdos456.m n : ℝ) :=
      (le_div_iff₀ hm_rpos).mpr hmul_r
    exact (Nat.le_ceil b).trans hK_le_div

import OMAReductions.R_Erdos456_erdos_456_parts_i_R1

-- Credit: @Oceanswave
/-! Dual-`sInf` (`m`, `p`) elimination via Dirichlet's theorem and complement-density bridge
(`Erdos456.erdos_456.parts.i.R1.H1`). -/

open Nat Filter
open scoped Topology Classical

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_i_R1.H1 := by
  intro h2
  let Bad : ℕ → Prop := fun n =>
    ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1)
  have hbad_of_not_lt : ∀ n : ℕ, 1 ≤ n → ¬ (Erdos456.m n < Erdos456.p n) → Bad n := by
    intro n hn1 hnot k hkpos hndvd
    have hle : Erdos456.m n ≤ Erdos456.p n := Erdos456.erdos_456.variants.mn_leq_pn n
    have heq : Erdos456.m n = Erdos456.p n := by omega
    have hm_le : Erdos456.m n ≤ k := Nat.sInf_le ⟨hkpos, hndvd⟩
    have hp_le : Erdos456.p n ≤ k := heq ▸ hm_le
    have hne : {x : ℕ | x.Prime ∧ x ≡ 1 [MOD n]}.Nonempty := by
      obtain ⟨r, _, hr, hmod⟩ :=
        Nat.forall_exists_prime_gt_and_modEq 0 (by omega : n ≠ 0) (Nat.coprime_one_left n)
      exact ⟨r, hr, hmod⟩
    obtain ⟨hp_prime, hp_mod⟩ := Nat.sInf_mem hne
    refine ⟨Erdos456.p n, hp_le, hp_prime, ?_⟩
    exact (Nat.modEq_iff_dvd' hp_prime.pos).mp hp_mod.symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 2 by linarith)
  obtain ⟨N₀, hN₀⟩ := h2 (M + 1) (by omega)
  refine ⟨max N₀ (M + 1), fun N hN => ?_⟩
  have hN_N0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN_M1 : M + 1 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcount_eq : Nat.count (fun n => Erdos456.m n < Erdos456.p n) N =
      ((Finset.range N).filter fun n => Erdos456.m n < Erdos456.p n).card := by
    rw [Nat.count_eq_card_filter_range]
  have hpart : ((Finset.range N).filter fun n => Erdos456.m n < Erdos456.p n).card +
      ((Finset.range N).filter fun n => ¬ (Erdos456.m n < Erdos456.p n)).card = N := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ x ∈ Finset.range N,
        (if Erdos456.m x < Erdos456.p x then 1 else 0) +
        (if ¬ (Erdos456.m x < Erdos456.p x) then 1 else 0) = 1 := by
      intro x _; split_ifs <;> omega
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hsub : ((Finset.range N).filter fun n => ¬ (Erdos456.m n < Erdos456.p n)) ⊆
      insert 0 ((Finset.range N).filter Bad) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    by_cases hn0 : n = 0
    · subst hn0; exact Finset.mem_insert_self 0 _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hn.1, hbad_of_not_lt n (by omega) hn.2⟩)
  have hcompl_le : ((Finset.range N).filter fun n => ¬ (Erdos456.m n < Erdos456.p n)).card ≤
      ((Finset.range N).filter Bad).card + 1 := by
    have h1 := Finset.card_le_card hsub
    have h2' := Finset.card_insert_le 0 ((Finset.range N).filter Bad)
    omega
  have hbad_bound := hN₀ N hN_N0
  rw [Real.dist_eq, hcount_eq]
  have hle1 : (((Finset.range N).filter fun n => Erdos456.m n < Erdos456.p n).card : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]
    exact_mod_cast (by omega : ((Finset.range N).filter fun n => Erdos456.m n < Erdos456.p n).card ≤ N)
  rw [abs_of_nonpos (by linarith)]
  have hdiff : 1 - (((Finset.range N).filter fun n => Erdos456.m n < Erdos456.p n).card : ℝ) / (N : ℝ) =
      (((Finset.range N).filter fun n => ¬ (Erdos456.m n < Erdos456.p n)).card : ℝ) / (N : ℝ) := by
    have hp_r : (((Finset.range N).filter fun n => Erdos456.m n < Erdos456.p n).card : ℝ) +
        (((Finset.range N).filter fun n => ¬ (Erdos456.m n < Erdos456.p n)).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hpart
    field_simp
    linarith
  have hle_sum : (((Finset.range N).filter fun n => ¬ (Erdos456.m n < Erdos456.p n)).card : ℝ) / (N : ℝ) ≤
      1 / ((M + 1 : ℕ) : ℝ) + 1 / (N : ℝ) := by
    have hc_r : (((Finset.range N).filter fun n => ¬ (Erdos456.m n < Erdos456.p n)).card : ℝ) ≤
        (((Finset.range N).filter Bad).card : ℝ) + 1 := by exact_mod_cast hcompl_le
    have hb_r : ((M + 1 : ℕ) : ℝ) * (((Finset.range N).filter Bad).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hbad_bound
    have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hdiv1 : (((Finset.range N).filter Bad).card : ℝ) / (N : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hM1_pos]
      linarith
    have hdiv2 : (((Finset.range N).filter fun n => ¬ (Erdos456.m n < Erdos456.p n)).card : ℝ) / (N : ℝ) ≤
        (((Finset.range N).filter Bad).card : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hc_r hN_pos.le
    linarith
  have hN_inv : 1 / (N : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hN_M1)
  have hM_lt : 1 / ((M + 1 : ℕ) : ℝ) < ε / 2 := by
    simpa [Nat.cast_add, Nat.cast_one] using hM
  linarith

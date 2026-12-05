import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R1

-- Credit: @Oceanswave
/-! Divisor-`√n` equivalence and `o(1 / log log n)` synthesis bridge
(`Erdos1060.erdos_1060.parts.i.R1.H1`). -/

open Asymptotics Finset Filter Real
open scoped ArithmeticFunction.sigma Classical

private lemma self_le_sigma_one {k : ℕ} (hk : 0 < k) : k ≤ σ 1 k := by
  rw [ArithmeticFunction.sigma_apply]
  have hmem : k ∈ k.divisors := Nat.mem_divisors_self k (by omega)
  have hle : k ^ 1 ≤ ∑ d ∈ k.divisors, d ^ 1 :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  simpa using hle

private lemma filter_eq_divisors_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Iic n).filter (fun k => k * σ 1 k = n) =
    n.divisors.filter (fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Iic, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hmul⟩
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · simp at hmul; omega
      · exact hp
    have hdvd : k ∣ n := ⟨σ 1 k, hmul.symm⟩
    have hsq : k * k ≤ n := by
      calc k * k ≤ k * σ 1 k := Nat.mul_le_mul_left k (self_le_sigma_one hk_pos)
        _ = n := hmul
    exact ⟨⟨hdvd, by omega⟩, Nat.le_sqrt.mpr hsq, hmul⟩
  · rintro ⟨⟨hdvd, _⟩, _, hmul⟩
    exact ⟨Nat.le_of_dvd (by omega) hdvd, hmul⟩

private def sched (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => max (sched N m + 1) (N (m + 1))

private lemma sched_strictMono (N : ℕ → ℕ) : StrictMono (sched N) :=
  strictMono_nat_of_lt_succ fun m => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma sched_ge_N (N : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) : N m ≤ sched N m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact le_max_right _ _

private lemma sched_ge_id (N : ℕ → ℕ) (m : ℕ) : m ≤ sched N m :=
  (sched_strictMono N).id_le m

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_i_R1.H1 := by
  intro h2
  let N : ℕ → ℕ := fun m => if hm : 1 ≤ m then Classical.choose (h2 m hm) else 0
  have hN : ∀ m, 1 ≤ m → ∀ n, N m ≤ n →
      ((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).card : ℝ) ≤
        (n : ℝ) ^ (1 / ((m : ℝ) * Real.log (Real.log (n : ℝ)))) := by
    intro m hm
    have hNeq : N m = Classical.choose (h2 m hm) := dif_pos hm
    rw [hNeq]
    exact Classical.choose_spec (h2 m hm)
  let T : ℕ → ℕ := sched N
  let s : ℕ → ℕ := fun n => Nat.findGreatest (fun m => T m ≤ n) n
  let h : ℕ → ℝ := fun n =>
    if s n = 0 then 0 else 1 / ((s n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hs_top : Tendsto s atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨T M, fun n hn => ?_⟩
    exact Nat.le_findGreatest ((sched_ge_id N M).trans hn) hn
  have hL2_top : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hh_o : h =o[atTop] (fun n : ℕ => 1 / Real.log (Real.log (n : ℝ))) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set M : ℕ := max 1 ⌈1 / c⌉₊
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM_inv : 1 / (M : ℝ) ≤ c := by
      have h1 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : (⌈1 / c⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 _
      have h3 : 1 / c ≤ (M : ℝ) := h1.trans h2'
      rw [div_le_iff₀ hc] at h3
      rw [div_le_iff₀ hM_pos]
      linarith
    filter_upwards
      [hs_top.eventually (eventually_ge_atTop M),
       hL2_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with n hsn hll_pos
    have hs_ne : s n ≠ 0 := by omega
    have hh_eq : h n = (1 / (s n : ℝ)) * (1 / Real.log (Real.log (n : ℝ))) := by
      simp only [h, hs_ne, ↓reduceIte]
      field_simp
    rw [hh_eq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hle : 1 / (s n : ℝ) ≤ 1 / (M : ℝ) :=
      one_div_le_one_div_of_le hM_pos (by exact_mod_cast hsn)
    exact mul_le_mul_of_nonneg_right (hle.trans hM_inv) (by positivity)
  refine ⟨h, hh_o, ?_⟩
  filter_upwards
    [eventually_ge_atTop 1, hs_top.eventually (eventually_ge_atTop 1)]
    with n hn1 hsn
  have hTs : T (s n) ≤ n :=
    Nat.findGreatest_spec (P := fun m => T m ≤ n) (Nat.zero_le n) (Nat.zero_le n)
  have hNs : N (s n) ≤ n := (sched_ge_N N hsn).trans hTs
  have hs_ne : s n ≠ 0 := by omega
  have hh_eq : h n = 1 / ((s n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    simp [h, hs_ne]
  have hcard_eq : #{k ≤ n | k * σ 1 k = n} =
      (n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).card :=
    congrArg Finset.card (filter_eq_divisors_sqrt hn1)
  rw [hcard_eq, hh_eq]
  exact hN (s n) hsn n hNs

import OMAStatements.S_oeis_a356459

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators Topology
open Filter

namespace OMA.S_oeis_a356459.Proof

private noncomputable def f (m : ℕ) : ℝ :=
  if m = 0 then 0 else (1 : ℝ) / ((m : ℝ) ^ 2 * (m.factorial : ℝ))

private noncomputable def g (n m : ℕ) : ℝ :=
  if m = 0 ∨ n < m then 0
  else (((n / m : ℕ) : ℝ) * (((n / m : ℕ) : ℝ) + 1) / (n : ℝ) ^ 2) / (m.factorial : ℝ)

private lemma summable_inv_factorial : Summable (fun m : ℕ => (1 : ℝ) / (m.factorial : ℝ)) := by
  simpa using Real.summable_pow_div_factorial (1 : ℝ)

private lemma f_nonneg (m : ℕ) : 0 ≤ f m := by
  unfold f
  split_ifs
  · exact le_refl 0
  · positivity

private lemma f_le_inv_factorial (m : ℕ) : f m ≤ (1 : ℝ) / (m.factorial : ℝ) := by
  unfold f
  split_ifs with hm
  · positivity
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      nlinarith
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hfac]
    nlinarith

private lemma summable_f : Summable f :=
  Summable.of_nonneg_of_le f_nonneg f_le_inv_factorial summable_inv_factorial

private lemma fact_ge_720_mul_two_pow (k : ℕ) : 720 * 2 ^ k ≤ (k + 6).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : (k + 1 + 6).factorial = (k + 7) * (k + 6).factorial := Nat.factorial_succ (k + 6)
    rw [h1, pow_succ]
    nlinarith

private lemma c_bounds :
    0.5732 ≤ (1 / 2 : ℝ) * ∑' m : ℕ, f m ∧ (1 / 2 : ℝ) * ∑' m : ℕ, f m < 0.5733 := by
  have hsum6 : (Finset.range 6).sum f =
      1 + 1 / 8 + 1 / 54 + 1 / 384 + 1 / 3000 := by
    norm_num [Finset.sum_range_succ, f, Nat.factorial]
  constructor
  · have hle : (Finset.range 6).sum f ≤ ∑' m : ℕ, f m :=
      summable_f.sum_le_tsum (Finset.range 6) (fun m _ => f_nonneg m)
    linarith
  · have hsplit : (Finset.range 6).sum f + ∑' k : ℕ, f (k + 6) = ∑' m : ℕ, f m :=
      summable_f.sum_add_tsum_nat_add 6
    have hgeom_summable : Summable (fun k : ℕ => (1 / (36 * 720 : ℝ)) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_two).mul_left _
    have htail_le : ∀ k : ℕ, f (k + 6) ≤ (1 / (36 * 720 : ℝ)) * (1 / 2 : ℝ) ^ k := by
      intro k
      have hne : k + 6 ≠ 0 := by omega
      simp only [f, hne, ↓reduceIte]
      have hsq : (36 : ℝ) ≤ ((k + 6 : ℕ) : ℝ) ^ 2 := by
        have : (6 : ℝ) ≤ ((k + 6 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 6 k
        nlinarith
      have hfac : (720 : ℝ) * (2 : ℝ) ^ k ≤ ((k + 6).factorial : ℝ) := by
        exact_mod_cast fact_ge_720_mul_two_pow k
      have hmul : (36 * 720 : ℝ) * (2 : ℝ) ^ k ≤ ((k + 6 : ℕ) : ℝ) ^ 2 * ((k + 6).factorial : ℝ) := by
        have hpos : (0 : ℝ) ≤ (720 : ℝ) * (2 : ℝ) ^ k := by positivity
        nlinarith
      have hrew : (1 / (36 * 720 : ℝ)) * (1 / 2 : ℝ) ^ k = 1 / ((36 * 720 : ℝ) * (2 : ℝ) ^ k) := by
        rw [one_div_pow, one_div_mul_one_div]
      rw [hrew]
      exact one_div_le_one_div_of_le (by positivity) hmul
    have htail : ∑' k : ℕ, f (k + 6) ≤ (1 / (36 * 720 : ℝ)) * 2 := by
      calc ∑' k : ℕ, f (k + 6)
          ≤ ∑' k : ℕ, (1 / (36 * 720 : ℝ)) * (1 / 2 : ℝ) ^ k :=
            (summable_f.comp_injective (add_left_injective 6)).tsum_le_tsum htail_le hgeom_summable
        _ = (1 / (36 * 720 : ℝ)) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
        _ = (1 / (36 * 720 : ℝ)) * 2 := by rw [tsum_geometric_two]
    linarith

private lemma sum_Icc_cast (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (d : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), ih]
    push_cast
    ring

private lemma a_div_eq_tsum (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 2) = (1 / 2 : ℝ) * ∑' m : ℕ, g n m := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ha_cast : (a n : ℝ) / (n.factorial : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, (d : ℝ) / ((k / d).factorial : ℝ) := by
    unfold a
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hkd_le : k / d ≤ n := le_trans (Nat.div_le_self k d) hk_le
    have hdvd : (k / d).factorial ∣ n.factorial := Nat.factorial_dvd_factorial hkd_le
    have hdiv_cast : ((n.factorial / (k / d).factorial : ℕ) : ℝ) =
        (n.factorial : ℝ) / ((k / d).factorial : ℝ) :=
      Nat.cast_div hdvd (by positivity)
    rw [hdiv_cast]
    field_simp
  have hswap :
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, (d : ℝ) / ((k / d).factorial : ℝ) =
      ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 (n / m), (d : ℝ) / (m.factorial : ℝ) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun y _ => (⟨y.1 * y.2, y.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hm, hd⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
      rcases Finset.mem_Icc.mp hd with ⟨hd1, hdn⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.mem_divisors.mpr ⟨?_, ?_⟩⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · calc y.1 * y.2 ≤ y.1 * (n / y.1) := Nat.mul_le_mul_left y.1 hdn
          _ ≤ n := Nat.mul_div_le n y.1
      · exact dvd_mul_left y.2 y.1
      · exact Nat.mul_ne_zero (by omega) (by omega)
    · intro y1 hy1 y2 hy2 heq
      rcases Finset.mem_sigma.mp hy1 with ⟨_, hd1⟩
      have hd1_pos : 0 < y1.2 := (Finset.mem_Icc.mp hd1).1
      have h2 : y1.2 = y2.2 := by simpa using congrArg Sigma.snd heq
      have h1 : y1.1 * y1.2 = y2.1 * y2.2 := by simpa using congrArg Sigma.fst heq
      rw [← h2] at h1
      have hm_eq : y1.1 = y2.1 := Nat.eq_of_mul_eq_mul_right hd1_pos h1
      cases y1; cases y2; simp_all
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hk, hd⟩
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
      rcases Nat.mem_divisors.mp hd with ⟨hdvd, hk0⟩
      have hd_pos : 0 < x.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hmul : x.1 / x.2 * x.2 = x.1 := Nat.div_mul_cancel hdvd
      have hm_pos : 0 < x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
      refine ⟨⟨x.1 / x.2, x.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, ?_⟩,
        Finset.mem_Icc.mpr ⟨hd_pos, ?_⟩⟩, ?_⟩
      · exact le_trans (Nat.div_le_self x.1 x.2) hkn
      · rw [Nat.le_div_iff_mul_le hm_pos]
        rw [mul_comm, hmul]
        exact hkn
      · cases x; simp [hmul]
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨_, hd⟩
      have hd_pos : 0 < y.2 := (Finset.mem_Icc.mp hd).1
      simp [Nat.mul_div_cancel y.1 hd_pos]
  have htsum : ∑' m : ℕ, g n m = ∑ m ∈ Finset.Icc 1 n, g n m := by
    refine tsum_eq_sum fun m hm => ?_
    unfold g
    have : m = 0 ∨ n < m := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hm
      omega
    simp [this]
  rw [htsum, ← div_div, ha_cast, hswap, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
  have hcond : ¬ (m = 0 ∨ n < m) := by omega
  simp only [g, hcond, ↓reduceIte]
  rw [← Finset.sum_div, sum_Icc_cast]
  ring

private lemma norm_g_le (n m : ℕ) : ‖g n m‖ ≤ (2 : ℝ) / (m.factorial : ℝ) := by
  unfold g
  split_ifs with h
  · simp; positivity
  · push Not at h
    rcases h with ⟨hm0, hmn⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    have hgnonneg : 0 ≤ (((n / m : ℕ) : ℝ) * (((n / m : ℕ) : ℝ) + 1) / (n : ℝ) ^ 2) /
        (m.factorial : ℝ) := by positivity
    rw [Real.norm_of_nonneg hgnonneg]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hdiv_le : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n m
    have h1_le : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    nlinarith

private lemma tendsto_div_cast_div (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => ((n / m : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 ((1 : ℝ) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlow : Tendsto (fun n : ℕ => (1 : ℝ) / (m : ℝ) - (1 : ℝ) / (n : ℝ)) atTop
      (𝓝 ((1 : ℝ) / (m : ℝ))) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ) / (m : ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmod : n % m < m := Nat.mod_lt n hm
    have heq : m * (n / m) + n % m = n := Nat.div_add_mod n m
    have hlt : (n : ℝ) ≤ (m : ℝ) * ((n / m : ℕ) : ℝ) + (m : ℝ) := by
      have hnat : n ≤ m * (n / m) + m := by omega
      exact_mod_cast hnat
    rw [sub_le_iff_le_add]
    rw [div_le_iff₀ hm_pos]
    have : ((n / m : ℕ) : ℝ) / (n : ℝ) * (m : ℝ) + 1 / (n : ℝ) * (m : ℝ) =
        ((m : ℝ) * ((n / m : ℕ) : ℝ) + (m : ℝ)) / (n : ℝ) := by ring
    rw [add_mul, this, le_div_iff₀ hn_pos]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : (m : ℝ) * ((n / m : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.mul_div_le n m
    rw [div_le_div_iff₀ hn_pos hm_pos]
    linarith

private lemma tendsto_g (m : ℕ) : Tendsto (fun n : ℕ => g n m) atTop (𝓝 (f m)) := by
  by_cases hm : m = 0
  · subst hm
    simp [g, f]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have h1 := tendsto_div_cast_div m hm_pos
    have h2 : Tendsto (fun n : ℕ => ((n / m : ℕ) : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ)) atTop
        (𝓝 ((1 : ℝ) / (m : ℝ))) := by
      simpa using h1.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h3 : Tendsto (fun n : ℕ =>
        (((n / m : ℕ) : ℝ) / (n : ℝ)) * (((n / m : ℕ) : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ)) /
          (m.factorial : ℝ))
        atTop (𝓝 (((1 : ℝ) / (m : ℝ)) * ((1 : ℝ) / (m : ℝ)) / (m.factorial : ℝ))) :=
      (h1.mul h2).div_const (m.factorial : ℝ)
    have hlim : ((1 : ℝ) / (m : ℝ)) * ((1 : ℝ) / (m : ℝ)) / (m.factorial : ℝ) = f m := by
      simp [f, hm]
      ring
    rw [hlim] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hmn
    have hcond : ¬ (m = 0 ∨ n < m) := by omega
    have hn_ne : (n : ℝ) ≠ 0 := by
      have : 1 ≤ n := by omega
      exact_mod_cast (by omega : n ≠ 0)
    simp only [g, hcond, ↓reduceIte]
    field_simp

end OMA.S_oeis_a356459.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a356459.main := by
  open OMA.S_oeis_a356459.Proof in
  let c : ℝ := (1 / 2 : ℝ) * ∑' m : ℕ, f m
  refine ⟨c, c_bounds.1, c_bounds.2, ?_⟩
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) c_bounds.1
  have hbound : Summable (fun m : ℕ => (2 : ℝ) / (m.factorial : ℝ)) := by
    simpa [div_eq_mul_inv] using summable_inv_factorial.mul_left (2 : ℝ)
  have htsum_lim : Tendsto (fun n : ℕ => ∑' m : ℕ, g n m) atTop (𝓝 (∑' m : ℕ, f m)) :=
    tendsto_tsum_of_dominated_convergence hbound tendsto_g
      (Eventually.of_forall norm_g_le)
  have hratio : Tendsto (fun n : ℕ => (OMA.S_oeis_a356459.a n : ℝ) /
      ((n.factorial : ℝ) * (n : ℝ) ^ 2)) atTop (𝓝 c) := by
    refine (htsum_lim.const_mul (1 / 2 : ℝ)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (a_div_eq_tsum n hn).symm
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv : Tendsto (fun n : ℕ =>
        (OMA.S_oeis_a356459.a n : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 2) / c)
        atTop (𝓝 (c / c)) := hratio.div_const c
    rw [div_self (ne_of_gt hc_pos)] at hdiv
    refine hdiv.congr fun n => ?_
    simp only [Pi.div_apply]
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity

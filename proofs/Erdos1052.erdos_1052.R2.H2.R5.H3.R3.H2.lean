import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R5.H3.R3.H2

For a fixed odd integer `c` and cardinality bound `K`, any solution `(a, S)` with `S.card ≤ K`
and `u * (∏ p ∈ S, (1 + p)) = (2 * 2 ^ a * c) * (∏ p ∈ S, p)` satisfies `a = 0` or
`(1 + 1 / 2 ^ a) * ∏ p ∈ S, (1 + p) / p = 2 * c / P`, where
`P = ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)`.
Because `1 + 1 / 2 ^ a > 1`, the rational product `∏ p ∈ S, (1 + p) / p` lies strictly below
`r = 2 * c / P`. A uniform strict gap `δ > 0` below `r` on sets of size at most `K` bounds `a`.
-/

namespace OMA.P_Erdos1052_R2_H2_R5_H3_R3_H2

open scoped BigOperators

private lemma sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

private def f (p : ℕ) : ℚ := (1 + (p : ℚ)) / (p : ℚ)

private lemma f_eq_one_add_inv {p : ℕ} (hp : 0 < p) : f p = 1 + 1 / (p : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  unfold f
  field_simp
  ring

private lemma one_le_f {p : ℕ} (hp : 0 < p) : 1 ≤ f p := by
  rw [f_eq_one_add_inv hp]
  have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
  linarith

private lemma one_le_prod_f {T : Finset ℕ} (hpos : ∀ p ∈ T, 0 < p) :
    1 ≤ ∏ p ∈ T, f p :=
  Finset.one_le_prod fun p hp => one_le_f (hpos p hp)

private lemma f_le_of_le {M p : ℕ} (hM : 0 < M) (hMp : M ≤ p) :
    f p ≤ 1 + 1 / (M : ℚ) := by
  have hp : 0 < p := lt_of_lt_of_le hM hMp
  rw [f_eq_one_add_inv hp]
  have hinv : 1 / (p : ℚ) ≤ 1 / (M : ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hM) (by exact_mod_cast hMp)
  linarith

private lemma one_add_mul_pow_le (m : ℕ) {x : ℚ} (hx : 0 ≤ x) (hm : 2 * (m : ℚ) * x ≤ 1) :
    (1 + x) ^ m ≤ 1 + 2 * (m : ℚ) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast at hm ⊢
    have hm' : 2 * (m : ℚ) * x ≤ 1 := by linarith
    have hih := ih hm'
    have hle2 : (1 + x) ^ m ≤ 2 := by linarith
    have hmx : (1 + x) ^ m * x ≤ 2 * x := mul_le_mul_of_nonneg_right hle2 hx
    rw [pow_succ]
    linarith

private lemma prod_f_le_pow {T : Finset ℕ} {M m : ℕ} (hM : 0 < M)
    (hMp : ∀ p ∈ T, M ≤ p) (hcard : T.card ≤ m) :
    ∏ p ∈ T, f p ≤ (1 + 1 / (M : ℚ)) ^ m := by
  have h1 : 1 ≤ 1 + 1 / (M : ℚ) := by
    have : (0 : ℚ) ≤ 1 / (M : ℚ) := by positivity
    linarith
  calc
    ∏ p ∈ T, f p ≤ ∏ _p ∈ T, (1 + 1 / (M : ℚ)) :=
      Finset.prod_le_prod
        (fun p hp => by
          have hp0 : 0 < p := lt_of_lt_of_le hM (hMp p hp)
          linarith [one_le_f hp0])
        (fun p hp => f_le_of_le hM (hMp p hp))
    _ = (1 + 1 / (M : ℚ)) ^ T.card := by simp
    _ ≤ (1 + 1 / (M : ℚ)) ^ m := pow_le_pow_right₀ h1 hcard

private def minBelow : ℕ → (ℕ → ℚ) → ℚ → ℚ
  | 0, _, d => d
  | n + 1, g, d => min (minBelow n g d) (if 0 < n then g n else d)

private lemma minBelow_pos (N : ℕ) (g : ℕ → ℚ) (d : ℚ) (hd : 0 < d)
    (hg : ∀ m, 0 < m → m < N → 0 < g m) : 0 < minBelow N g d := by
  induction N with
  | zero => exact hd
  | succ n ih =>
    simp only [minBelow]
    apply lt_min (ih (fun m hm hmn => hg m hm (Nat.lt_succ_of_lt hmn)))
    split_ifs with hn
    · exact hg n hn (Nat.lt_succ_self n)
    · exact hd

private lemma minBelow_le_base (N : ℕ) (g : ℕ → ℚ) (d : ℚ) : minBelow N g d ≤ d := by
  induction N with
  | zero => exact le_rfl
  | succ n ih => exact (min_le_left _ _).trans ih

private lemma minBelow_le_at (N : ℕ) (g : ℕ → ℚ) (d : ℚ) {m : ℕ} (hm0 : 0 < m) (hmN : m < N) :
    minBelow N g d ≤ g m := by
  induction N with
  | zero => omega
  | succ n ih =>
    simp only [minBelow]
    by_cases hmn : m = n
    · subst hmn
      exact (min_le_right _ _).trans (by rw [if_pos hm0])
    · exact (min_le_left _ _).trans (ih (by omega))

private theorem strict_gap_below (K : ℕ) : ∀ r : ℚ,
    ∃ δ : ℚ, 0 < δ ∧ ∀ T : Finset ℕ, T.card ≤ K → (∀ p ∈ T, 0 < p) →
      (∏ p ∈ T, f p) < r → (∏ p ∈ T, f p) ≤ r - δ := by
  classical
  induction K with
  | zero =>
    intro r
    by_cases hr : 1 < r
    · refine ⟨(r - 1) / 2, by linarith, fun T hcard _ _ => ?_⟩
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard), Finset.prod_empty]
      linarith
    · refine ⟨1, zero_lt_one, fun T hcard _ hlt => ?_⟩
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard), Finset.prod_empty] at hlt
      linarith
  | succ K ih =>
    intro r
    by_cases hr : 1 < r
    · let N : ℕ := 2 * (K + 1) + Nat.ceil (4 * ((K + 1 : ℕ) : ℚ) / (r - 1)) + 1
      have hN_pos : 0 < N := by dsimp [N]; omega
      have hNQ_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN_pos
      have hN_ge1 : 2 * ((K + 1 : ℕ) : ℚ) ≤ (N : ℚ) := by
        have hnat : 2 * (K + 1) ≤ N := by dsimp [N]; omega
        exact_mod_cast hnat
      have h2K_inv_le1 : 2 * ((K + 1 : ℕ) : ℚ) * (1 / (N : ℚ)) ≤ 1 := by
        rw [mul_one_div]
        exact (div_le_one hNQ_pos).mpr hN_ge1
      have hceil_le : 4 * ((K + 1 : ℕ) : ℚ) / (r - 1) ≤ (N : ℚ) := by
        have h1 : 4 * ((K + 1 : ℕ) : ℚ) / (r - 1) ≤
            (Nat.ceil (4 * ((K + 1 : ℕ) : ℚ) / (r - 1)) : ℚ) := Nat.le_ceil _
        have h2 : (Nat.ceil (4 * ((K + 1 : ℕ) : ℚ) / (r - 1)) : ℚ) ≤ (N : ℚ) := by
          have hnat : Nat.ceil (4 * ((K + 1 : ℕ) : ℚ) / (r - 1)) ≤ N := by dsimp [N]; omega
          exact_mod_cast hnat
        exact h1.trans h2
      have h2K_inv_ler : 2 * ((K + 1 : ℕ) : ℚ) * (1 / (N : ℚ)) ≤ (r - 1) / 2 := by
        have hr1 : 0 < r - 1 := by linarith
        have hmul : 4 * ((K + 1 : ℕ) : ℚ) ≤ (N : ℚ) * (r - 1) :=
          (div_le_iff₀ hr1).mp hceil_le
        rw [mul_one_div, div_le_div_iff₀ hNQ_pos (by norm_num : (0 : ℚ) < 2)]
        linarith
      let g : ℕ → ℚ := fun m => (ih (r / f m)).choose
      have hg_spec : ∀ m, 0 < g m ∧ ∀ U : Finset ℕ, U.card ≤ K → (∀ p ∈ U, 0 < p) →
          (∏ p ∈ U, f p) < r / f m → (∏ p ∈ U, f p) ≤ r / f m - g m :=
        fun m => (ih (r / f m)).choose_spec
      let δ : ℚ := minBelow N g ((r - 1) / 2)
      have hδ_pos : 0 < δ :=
        minBelow_pos N g ((r - 1) / 2) (by linarith) (fun m _ _ => (hg_spec m).1)
      refine ⟨δ, hδ_pos, fun T hcard hpos hlt => ?_⟩
      by_cases hall : ∀ p ∈ T, N ≤ p
      · have hpow := prod_f_le_pow hN_pos hall hcard
        have hlin := one_add_mul_pow_le (K + 1) (by positivity : (0 : ℚ) ≤ 1 / (N : ℚ)) h2K_inv_le1
        have hbase : δ ≤ (r - 1) / 2 := minBelow_le_base N g ((r - 1) / 2)
        linarith
      · obtain ⟨m, hmT, hmN⟩ : ∃ m ∈ T, m < N := by
          by_contra! h
          exact hall h
        have hm0 : 0 < m := hpos m hmT
        have hfm_ge1 : 1 ≤ f m := one_le_f hm0
        have hfm_pos : 0 < f m := by linarith
        have hsplit := Finset.mul_prod_erase T f hmT
        have hlt_div : (∏ p ∈ T.erase m, f p) < r / f m := by
          rw [lt_div_iff₀ hfm_pos]
          linarith
        have hcard_er : (T.erase m).card ≤ K := by
          have := Finset.card_erase_of_mem hmT
          omega
        have hpos_er : ∀ p ∈ T.erase m, 0 < p :=
          fun p hp => hpos p (Finset.mem_of_mem_erase hp)
        have hih_er := (hg_spec m).2 (T.erase m) hcard_er hpos_er hlt_div
        have hmul_le : f m * (∏ p ∈ T.erase m, f p) ≤ f m * (r / f m - g m) :=
          mul_le_mul_of_nonneg_left hih_er hfm_pos.le
        have hcancel : f m * (r / f m - g m) = r - f m * g m := by
          rw [mul_sub, mul_div_cancel₀ r hfm_pos.ne']
        have hgm_pos : 0 < g m := (hg_spec m).1
        have hgm_le : g m ≤ f m * g m := by nlinarith
        have hδ_le_gm : δ ≤ g m := minBelow_le_at N g ((r - 1) / 2) hm0 hmN
        linarith
    · refine ⟨1, zero_lt_one, fun T _ hpos hlt => ?_⟩
      exfalso
      linarith [one_le_prod_f hpos]

theorem main_h2 : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3.H2 := by
  intro c K hc
  let P : ℕ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hP_pos : 0 < P := Finset.prod_pos fun _ _ => by positivity
  have hc_pos : 0 < c := hc.pos
  let r : ℚ := (2 * (c : ℚ)) / (P : ℚ)
  obtain ⟨δ, hδ_pos, hgap⟩ := strict_gap_below K r
  refine ⟨Nat.ceil (r / δ), ?_⟩
  intro a S b u hcard hp heq
  by_cases ha0 : a = 0
  · omega
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  have haQ_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha_pos
  have hPQ_pos : (0 : ℚ) < (P : ℚ) := by exact_mod_cast hP_pos
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hpos : ∀ p ∈ S, 0 < p := fun p hpS => (hp p hpS).1.pos
  have hprod_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hpS => by exact_mod_cast hpos p hpS
  have hu_eq : u = (2 ^ a + 1) * P := sigma_power_two_times ha_pos hc
  rw [hu_eq] at heq
  change (2 ^ a + 1) * P * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) at heq
  have heqQ : ((2 : ℚ) ^ a + 1) * (P : ℚ) * (∏ p ∈ S, (1 + (p : ℚ))) =
      2 * ((2 : ℚ) ^ a * (c : ℚ)) * (∏ p ∈ S, (p : ℚ)) := by
    have hcast := congrArg (Nat.cast : ℕ → ℚ) heq
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_prod,
      Nat.cast_ofNat, Nat.cast_one] using hcast
  have hprod_f : (∏ p ∈ S, f p) = (∏ p ∈ S, (1 + (p : ℚ))) / (∏ p ∈ S, (p : ℚ)) := by
    unfold f
    rw [Finset.prod_div_distrib]
  have hbalQ : (1 + 1 / (2 : ℚ) ^ a) * (∏ p ∈ S, f p) = r := by
    rw [hprod_f]
    dsimp [r]
    field_simp [h2a_pos.ne', hprod_pos.ne', hPQ_pos.ne']
    linear_combination heqQ
  have hS_ge1 : 1 ≤ ∏ p ∈ S, f p := one_le_prod_f hpos
  have h2_gt1 : 1 < 1 + 1 / (2 : ℚ) ^ a := by
    have : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
    linarith
  have hS_lt_r : ∏ p ∈ S, f p < r := by
    rw [← hbalQ]
    nlinarith
  have hS_le : ∏ p ∈ S, f p ≤ r - δ := hgap S hcard hpos hS_lt_r
  have h2a_ge_a : (a : ℚ) ≤ (2 : ℚ) ^ a := by
    have hnat : a ≤ 2 ^ a := (Nat.lt_two_pow_self (n := a)).le
    exact_mod_cast hnat
  have h2_le : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (a : ℚ) := by
    have hinv : 1 / (2 : ℚ) ^ a ≤ 1 / (a : ℚ) := one_div_le_one_div_of_le haQ_pos h2a_ge_a
    linarith
  have hr_upper : r ≤ (1 + 1 / (a : ℚ)) * (r - δ) :=
    calc
      r = (1 + 1 / (2 : ℚ) ^ a) * (∏ p ∈ S, f p) := hbalQ.symm
      _ ≤ (1 + 1 / (a : ℚ)) * (r - δ) :=
        mul_le_mul h2_le hS_le (by linarith) (by positivity)
  have h1_le : (1 / (a : ℚ)) * (r - δ) ≤ r / (a : ℚ) := by
    have h1pos : (0 : ℚ) ≤ 1 / (a : ℚ) := by positivity
    have : (1 / (a : ℚ)) * (r - δ) ≤ (1 / (a : ℚ)) * r :=
      mul_le_mul_of_nonneg_left (by linarith) h1pos
    linarith [show (1 / (a : ℚ)) * r = r / (a : ℚ) by ring]
  have hδ_le_div : δ ≤ r / (a : ℚ) := by linarith
  have ha_mul_δ : δ * (a : ℚ) ≤ r := (le_div_iff₀ haQ_pos).mp hδ_le_div
  have ha_le_frac : (a : ℚ) ≤ r / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
  have ha_le_ceil : (a : ℚ) ≤ (Nat.ceil (r / δ) : ℚ) := ha_le_frac.trans (Nat.le_ceil _)
  exact_mod_cast ha_le_ceil

end OMA.P_Erdos1052_R2_H2_R5_H3_R3_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3.H2 :=
  OMA.P_Erdos1052_R2_H2_R5_H3_R3_H2.main_h2

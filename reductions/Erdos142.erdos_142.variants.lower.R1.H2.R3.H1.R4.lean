import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3

/-!
# Quasi-polynomial density-increment iteration for k-AP-free subsets

This reduction deduces the stretched-exponential upper bound on `r_k(N)` for all `k ≥ 4` from a
single-step quasi-polynomial density-increment principle on intervals `{1, ..., N}`, split between
the length-4 case (`H1`) and lengths `k ≥ 5` (`H2`).

The bridge proves unconditionally:
1. Affine pullback invariance of `k`-AP-freeness and exact intersection cardinality on subprogressions.
2. Attainment of `r_k(N)` by an extremal `k`-AP-free subset of `{1, ..., N}`.
3. The full quasi-polynomial density-increment iteration engine: starting from an extremal set of
   density `α₀`, iterating the single-step increment with loss factor `exp (A * (log (4 / α))^B)`
   at most `⌈log (4 / α₀) / log (1 + c0)⌉` times forces density above `1`, yielding
   `r_k(N) ≤ 4 * N * exp (-c * (log N)^(1 / (B + 1)))` for every `N ≥ 2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4

open Erdos142 Real

/-- Single-step quasi-polynomial density increment for 4-term arithmetic-progression-free sets. -/
def H1 : Prop :=
  ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

/-- Single-step quasi-polynomial density increment for k-AP-free sets with k at least 5. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

lemma affine_injective {a d : ℕ} (hd : 0 < d) :
    Function.Injective (fun j : ℕ => a + d * j) := by
  intro j1 j2 h
  exact Nat.mul_left_cancel hd (Nat.add_left_cancel h)

lemma isAPFree_pullback {k M a d : ℕ} {S : Finset ℕ}
    (hS : (S : Set ℕ).IsAPOfLengthFree k) (hd : 0 < d) :
    (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k ∧
      ((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card =
        (((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card := by
  have hf : Function.Injective (fun j : ℕ => a + d * j) := affine_injective hd
  constructor
  · intro t ht hAP
    obtain ⟨b, e, ht_card, ht_eq⟩ := hAP
    let u : Set ℕ := (fun j : ℕ => a + d * j) '' t
    have hu_sub : u ⊆ (S : Set ℕ) := by
      rintro y ⟨j, hj, rfl⟩
      have hj' : j ∈ (Finset.Icc 1 M).filter (fun j => a + d * j ∈ S) := ht hj
      exact (Finset.mem_filter.mp hj').2
    have hu_card : ENat.card u = (k : ℕ∞) := by
      rw [← ht_card]
      exact ENat.card_congr (Equiv.Set.image (fun j : ℕ => a + d * j) t hf).symm
    have hu_eq : u = {(a + d * b) + n • (d * e) | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext y
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [ht_eq] at hj
        rcases hj with ⟨n, hn, rfl⟩
        refine ⟨n, hn, ?_⟩
        simp only [smul_eq_mul]
        ring
      · rintro ⟨n, hn, rfl⟩
        refine ⟨b + n • e, ?_, ?_⟩
        · rw [ht_eq]
          exact ⟨n, hn, rfl⟩
        · simp only [smul_eq_mul]
          ring
    exact hS u hu_sub ⟨a + d * b, d * e, hu_card, hu_eq⟩
  · have himg :
        ((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).image (fun j => a + d * j) =
          ((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨j, ⟨hj, hmem⟩, rfl⟩
        exact ⟨⟨j, hj, rfl⟩, hmem⟩
      · rintro ⟨⟨j, hj, rfl⟩, hmem⟩
        exact ⟨j, ⟨hj, hmem⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hf]

lemma exists_extremal_apFree (k N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  let T : Set ℕ :=
    {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hne : T.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro t ht hAP
    have hEmpty : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hkpos : (0 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      exact (Set.not_isAPOfLength_empty hkpos (hEmpty ▸ hAP)).elim
  have hbdd : BddAbove T := by
    refine ⟨N, ?_⟩
    rintro m ⟨S, hS, _, rfl⟩
    have hcard : S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
    simpa [Nat.card_Icc] using hcard
  have hmem : sSup T ∈ T := Nat.sSup_mem hne hbdd
  rcases hmem with ⟨S, hS, hFree, hcard⟩
  exact ⟨S, hS, hFree, hcard⟩

lemma one_lt_log_four : (1 : ℝ) < Real.log 4 := by
  have hexp : Real.exp 1 < 4 := by
    linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
  simpa [Real.log_exp] using hlog

lemma density_increment_iterate {k : ℕ} {A B c0 : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hc0 : 0 < c0)
    (hstep :
      ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)) :
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ N : ℕ, 2 ≤ N →
        (r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by
  have hApos : 0 < A := by linarith
  have hB1pos : 0 < B + 1 := by linarith
  have h1c0 : 1 < 1 + c0 := by linarith
  have h1c0pos : 0 < 1 + c0 := by linarith
  let γ : ℝ := Real.log (1 + c0)
  have hγpos : 0 < γ := Real.log_pos h1c0
  let K : ℝ := A * (1 / γ + 1)
  have hKpos : 0 < K := by
    have : 0 < 1 / γ + 1 := by positivity
    exact mul_pos hApos this
  let ε : ℝ := 1 / (B + 1)
  have hεpos : 0 < ε := by positivity
  let c : ℝ := K ^ (-ε)
  have hcpos : 0 < c := Real.rpow_pos_of_pos hKpos (-ε)
  refine ⟨4, c, ε, by norm_num, hcpos, hεpos, ?_⟩
  intro N hN2
  obtain ⟨S0, hS0sub, hS0free, hS0card⟩ := exists_extremal_apFree k N
  rw [← hS0card]
  by_contra hle
  have hlt : 4 * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) < (S0.card : ℝ) :=
    lt_of_not_ge hle
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos hNgt1
  have hS0posR : (0 : ℝ) < (S0.card : ℝ) := by
    have hpos : 0 < 4 * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by positivity
    exact lt_trans hpos hlt
  have hS0pos : 0 < S0.card := by exact_mod_cast hS0posR
  have hS0leN : S0.card ≤ N := by
    have hle := Finset.card_le_card hS0sub
    simpa [Nat.card_Icc] using hle
  have hS0leNR : (S0.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hS0leN
  let α0 : ℝ := (S0.card : ℝ) / (N : ℝ)
  have hα0pos : 0 < α0 := div_pos hS0posR hNpos
  have h4le : (4 : ℝ) ≤ 4 * (N : ℝ) / (S0.card : ℝ) := by
    rw [le_div_iff₀ hS0posR]
    linarith
  let L0 : ℝ := Real.log (4 * (N : ℝ) / (S0.card : ℝ))
  have hlog4leL0 : Real.log 4 ≤ L0 := Real.log_le_log (by norm_num) h4le
  have h1ltL0 : (1 : ℝ) < L0 := lt_of_lt_of_le one_lt_log_four hlog4leL0
  have hL0pos : 0 < L0 := by linarith
  have h4div_lt : 4 * (N : ℝ) / (S0.card : ℝ) < Real.exp (c * Real.log (N : ℝ) ^ ε) := by
    rw [div_lt_iff₀ hS0posR]
    have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos (c * Real.log (N : ℝ) ^ ε))
    have hexp_cancel :
        4 * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) *
            Real.exp (c * Real.log (N : ℝ) ^ ε) = 4 * (N : ℝ) := by
      rw [mul_assoc, ← Real.exp_add]
      have : -c * Real.log (N : ℝ) ^ ε + c * Real.log (N : ℝ) ^ ε = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    linarith
  have hL0lt : L0 < c * Real.log (N : ℝ) ^ ε := by
    have hpos4 : 0 < 4 * (N : ℝ) / (S0.card : ℝ) := by positivity
    have := Real.log_lt_log hpos4 h4div_lt
    simpa [L0, Real.log_exp] using this
  let Lstep : ℝ := A * L0 ^ B
  have hL0lePow : L0 ≤ L0 ^ B := by
    have h1 : L0 ^ (1 : ℝ) ≤ L0 ^ B := Real.rpow_le_rpow_of_exponent_le h1ltL0.le hB
    simpa [Real.rpow_one] using h1
  have hL0leLstep : L0 ≤ Lstep := by
    calc
      L0 = 1 * L0 := (one_mul L0).symm
      _ ≤ A * L0 := mul_le_mul_of_nonneg_right hA hL0pos.le
      _ ≤ A * L0 ^ B := mul_le_mul_of_nonneg_left hL0lePow hApos.le
  have hLsteppos : 0 < Lstep := lt_of_lt_of_le hL0pos hL0leLstep
  have h4leExpLstep : (4 : ℝ) ≤ Real.exp Lstep := by
    calc
      (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp L0 := Real.exp_le_exp.mpr hlog4leL0
      _ ≤ Real.exp Lstep := Real.exp_le_exp.mpr hL0leLstep
  let T : ℕ := Nat.ceil (L0 / γ)
  have hT_le : (T : ℝ) ≤ (1 / γ + 1) * L0 := by
    have hnn : 0 ≤ L0 / γ := by positivity
    have hceil : (T : ℝ) < L0 / γ + 1 := Nat.ceil_lt_add_one hnn
    have h1 : L0 / γ + 1 ≤ L0 / γ + L0 := by linarith
    have h2 : L0 / γ + L0 = (1 / γ + 1) * L0 := by ring
    linarith
  have hTLstep : (T : ℝ) * Lstep ≤ Real.log (N : ℝ) := by
    have hL0mul : L0 * L0 ^ B = L0 ^ (B + 1) := by
      rw [Real.rpow_add hL0pos, Real.rpow_one]
      ring
    have hpow_le : L0 ^ (B + 1) ≤ (c * Real.log (N : ℝ) ^ ε) ^ (B + 1) :=
      Real.rpow_le_rpow hL0pos.le hL0lt.le hB1pos.le
    have hc_pow : c ^ (B + 1) = K⁻¹ := by
      dsimp [c, ε]
      rw [← Real.rpow_mul hKpos.le]
      have hne : B + 1 ≠ 0 := ne_of_gt hB1pos
      have hexp : -(1 / (B + 1)) * (B + 1) = -1 := by field_simp [hne]
      rw [hexp, Real.rpow_neg_one]
    have hlog_pow : (Real.log (N : ℝ) ^ ε) ^ (B + 1) = Real.log (N : ℝ) := by
      dsimp [ε]
      rw [← Real.rpow_mul hlogNpos.le]
      have hne : B + 1 ≠ 0 := ne_of_gt hB1pos
      have hexp : 1 / (B + 1) * (B + 1) = 1 := by field_simp [hne]
      rw [hexp, Real.rpow_one]
    have hrhs : (c * Real.log (N : ℝ) ^ ε) ^ (B + 1) = K⁻¹ * Real.log (N : ℝ) := by
      rw [Real.mul_rpow hcpos.le (Real.rpow_nonneg hlogNpos.le ε), hc_pow, hlog_pow]
    calc
      (T : ℝ) * Lstep ≤ ((1 / γ + 1) * L0) * (A * L0 ^ B) :=
        mul_le_mul_of_nonneg_right hT_le hLsteppos.le
      _ = K * (L0 * L0 ^ B) := by
        dsimp [K]
        ring
      _ = K * L0 ^ (B + 1) := by rw [hL0mul]
      _ ≤ K * (c * Real.log (N : ℝ) ^ ε) ^ (B + 1) :=
        mul_le_mul_of_nonneg_left hpow_le hKpos.le
      _ = K * (K⁻¹ * Real.log (N : ℝ)) := by rw [hrhs]
      _ = Real.log (N : ℝ) := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hKpos), one_mul]
  have hiter : ∀ t : ℕ, t ≤ T →
      ∃ (Nt : ℕ) (St : Finset ℕ),
        1 ≤ Nt ∧
        St ⊆ Finset.Icc 1 Nt ∧
        (St : Set ℕ).IsAPOfLengthFree k ∧
        0 < St.card ∧
        (N : ℝ) * Real.exp (-(t : ℝ) * Lstep) ≤ (Nt : ℝ) ∧
        (1 + c0) ^ t * α0 ≤ (St.card : ℝ) / (Nt : ℝ) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨N, S0, hN1, hS0sub, hS0free, hS0pos, ?_, ?_⟩
      · simp
      · simp [α0]
    | succ t ih =>
      intro ht1
      have ht : t ≤ T := Nat.le_of_succ_le ht1
      obtain ⟨Nt, St, hNt1, hStsub, hStfree, hStpos, hNtlow, hStdens⟩ := ih ht
      have hNtpos : (0 : ℝ) < (Nt : ℝ) := by exact_mod_cast (by omega : 0 < Nt)
      have hStposR : (0 : ℝ) < (St.card : ℝ) := by exact_mod_cast hStpos
      have hStleNt : St.card ≤ Nt := by
        have hle := Finset.card_le_card hStsub
        simpa [Nat.card_Icc] using hle
      have hStleNtR : (St.card : ℝ) ≤ (Nt : ℝ) := by exact_mod_cast hStleNt
      have hα0le : α0 ≤ (St.card : ℝ) / (Nt : ℝ) := by
        have hpow1 : (1 : ℝ) ≤ (1 + c0) ^ t := one_le_pow₀ h1c0.le
        calc
          α0 = 1 * α0 := (one_mul α0).symm
          _ ≤ (1 + c0) ^ t * α0 := mul_le_mul_of_nonneg_right hpow1 hα0pos.le
          _ ≤ (St.card : ℝ) / (Nt : ℝ) := hStdens
      have h4le_t : (4 : ℝ) ≤ 4 * (Nt : ℝ) / (St.card : ℝ) := by
        rw [le_div_iff₀ hStposR]
        linarith
      have hratio_le : 4 * (Nt : ℝ) / (St.card : ℝ) ≤ 4 * (N : ℝ) / (S0.card : ℝ) := by
        have h1 : 4 / ((St.card : ℝ) / (Nt : ℝ)) ≤ 4 / α0 :=
          div_le_div_of_nonneg_left (by norm_num) hα0pos hα0le
        have h2 : 4 / ((St.card : ℝ) / (Nt : ℝ)) = 4 * (Nt : ℝ) / (St.card : ℝ) := by
          field_simp [ne_of_gt hNtpos, ne_of_gt hStposR]
        have h3 : 4 / α0 = 4 * (N : ℝ) / (S0.card : ℝ) := by
          dsimp [α0]
          field_simp [ne_of_gt hNpos, ne_of_gt hS0posR]
        linarith
      have hlogt_nonneg : 0 ≤ Real.log (4 * (Nt : ℝ) / (St.card : ℝ)) := by
        have h1 : (1 : ℝ) ≤ 4 * (Nt : ℝ) / (St.card : ℝ) := by linarith
        exact Real.log_nonneg h1
      have hlogt_le : Real.log (4 * (Nt : ℝ) / (St.card : ℝ)) ≤ L0 :=
        Real.log_le_log (by positivity) hratio_le
      have hstep_le :
          A * Real.log (4 * (Nt : ℝ) / (St.card : ℝ)) ^ B ≤ Lstep := by
        have hpow := Real.rpow_le_rpow hlogt_nonneg hlogt_le (by linarith : (0 : ℝ) ≤ B)
        exact mul_le_mul_of_nonneg_left hpow hApos.le
      have hexp_le :
          Real.exp (A * Real.log (4 * (Nt : ℝ) / (St.card : ℝ)) ^ B) ≤ Real.exp Lstep :=
        Real.exp_le_exp.mpr hstep_le
      have ht1R : ((t + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht1
      have hstep_bound : ((t : ℝ) + 1) * Lstep ≤ Real.log (N : ℝ) := by
        have h1 : ((t : ℝ) + 1) * Lstep ≤ (T : ℝ) * Lstep := by
          have : (t : ℝ) + 1 ≤ (T : ℝ) := by simpa [Nat.cast_add, Nat.cast_one] using ht1R
          exact mul_le_mul_of_nonneg_right this hLsteppos.le
        exact h1.trans hTLstep
      have hexp_le_Nt : Real.exp Lstep ≤ (Nt : ℝ) := by
        have h1 : Real.exp (((t : ℝ) + 1) * Lstep) ≤ (N : ℝ) := by
          calc
            Real.exp (((t : ℝ) + 1) * Lstep) ≤ Real.exp (Real.log (N : ℝ)) :=
              Real.exp_le_exp.mpr hstep_bound
            _ = (N : ℝ) := Real.exp_log hNpos
        have h2 : Real.exp Lstep ≤ (N : ℝ) * Real.exp (-(t : ℝ) * Lstep) := by
          have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(t : ℝ) * Lstep)).le
          have hadd :
              Real.exp (((t : ℝ) + 1) * Lstep) * Real.exp (-(t : ℝ) * Lstep) = Real.exp Lstep := by
            rw [← Real.exp_add]
            congr 1
            ring
          linarith
        exact h2.trans hNtlow
      have hNt2 : 2 ≤ Nt := by
        have h4leNt : (4 : ℝ) ≤ (Nt : ℝ) := h4leExpLstep.trans hexp_le_Nt
        have h4nat : 4 ≤ Nt := by exact_mod_cast h4leNt
        omega
      have hcond :
          Real.exp (A * Real.log (4 * (Nt : ℝ) / (St.card : ℝ)) ^ B) ≤ (Nt : ℝ) :=
        hexp_le.trans hexp_le_Nt
      obtain ⟨a, d, M, hd, hM1, _, hMlow, hMdens⟩ :=
        hstep Nt St hNt2 hStsub hStfree hStpos hcond
      let Snext : Finset ℕ := (Finset.Icc 1 M).filter (fun j => a + d * j ∈ St)
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hSnext_sub : Snext ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
      have hSnext_free : (Snext : Set ℕ).IsAPOfLengthFree k := (isAPFree_pullback hStfree hd).1
      have hSnext_posR : (0 : ℝ) < (Snext.card : ℝ) := by
        have hpos : 0 < (1 + c0) * ((St.card : ℝ) / (Nt : ℝ)) * (M : ℝ) := by positivity
        exact lt_of_lt_of_le hpos hMdens
      have hSnext_pos : 0 < Snext.card := by exact_mod_cast hSnext_posR
      have hM_iter_low : (N : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ) * Lstep) ≤ (M : ℝ) := by
        have h1 :
            (N : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ) * Lstep) =
              ((N : ℝ) * Real.exp (-(t : ℝ) * Lstep)) / Real.exp Lstep := by
          rw [eq_div_iff (Real.exp_pos Lstep).ne', mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring
        have h2 :
            ((N : ℝ) * Real.exp (-(t : ℝ) * Lstep)) / Real.exp Lstep ≤
              (Nt : ℝ) / Real.exp Lstep :=
          div_le_div_of_nonneg_right hNtlow (Real.exp_pos Lstep).le
        have h3 :
            (Nt : ℝ) / Real.exp Lstep ≤
              (Nt : ℝ) / Real.exp (A * Real.log (4 * (Nt : ℝ) / (St.card : ℝ)) ^ B) :=
          div_le_div_of_nonneg_left hNtpos.le (Real.exp_pos _) hexp_le
        linarith
      have hSnext_dens : (1 + c0) ^ (t + 1) * α0 ≤ (Snext.card : ℝ) / (M : ℝ) := by
        have hdiv : (1 + c0) * ((St.card : ℝ) / (Nt : ℝ)) ≤ (Snext.card : ℝ) / (M : ℝ) :=
          (le_div_iff₀ hMpos).mpr hMdens
        calc
          (1 + c0) ^ (t + 1) * α0 = (1 + c0) * ((1 + c0) ^ t * α0) := by
            rw [pow_succ']
            ring
          _ ≤ (1 + c0) * ((St.card : ℝ) / (Nt : ℝ)) :=
            mul_le_mul_of_nonneg_left hStdens h1c0pos.le
          _ ≤ (Snext.card : ℝ) / (M : ℝ) := hdiv
      exact ⟨M, Snext, hM1, hSnext_sub, hSnext_free, hSnext_pos, hM_iter_low, hSnext_dens⟩
  obtain ⟨NT, ST, hNT1, hSTsub, _, _, _, hSTdens⟩ := hiter T le_rfl
  have hNTpos : (0 : ℝ) < (NT : ℝ) := by exact_mod_cast (by omega : 0 < NT)
  have hSTleNT : ST.card ≤ NT := by
    have hle := Finset.card_le_card hSTsub
    simpa [Nat.card_Icc] using hle
  have hSTdens_le_one : (ST.card : ℝ) / (NT : ℝ) ≤ 1 := by
    rw [div_le_one hNTpos]
    exact_mod_cast hSTleNT
  have hL0_le_Tγ : L0 ≤ (T : ℝ) * γ := by
    have hceil : L0 / γ ≤ (T : ℝ) := Nat.le_ceil (L0 / γ)
    exact (div_le_iff₀ hγpos).mp hceil
  have h4div_le_pow : 4 / α0 ≤ (1 + c0) ^ T := by
    have h4eq : 4 / α0 = 4 * (N : ℝ) / (S0.card : ℝ) := by
      dsimp [α0]
      field_simp [ne_of_gt hNpos, ne_of_gt hS0posR]
    have hpow_eq : (1 + c0) ^ T = Real.exp ((T : ℝ) * γ) := by
      dsimp [γ]
      rw [← Real.log_pow, Real.exp_log (pow_pos h1c0pos T)]
    rw [h4eq, hpow_eq]
    calc
      4 * (N : ℝ) / (S0.card : ℝ) = Real.exp L0 := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((T : ℝ) * γ) := Real.exp_le_exp.mpr hL0_le_Tγ
  have h4_le_dens : (4 : ℝ) ≤ (ST.card : ℝ) / (NT : ℝ) := by
    calc
      (4 : ℝ) = (4 / α0) * α0 := by field_simp [ne_of_gt hα0pos]
      _ ≤ (1 + c0) ^ T * α0 := mul_le_mul_of_nonneg_right h4div_le_pow hα0pos.le
      _ ≤ (ST.card : ℝ) / (NT : ℝ) := hSTdens
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3.H1 := by
  intro h4 hge5 k hk
  by_cases hk4 : k = 4
  · subst hk4
    obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := h4
    exact density_increment_iterate hA hB hc0 hstep
  · obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := hge5 k (by omega)
    exact density_increment_iterate hA hB hc0 hstep

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4

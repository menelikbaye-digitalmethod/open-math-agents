import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R3 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1
-- Credit: @joshuadc11

/-!
# Reduction of the dense 4-AP-free covering step via Behrend shift covering

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1.H1` to:
1. `H1`: Behrend's 1946 lower bound `r_3(N) ≥ N * exp(-C * sqrt(log N))`.
2. `H2`: The super-Behrend dense regime `|S| > N * exp(-C * sqrt(log N))`.

The bridge argument proves by elementary double counting of translates and greedy peeling
that any subset `S ⊆ [1, N]` (without even using 4-AP-freeness) can be covered by at most
`⌈((2N + 1) / |B₀|) * log(|S| + 1)⌉` translates of any nonempty 3-AP-free set `B₀ ⊆ [1, N]`.
Combined with `H1`, this settles all sets `S` with `|S| ≤ N * exp(-3 * C * sqrt(log N))`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3

open Erdos142 Filter

/-- Behrend's lower bound on the three-term progression extremal number. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (Erdos142.r 3 N : ℝ)

/-- Covering bound for four-term-progression-free sets above the Behrend density threshold. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ D : ℝ, 2 ≤ D ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree 4 → N < S.card ^ 2 →
      (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) < (S.card : ℝ) →
      ∃ (q : ℕ) (B : Fin q → Finset ℕ),
        S ⊆ Finset.univ.biUnion B ∧
        (∀ i, B i ⊆ Finset.Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
        (q : ℝ) ^ 2 * S.card ≤ D ^ 3 * N

/-- Intersecting a subset of `[1, N]` with a translate of a 3-AP-free set yields a 3-AP-free subset. -/
lemma three_free_shift_filter (B₀ R : Finset ℕ) (N t : ℕ)
    (hB₀ : (B₀ : Set ℕ).IsAPOfLengthFree 3) :
    ((R.filter fun x => t ≤ x + N ∧ x + N - t ∈ B₀ : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a, d, hd, hap⟩
  refine OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide) hB₀
    ⟨a + N - t, d, hd, ?_⟩
  intro i hi
  have hmem := hap i hi
  simp only [Finset.mem_filter] at hmem
  have h0 := hap 0 (by decide)
  simp only [Finset.mem_filter, zero_mul, add_zero] at h0
  have hle : t ≤ a + N := h0.2.1
  have heq : a + N - t + i * d = a + i * d + N - t := by omega
  rw [heq]
  exact hmem.2.2

/-- Double counting translates of `B₀` over `t ∈ [0, 2N]` intersecting `R`. -/
lemma sum_card_shift_filter (B₀ R : Finset ℕ) (N : ℕ)
    (hB₀ : B₀ ⊆ Finset.Icc 1 N) (hR : R ⊆ Finset.Icc 1 N) :
    ∑ t ∈ Finset.Icc 0 (2 * N),
      (R.filter fun x => t ≤ x + N ∧ x + N - t ∈ B₀).card = R.card * B₀.card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    ∑ x ∈ R, ∑ t ∈ Finset.Icc 0 (2 * N), (if t ≤ x + N ∧ x + N - t ∈ B₀ then 1 else 0)
        = ∑ x ∈ R, ((Finset.Icc 0 (2 * N)).filter fun t => t ≤ x + N ∧ x + N - t ∈ B₀).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.card_filter]
    _ = ∑ _x ∈ R, B₀.card := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxIcc := Finset.mem_Icc.mp (hR hx)
          refine (Finset.card_bij (fun b _ => x + N - b) ?_ ?_ ?_).symm
          · intro b hb
            have hbIcc := Finset.mem_Icc.mp (hB₀ hb)
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            refine ⟨by omega, ?_⟩
            have : x + N - (x + N - b) = b := by omega
            rwa [this]
          · intro b₁ hb₁ b₂ hb₂ heq
            have hb₁Icc := Finset.mem_Icc.mp (hB₀ hb₁)
            have hb₂Icc := Finset.mem_Icc.mp (hB₀ hb₂)
            omega
          · intro t ht
            obtain ⟨_, ht1, ht2⟩ := Finset.mem_filter.mp ht
            refine ⟨x + N - t, ht2, ?_⟩
            have hbIcc := Finset.mem_Icc.mp (hB₀ ht2)
            omega
    _ = R.card * B₀.card := by simp [Finset.sum_const, smul_eq_mul]

/-- Pigeonhole produces a translate capturing at least `|R| * |B₀| / (2N + 1)` elements. -/
lemma exists_good_shift (B₀ R : Finset ℕ) (N : ℕ)
    (hB₀ : B₀ ⊆ Finset.Icc 1 N) (hR : R ⊆ Finset.Icc 1 N) :
    ∃ t ∈ Finset.Icc 0 (2 * N),
      R.card * B₀.card ≤
        (2 * N + 1) * (R.filter fun x => t ≤ x + N ∧ x + N - t ∈ B₀).card := by
  by_contra hnone
  simp only [Finset.mem_Icc, not_exists, not_and, not_le] at hnone
  have hsum := sum_card_shift_filter B₀ R N hB₀ hR
  have hlt : (2 * N + 1) * (R.card * B₀.card) <
      ∑ t ∈ Finset.Icc 0 (2 * N), R.card * B₀.card := by
    calc
      (2 * N + 1) * (R.card * B₀.card)
          = (2 * N + 1) * ∑ t ∈ Finset.Icc 0 (2 * N),
              (R.filter fun x => t ≤ x + N ∧ x + N - t ∈ B₀).card := by rw [hsum]
      _ = ∑ t ∈ Finset.Icc 0 (2 * N),
            (2 * N + 1) * (R.filter fun x => t ≤ x + N ∧ x + N - t ∈ B₀).card := by
            rw [Finset.mul_sum]
      _ < ∑ _t ∈ Finset.Icc 0 (2 * N), R.card * B₀.card := by
            refine Finset.sum_lt_sum (fun t ht => (hnone t (Finset.mem_Icc.mp ht)).le)
              ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩,
                hnone 0 ⟨le_rfl, Nat.zero_le _⟩⟩
  have hconst : ∑ _t ∈ Finset.Icc 0 (2 * N), R.card * B₀.card =
      (2 * N + 1) * (R.card * B₀.card) := by
    simp [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  omega

/-- Greedy shift peeling leaves a remainder of size at most `|S| * (1 - |B₀| / (2N + 1))^q`. -/
lemma greedy_shift_peel (B₀ S : Finset ℕ) (N : ℕ)
    (hB₀ : B₀ ⊆ Finset.Icc 1 N) (hB₀free : (B₀ : Set ℕ).IsAPOfLengthFree 3)
    (hS : S ⊆ Finset.Icc 1 N) :
    ∀ q : ℕ, ∃ (R : Finset ℕ) (B : Fin q → Finset ℕ),
      R ⊆ S ∧ S ⊆ R ∪ Finset.univ.biUnion B ∧
      (∀ i, B i ⊆ Finset.Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (R.card : ℝ) ≤ (S.card : ℝ) * (1 - (B₀.card : ℝ) / (2 * (N : ℝ) + 1)) ^ q
  | 0 => by
      refine ⟨S, Fin.elim0, Finset.Subset.rfl, Finset.subset_union_left, ?_, by simp⟩
      intro i
      exact Fin.elim0 i
  | q + 1 => by
      obtain ⟨R, B, hRS, hcov, hB, hbound⟩ :=
        greedy_shift_peel B₀ S N hB₀ hB₀free hS q
      have hRIcc : R ⊆ Finset.Icc 1 N := hRS.trans hS
      obtain ⟨t, -, ht⟩ := exists_good_shift B₀ R N hB₀ hRIcc
      let A := R.filter fun x => t ≤ x + N ∧ x + N - t ∈ B₀
      have hAR : A ⊆ R := Finset.filter_subset _ _
      have hAIcc : A ⊆ Finset.Icc 1 N := hAR.trans hRIcc
      have hAfree : (A : Set ℕ).IsAPOfLengthFree 3 := three_free_shift_filter B₀ R N t hB₀free
      refine ⟨R \ A, Fin.snoc B A, (Finset.sdiff_subset).trans hRS, ?_, ?_, ?_⟩
      · intro x hx
        have hxs := hcov hx
        rcases Finset.mem_union.mp hxs with hxR | hxU
        · by_cases hxA : x ∈ A
          · refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨Fin.last q, Finset.mem_univ _, ?_⟩))
            simpa using hxA
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxR, hxA⟩))
        · obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hxU
          refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i.castSucc, Finset.mem_univ _, ?_⟩))
          simpa using hxi
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using ⟨hAIcc, hAfree⟩
        · intro j
          simpa using hB j
      · have hden : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
        have hcard_sdiff : ((R \ A).card : ℝ) = (R.card : ℝ) - (A.card : ℝ) := by
          have h1 : (R \ A).card = R.card - (A ∩ R).card := Finset.card_sdiff
          rw [Finset.inter_eq_left.mpr hAR] at h1
          have hle : A.card ≤ R.card := Finset.card_mono hAR
          zify [hle] at h1 ⊢
          exact_mod_cast h1
        have htR : (R.card : ℝ) * (B₀.card : ℝ) ≤ (2 * (N : ℝ) + 1) * (A.card : ℝ) := by
          exact_mod_cast ht
        have hstep : ((R \ A).card : ℝ) ≤
            (R.card : ℝ) * (1 - (B₀.card : ℝ) / (2 * (N : ℝ) + 1)) := by
          rw [hcard_sdiff]
          have hdiv : (R.card : ℝ) * ((B₀.card : ℝ) / (2 * (N : ℝ) + 1)) ≤ (A.card : ℝ) := by
            rw [← mul_div_assoc, div_le_iff₀ hden]
            linarith
          linarith
        have hfac : 0 ≤ 1 - (B₀.card : ℝ) / (2 * (N : ℝ) + 1) := by
          have hB₀le : B₀.card ≤ N := by
            calc
              B₀.card ≤ (Finset.Icc 1 N).card := Finset.card_mono hB₀
              _ = N := by rw [Nat.card_Icc]; omega
          have hB₀leR : (B₀.card : ℝ) ≤ 2 * (N : ℝ) + 1 := by
            have : (B₀.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hB₀le
            linarith
          have : (B₀.card : ℝ) / (2 * (N : ℝ) + 1) ≤ 1 := (div_le_one hden).mpr hB₀leR
          linarith
        calc
          ((R \ A).card : ℝ) ≤ (R.card : ℝ) * (1 - (B₀.card : ℝ) / (2 * (N : ℝ) + 1)) := hstep
          _ ≤ ((S.card : ℝ) * (1 - (B₀.card : ℝ) / (2 * (N : ℝ) + 1)) ^ q) *
                (1 - (B₀.card : ℝ) / (2 * (N : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hbound hfac
          _ = (S.card : ℝ) * (1 - (B₀.card : ℝ) / (2 * (N : ℝ) + 1)) ^ (q + 1) := by
              rw [pow_succ]; ring

/-- Any `S ⊆ [1, N]` is covered by `⌈((2N + 1) / |B₀|) * log(|S| + 1)⌉` 3-AP-free translates of `B₀`. -/
lemma shift_cover_of_three_free (B₀ S : Finset ℕ) (N : ℕ)
    (hB₀ : B₀ ⊆ Finset.Icc 1 N) (hB₀free : (B₀ : Set ℕ).IsAPOfLengthFree 3)
    (hB₀pos : 0 < B₀.card) (hS : S ⊆ Finset.Icc 1 N) :
    ∃ (q : ℕ) (B : Fin q → Finset ℕ),
      S ⊆ Finset.univ.biUnion B ∧
      (∀ i, B i ⊆ Finset.Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (q : ℝ) ≤ ((2 * (N : ℝ) + 1) / (B₀.card : ℝ)) * Real.log ((N : ℝ) + 1) + 1 := by
  let q : ℕ := Nat.ceil (((2 * (N : ℝ) + 1) / (B₀.card : ℝ)) * Real.log ((S.card : ℝ) + 1))
  obtain ⟨R, B, -, hcov, hB, hbound⟩ := greedy_shift_peel B₀ S N hB₀ hB₀free hS q
  have hB₀posR : (0 : ℝ) < (B₀.card : ℝ) := by exact_mod_cast hB₀pos
  have hden : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  let α : ℝ := (B₀.card : ℝ) / (2 * (N : ℝ) + 1)
  have hαpos : 0 < α := div_pos hB₀posR hden
  have hR0 : R = ∅ := by
    by_contra hne
    have hRpos : (1 : ℝ) ≤ (R.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hSpos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
    have hqge : ((2 * (N : ℝ) + 1) / (B₀.card : ℝ)) * Real.log ((S.card : ℝ) + 1) ≤ (q : ℝ) :=
      Nat.le_ceil _
    have hqα : Real.log ((S.card : ℝ) + 1) ≤ (q : ℝ) * α := by
      have hm := mul_le_mul_of_nonneg_right hqge hαpos.le
      have hcan : ((2 * (N : ℝ) + 1) / (B₀.card : ℝ) * Real.log ((S.card : ℝ) + 1)) * α =
          Real.log ((S.card : ℝ) + 1) := by
        dsimp [α]
        field_simp
      linarith
    have hexp_le : Real.exp (-(q : ℝ) * α) ≤ ((S.card : ℝ) + 1)⁻¹ := by
      rw [← Real.exp_log hSpos, inv_eq_one_div, one_div, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      linarith
    have h1sub : 1 - α ≤ Real.exp (-α) := by
      have := Real.add_one_le_exp (-α)
      linarith
    have h1sub_nonneg : 0 ≤ 1 - α := by
      have hB₀le : B₀.card ≤ N := by
        calc
          B₀.card ≤ (Finset.Icc 1 N).card := Finset.card_mono hB₀
          _ = N := by rw [Nat.card_Icc]; omega
      have hB₀leR : (B₀.card : ℝ) ≤ 2 * (N : ℝ) + 1 := by
        have : (B₀.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hB₀le
        linarith
      have : α ≤ 1 := (div_le_one hden).mpr hB₀leR
      linarith
    have hpow_le : (1 - α) ^ q ≤ Real.exp (-(q : ℝ) * α) := by
      calc
        (1 - α) ^ q ≤ (Real.exp (-α)) ^ q := pow_le_pow_left₀ h1sub_nonneg h1sub q
        _ = Real.exp ((q : ℝ) * (-α)) := (Real.exp_nat_mul (-α) q).symm
        _ = Real.exp (-(q : ℝ) * α) := by ring_nf
    have hRlt : (R.card : ℝ) < 1 := by
      calc
        (R.card : ℝ) ≤ (S.card : ℝ) * (1 - α) ^ q := hbound
        _ ≤ (S.card : ℝ) * ((S.card : ℝ) + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left (hpow_le.trans hexp_le) (Nat.cast_nonneg _)
        _ < 1 := by
            rw [← div_eq_mul_inv, div_lt_one hSpos]
            linarith
    linarith
  have hcov' : S ⊆ Finset.univ.biUnion B := by
    simpa [hR0] using hcov
  refine ⟨q, B, hcov', hB, ?_⟩
  have hSle : S.card ≤ N := by
    calc
      S.card ≤ (Finset.Icc 1 N).card := Finset.card_mono hS
      _ = N := by rw [Nat.card_Icc]; omega
  have hSlog : Real.log ((S.card : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) := by
    apply Real.log_le_log (by positivity)
    have : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hSle
    linarith
  have hceil : (q : ℝ) < ((2 * (N : ℝ) + 1) / (B₀.card : ℝ)) * Real.log ((S.card : ℝ) + 1) + 1 := by
    apply Nat.ceil_lt_add_one
    have : 0 ≤ Real.log ((S.card : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) S.card])
    positivity
  have hfac : 0 ≤ (2 * (N : ℝ) + 1) / (B₀.card : ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_left hSlog hfac]

/-- Asymptotic tail estimate: `((2N + 1)/(N exp(-Ct)) log(N+1) + 1)^2 * (N exp(-3Ct)) ≤ 8N` eventually. -/
lemma eventually_shift_cost_le {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (((2 * (N : ℝ) + 1) / ((N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))))) *
        Real.log ((N : ℝ) + 1) + 1) ^ 2 *
        ((N : ℝ) * Real.exp (-3 * C * Real.sqrt (Real.log (N : ℝ)))) ≤ 8 * (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => by
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlog.eventually_ge_atTop (max b 0 ^ 2))
      refine ⟨M, fun N hN => ?_⟩
      calc
        b ≤ max b 0 := le_max_left _ _
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
        _ ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_le_sqrt (hM N hN)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hsqrt.eventually_ge_atTop (max 1 (960 / C ^ 5))] with N hN2 ht
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  let t : ℝ := Real.sqrt (Real.log (N : ℝ))
  have ht1 : 1 ≤ t := (le_max_left 1 (960 / C ^ 5)).trans ht
  have htbig : 960 / C ^ 5 ≤ t := (le_max_right 1 (960 / C ^ 5)).trans ht
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have ht2 : Real.log (N : ℝ) = t ^ 2 := (Real.sq_sqrt hlog0).symm
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ 1 + t ^ 2 := by
    have hle : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
    have hlog_le : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by positivity) hle
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    rw [Real.log_mul (by norm_num) hNpos.ne', ht2] at hlog_le
    linarith
  have hexp_pos : 0 < Real.exp (C * t) := Real.exp_pos _
  have hexp_ge1 : 1 ≤ Real.exp (C * t) := Real.one_le_exp (by positivity)
  have hdivN : (2 * (N : ℝ) + 1) / ((N : ℝ) * Real.exp (-C * t)) ≤ 3 * Real.exp (C * t) := by
    rw [show -C * t = -(C * t) by ring, Real.exp_neg, ← div_eq_mul_inv, div_div_eq_mul_div,
      div_le_iff₀ hNpos]
    have h1 : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by linarith
    have h2 : (2 * (N : ℝ) + 1) * Real.exp (C * t) ≤ 3 * (N : ℝ) * Real.exp (C * t) :=
      mul_le_mul_of_nonneg_right h1 hexp_pos.le
    linarith
  have hlogN1_nonneg : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hq : ((2 * (N : ℝ) + 1) / ((N : ℝ) * Real.exp (-C * t))) * Real.log ((N : ℝ) + 1) + 1 ≤
      4 * Real.exp (C * t) * (1 + t ^ 2) := by
    have hm1 : ((2 * (N : ℝ) + 1) / ((N : ℝ) * Real.exp (-C * t))) * Real.log ((N : ℝ) + 1) ≤
        (3 * Real.exp (C * t)) * (1 + t ^ 2) :=
      mul_le_mul hdivN hlogN1 hlogN1_nonneg (by positivity)
    have h1le : 1 ≤ Real.exp (C * t) * (1 + t ^ 2) := by nlinarith
    linarith
  have hpoly : 2 * (1 + t ^ 2) ^ 2 ≤ Real.exp (C * t) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ C * t) 6
    have hterm : (C * t) ^ 5 / (Nat.factorial 5 : ℝ) ≤
        ∑ i ∈ Finset.range 6, (C * t) ^ i / (Nat.factorial i : ℝ) := by
      refine Finset.single_le_sum (f := fun i => (C * t) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by decide : 5 < 6))
    have hfact5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num
    have hCt5 : (C * t) ^ 5 / 120 ≤ Real.exp (C * t) := by
      rw [← hfact5]
      exact hterm.trans hsum
    have h960 : 960 ≤ C ^ 5 * t := by
      have := mul_le_mul_of_nonneg_left htbig (pow_pos hC 5).le
      rwa [mul_div_cancel₀ _ (pow_pos hC 5).ne'] at this
    have ht4 : 8 * t ^ 4 ≤ (C * t) ^ 5 / 120 := by
      have h1 : 960 * t ^ 4 ≤ (C ^ 5 * t) * t ^ 4 :=
        mul_le_mul_of_nonneg_right h960 (by positivity)
      have h2 : (C ^ 5 * t) * t ^ 4 = (C * t) ^ 5 := by ring
      linarith
    have hsq : 2 * (1 + t ^ 2) ^ 2 ≤ 8 * t ^ 4 := by
      have : 1 ≤ t ^ 2 := by nlinarith
      nlinarith
    exact hsq.trans (ht4.trans hCt5)
  have hqpos : 0 ≤ ((2 * (N : ℝ) + 1) / ((N : ℝ) * Real.exp (-C * t))) * Real.log ((N : ℝ) + 1) + 1 := by
    positivity
  have hsq_le : (((2 * (N : ℝ) + 1) / ((N : ℝ) * Real.exp (-C * t))) * Real.log ((N : ℝ) + 1) + 1) ^ 2 ≤
      (4 * Real.exp (C * t) * (1 + t ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hqpos hq 2
  have hexp_mul : Real.exp (C * t) ^ 2 * Real.exp (-3 * C * t) = Real.exp (-C * t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  calc
    (((2 * (N : ℝ) + 1) / ((N : ℝ) * Real.exp (-C * t))) * Real.log ((N : ℝ) + 1) + 1) ^ 2 *
        ((N : ℝ) * Real.exp (-3 * C * t))
        ≤ (4 * Real.exp (C * t) * (1 + t ^ 2)) ^ 2 * ((N : ℝ) * Real.exp (-3 * C * t)) :=
          mul_le_mul_of_nonneg_right hsq_le (by positivity)
    _ = (16 * (1 + t ^ 2) ^ 2) * (Real.exp (C * t) ^ 2 * Real.exp (-3 * C * t)) * (N : ℝ) := by
          ring
    _ = (16 * (1 + t ^ 2) ^ 2) * Real.exp (-C * t) * (N : ℝ) := by rw [hexp_mul]
    _ ≤ (8 * Real.exp (C * t)) * Real.exp (-C * t) * (N : ℝ) := by
          have h16 : 16 * (1 + t ^ 2) ^ 2 ≤ 8 * Real.exp (C * t) := by linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le) hNpos.le
    _ = 8 * (Real.exp (C * t) * Real.exp (-C * t)) * (N : ℝ) := by ring
    _ = 8 * (N : ℝ) := by
          rw [← Real.exp_add, show C * t + -C * t = 0 by ring, Real.exp_zero, mul_one]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨C, hC, hbehrend⟩ := h1
  obtain ⟨D, hD, hdense⟩ := h2 (3 * C) (by positivity)
  refine ⟨D, hD, ?_⟩
  filter_upwards [hbehrend, hdense, eventually_shift_cost_le hC, eventually_ge_atTop (1 : ℕ)] with
    N hbeh hden hcost hN1
  intro S hS hfree4 hNlt
  by_cases hbig : (N : ℝ) * Real.exp (-(3 * C) * Real.sqrt (Real.log (N : ℝ))) < (S.card : ℝ)
  · exact hden S hS hfree4 hNlt hbig
  · have hS_le : (S.card : ℝ) ≤ (N : ℝ) * Real.exp (-3 * C * Real.sqrt (Real.log (N : ℝ))) := by
      have := le_of_not_gt hbig
      simpa [neg_mul] using this
    obtain ⟨B₀, hB₀, hB₀free, hB₀card⟩ :=
      OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (k := 3) (by decide) N
    have hB₀pos : 0 < B₀.card := by
      rw [hB₀card]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hposR : (0 : ℝ) < (Erdos142.r 3 N : ℝ) := lt_of_lt_of_le (by positivity) hbeh
      exact_mod_cast hposR
    obtain ⟨q, B, hcov, hB, hqle⟩ := shift_cover_of_three_free B₀ S N hB₀ hB₀free hB₀pos hS
    refine ⟨q, B, hcov, hB, ?_⟩
    have hB₀ge : (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (B₀.card : ℝ) := by
      rw [hB₀card]
      exact hbeh
    have hdiv_le : (2 * (N : ℝ) + 1) / (B₀.card : ℝ) ≤
        (2 * (N : ℝ) + 1) / ((N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ)))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hB₀ge
    have hlogN1 : 0 ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1])
    have hq_upper : (q : ℝ) ≤
        ((2 * (N : ℝ) + 1) / ((N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))))) *
          Real.log ((N : ℝ) + 1) + 1 := by
      have := mul_le_mul_of_nonneg_right hdiv_le hlogN1
      linarith
    have hqsq : (q : ℝ) ^ 2 ≤
        (((2 * (N : ℝ) + 1) / ((N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))))) *
          Real.log ((N : ℝ) + 1) + 1) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg q) hq_upper 2
    have hprod : (q : ℝ) ^ 2 * (S.card : ℝ) ≤ 8 * (N : ℝ) := by
      calc
        (q : ℝ) ^ 2 * (S.card : ℝ)
            ≤ (((2 * (N : ℝ) + 1) / ((N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))))) *
                Real.log ((N : ℝ) + 1) + 1) ^ 2 *
                ((N : ℝ) * Real.exp (-3 * C * Real.sqrt (Real.log (N : ℝ)))) :=
              mul_le_mul hqsq hS_le (Nat.cast_nonneg _) (by positivity)
        _ ≤ 8 * (N : ℝ) := hcost
    have hD8 : (8 : ℝ) ≤ D ^ 3 := by
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ D ^ 3 := pow_le_pow_left₀ (by norm_num) hD 3
    exact hprod.trans (mul_le_mul_of_nonneg_right hD8 (Nat.cast_nonneg N))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3

import OMAReductions.R_Erdos1072_erdos_1072_parts_ii_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Wilson

/-!
# Reduction of Erdős Problem 1072 (ii) Core (`R2.H2.R1`)

Reduces `OMA.R_Erdos1072_erdos_1072_parts_ii_R2.H2` by proving inside `main`:
1. Wilson characterization: for any prime `p` and `K : ℕ`, `p < K * Erdos1072.f p` iff
   `∀ k : ℕ, K * k ≤ p → (k ! : ZMod p) ≠ -1` (and `p = 2` never satisfies this).
2. Relative-density-1 diagonalization: relative-density-0 bounds on exceptional primes
   `{p < N | p.Prime ∧ p < K * Erdos1072.f p}` yield a density-1 prime subset `P` on which
   `M * Erdos1072.f p ≤ p` eventually for every `M`.
3. Chebyshev prime-counting lower bound: `N ≤ 8 * #{p < N | p.Prime} * Real.log N` for large `N`.

This reduces `R2.H2` to two symmetric, cleared-denominator `o(N / log N)` bounds on the
exceptional primes split by `p % 4 = 1` (`H1`) and `p % 4 = 3` (`H2`).
-/

namespace OMA.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R1

open Nat Filter Finset Set
open scoped Topology Classical

private lemma congruence_iff {p n : ℕ} :
    n ! + 1 ≡ 0 [MOD p] ↔ (n ! : ZMod p) = -1 := by
  rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one]
  exact eq_neg_iff_add_eq_zero.symm

private lemma wilsons_mem {p : ℕ} (hp : p.Prime) :
    p - 1 ∈ {n | n ! + 1 ≡ 0 [MOD p]} := by
  let : Fact p.Prime := ⟨hp⟩
  exact congruence_iff.mpr (ZMod.wilsons_lemma p)

private lemma factorial_f_eq_neg_one {p : ℕ} (hp : p.Prime) :
    ((Erdos1072.f p)! : ZMod p) = -1 := by
  have hne : {n | n ! + 1 ≡ 0 [MOD p]}.Nonempty := ⟨p - 1, wilsons_mem hp⟩
  exact congruence_iff.mp (Nat.sInf_mem hne)

private lemma lt_mul_f_iff {p K : ℕ} (hp : p.Prime) :
    p < K * Erdos1072.f p ↔ ∀ k : ℕ, K * k ≤ p → (k ! : ZMod p) ≠ -1 := by
  constructor
  · intro hlt k hk hfac
    have hk_lt : k < Erdos1072.f p := by
      by_contra! hge
      have h1 : K * Erdos1072.f p ≤ K * k := Nat.mul_le_mul_left K hge
      omega
    have hmem : k ∈ {n | n ! + 1 ≡ 0 [MOD p]} := congruence_iff.mpr hfac
    exact (not_le_of_gt hk_lt) (Nat.sInf_le hmem)
  · intro h
    by_contra! hle
    exact h (Erdos1072.f p) hle (factorial_f_eq_neg_one hp)

private lemma prime_two_not_bad (K : ℕ) :
    ¬ (∀ k : ℕ, K * k ≤ 2 → (k ! : ZMod 2) ≠ -1) := by
  intro h
  apply h 0 (by simp)
  decide

private lemma chebyshev_lower :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      (N : ℝ) ≤ 8 * (((Finset.range N).filter Nat.Prime).card : ℝ) * Real.log (N : ℝ) := by
  refine ⟨64, by norm_num, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1_gt : (1 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < N - 1)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have hexp : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      exact hexp
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  have hsqrt_ge : (8 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 64 ≤ N))
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (N : ℝ) := by linarith
  have hlog_sqrt : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hsqrt_pos
  have hlogN_le : Real.log (N : ℝ) ≤ (N : ℝ) / 4 := by
    have hsq : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
      have h1 : (N : ℝ) = (Real.sqrt (N : ℝ)) ^ (2 : ℕ) := (Real.sq_sqrt hN_pos.le).symm
      conv_lhs => rw [h1, Real.log_pow]
      norm_num
    have hmul : 2 * Real.sqrt (N : ℝ) ≤ (N : ℝ) / 4 := by
      have h1 : (8 : ℝ) * Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_ge hsqrt_pos.le
      rw [Real.mul_self_sqrt hN_pos.le] at h1
      linarith
    linarith
  have hnum_ge : (N : ℝ) / 8 ≤ ((N - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (N : ℝ) := by
    have hNm1_ge : (3 : ℝ) / 4 * (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have hN64 : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have h1 : (3 : ℝ) / 8 * (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by linarith
    have h2 : ((N - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2.le (by positivity)
    linarith
  have hpi := Chebyshev.pi_ge (N - 1)
  have hcast_Nm1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    ring
  rw [hcast_Nm1] at hpi
  have hlog_Nm1_pos : (0 : ℝ) < Real.log ((N - 1 : ℕ) : ℝ) := Real.log_pos hNm1_gt
  have hlog_le : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast Nat.sub_le N 1)
  have hpi_mul : (N : ℝ) / 8 ≤ (Nat.primeCounting (N - 1) : ℝ) * Real.log (N : ℝ) := by
    have hdiv : ((N : ℝ) / 8) / Real.log ((N - 1 : ℕ) : ℝ) ≤ (Nat.primeCounting (N - 1) : ℝ) :=
      le_trans (div_le_div_of_nonneg_right hnum_ge hlog_Nm1_pos.le) hpi
    have hmul1 : (N : ℝ) / 8 ≤ (Nat.primeCounting (N - 1) : ℝ) * Real.log ((N - 1 : ℕ) : ℝ) :=
      (div_le_iff₀ hlog_Nm1_pos).mp hdiv
    exact hmul1.trans (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _))
  have hcard_eq : Nat.primeCounting (N - 1) = ((Finset.range N).filter Nat.Prime).card := by
    rw [Nat.primeCounting_sub_one, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [hcard_eq] at hpi_mul
  linarith

private lemma diag_from_density_zero
    (h2 : ∀ K D : ℕ, 1 ≤ K → 1 ≤ D → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      D * ((Finset.range N).filter (fun p => p.Prime ∧ p < K * Erdos1072.f p)).card ≤
        ((Finset.range N).filter Nat.Prime).card) :
    OMA.R_Erdos1072_erdos_1072_parts_ii_R2.H2 := by
  let M : ℕ → ℕ := fun k =>
    if hk : 1 ≤ k then Classical.choose (h2 k k hk hk) else 0
  have hM : ∀ k, 1 ≤ k → ∀ N, M k ≤ N →
      k * ((Finset.range N).filter (fun p => p.Prime ∧ p < k * Erdos1072.f p)).card ≤
        ((Finset.range N).filter Nat.Prime).card := by
    intro k hk
    have hMeq : M k = Classical.choose (h2 k k hk hk) := dif_pos hk
    rw [hMeq]
    exact Classical.choose_spec (h2 k k hk hk)
  let T : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun k prev => max (prev + 1) (M (k + 1)))
  have hT_strictMono : StrictMono T :=
    strictMono_nat_of_lt_succ fun k => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hT_ge_M : ∀ k, 1 ≤ k → M k ≤ T k := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact le_max_right _ _
  have hT_ge_id : ∀ k, k ≤ T k := hT_strictMono.id_le
  let blk : ℕ → ℕ := fun n => @Nat.findGreatest (fun k => T k ≤ n) (Classical.decPred _) n
  have hblk_mono : Monotone blk := by
    intro a b hab
    refine @Nat.le_findGreatest _ (fun k => T k ≤ b) (Classical.decPred _) _ ?_ ?_
    · exact (@Nat.findGreatest_le (fun k => T k ≤ a) (Classical.decPred _) a).trans hab
    · have hTa : T (blk a) ≤ a :=
        @Nat.findGreatest_spec _ (fun k => T k ≤ a) (Classical.decPred _) _
          (Nat.zero_le a) (Nat.zero_le a)
      exact hTa.trans hab
  have hblk_top : Tendsto blk atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨T K, fun n hn => ?_⟩
    exact @Nat.le_findGreatest _ (fun k => T k ≤ n) (Classical.decPred _) _
      ((hT_ge_id K).trans hn) hn
  let P : Set ℕ := {p : ℕ | p.Prime ∧ blk p * Erdos1072.f p ≤ p}
  refine ⟨P, fun _ hp => hp.1, ?_, ?_⟩
  · unfold Set.HasDensity Set.partialDensity
    have hlo : Tendsto (fun N : ℕ => 1 - 1 / (blk N : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (blk N : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hblk_top
      simpa using tendsto_const_nhds.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hblk_top.eventually (eventually_ge_atTop 1), eventually_ge_atTop 3] with N hblk1 hN3
      have hTN : T (blk N) ≤ N :=
        @Nat.findGreatest_spec _ (fun k => T k ≤ N) (Classical.decPred _) _
          (Nat.zero_le N) (Nat.zero_le N)
      have hMN : M (blk N) ≤ N := (hT_ge_M (blk N) hblk1).trans hTN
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
  · intro K
    rw [Filter.eventually_inf_principal]
    filter_upwards [eventually_ge_atTop (T K)] with p hpT hpP
    have hK_le : K ≤ blk p :=
      @Nat.le_findGreatest _ (fun k => T k ≤ p) (Classical.decPred _) _
        ((hT_ge_id K).trans hpT) hpT
    exact (Nat.mul_le_mul_right _ hK_le).trans hpP.2

/-- Cleared-denominator `o(N / log N)` bound on exceptional primes `p ≡ 1 [MOD 4]`. -/
def H1 : Prop :=
  ∀ K m : ℕ, 1 ≤ K → 1 ≤ m → ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
    (m : ℝ) * (((Finset.range N).filter (fun p => p.Prime ∧ p % 4 = 1 ∧
      ∀ k : ℕ, K * k ≤ p → (k ! : ZMod p) ≠ -1)).card : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ)

/-- Cleared-denominator `o(N / log N)` bound on exceptional primes `p ≡ 3 [MOD 4]`. -/
def H2 : Prop :=
  ∀ K m : ℕ, 1 ≤ K → 1 ≤ m → ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
    (m : ℝ) * (((Finset.range N).filter (fun p => p.Prime ∧ p % 4 = 3 ∧
      ∀ k : ℕ, K * k ≤ p → (k ! : ZMod p) ≠ -1)).card : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_parts_ii_R2.H2 := by
  intro h1 h2
  refine diag_from_density_zero fun K D hK hD => ?_
  obtain ⟨N1, hN1_2, hN1⟩ := h1 K (16 * D) hK (by omega)
  obtain ⟨N2, hN2_2, hN2⟩ := h2 K (16 * D) hK (by omega)
  obtain ⟨N0, hN0_2, hN0⟩ := chebyshev_lower
  refine ⟨max N0 (max N1 N2), fun N hN => ?_⟩
  have hN_ge0 : N0 ≤ N := (le_max_left _ _).trans hN
  have hN_ge1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_ge2 : N2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  let bad : Finset ℕ := (Finset.range N).filter (fun p => p.Prime ∧ p < K * Erdos1072.f p)
  let bad1 : Finset ℕ := (Finset.range N).filter
    (fun p => p.Prime ∧ p % 4 = 1 ∧ ∀ k : ℕ, K * k ≤ p → (k ! : ZMod p) ≠ -1)
  let bad3 : Finset ℕ := (Finset.range N).filter
    (fun p => p.Prime ∧ p % 4 = 3 ∧ ∀ k : ℕ, K * k ≤ p → (k ! : ZMod p) ≠ -1)
  have hsub : bad ⊆ bad1 ∪ bad3 := by
    intro p hp
    simp only [bad, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨hpN, hp_prime, hlt⟩
    have hall : ∀ k : ℕ, K * k ≤ p → (k ! : ZMod p) ≠ -1 := (lt_mul_f_iff hp_prime).mp hlt
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      subst hp2
      exact prime_two_not_bad K hall
    have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp_ne2
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rw [Finset.mem_union]
    rcases hmod4 with h4 | h4
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpN, hp_prime, h4, hall⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpN, hp_prime, h4, hall⟩)
  have hcard_le : bad.card ≤ bad1.card + bad3.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le bad1 bad3)
  have hb1 := hN1 N hN_ge1
  have hb2 := hN2 N hN_ge2
  have hcheb := hN0 N hN_ge0
  have hlog_pos : (0 : ℝ) < Real.log (N : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < N)
  have hbad_r : (D : ℝ) * (bad.card : ℝ) * Real.log (N : ℝ) ≤
      (N : ℝ) / 8 := by
    have hc : (bad.card : ℝ) ≤ (bad1.card : ℝ) + (bad3.card : ℝ) := by exact_mod_cast hcard_le
    have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have hm1 : ((16 * D : ℕ) : ℝ) = 16 * (D : ℝ) := by push_cast; ring
    rw [hm1] at hb1 hb2
    have h1 : 16 * ((D : ℝ) * (bad1.card : ℝ) * Real.log (N : ℝ)) ≤ (N : ℝ) := by linarith
    have h2' : 16 * ((D : ℝ) * (bad3.card : ℝ) * Real.log (N : ℝ)) ≤ (N : ℝ) := by linarith
    have hsum : 16 * ((D : ℝ) * ((bad1.card : ℝ) + (bad3.card : ℝ)) * Real.log (N : ℝ)) ≤ 2 * (N : ℝ) := by
      linarith
    have hmul : (D : ℝ) * (bad.card : ℝ) * Real.log (N : ℝ) ≤
        (D : ℝ) * ((bad1.card : ℝ) + (bad3.card : ℝ)) * Real.log (N : ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hD_nn) hlog_pos.le
    linarith
  have hreal : (D : ℝ) * (bad.card : ℝ) ≤ (((Finset.range N).filter Nat.Prime).card : ℝ) := by
    have h8 : (D : ℝ) * (bad.card : ℝ) * Real.log (N : ℝ) ≤
        (((Finset.range N).filter Nat.Prime).card : ℝ) * Real.log (N : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right h8 hlog_pos
  exact_mod_cast hreal

end OMA.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R1

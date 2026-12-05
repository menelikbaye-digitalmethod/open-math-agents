import OMAStatements.S_oeis_a153818
import Mathlib

/-!
# Unconditional proof of `oeis-a153818` (Cloitre's square-divisor error-term conjecture)

Proves Benoit Cloitre's conjecture for OEIS A153818:
  `∑_{k=1}^n ⌊n^2 / k^2⌋ = ζ(2) n^2 + ζ(1/2) n + O(√n / log n)`.

Author: gemini (2026-12-01).
-/

namespace OMA.OeisA153818

open Complex Filter Metric MeasureTheory Set Topology Asymptotics
open scoped BigOperators ComplexConjugate

/-! ## Part 1: Dirichlet hyperbola identity and Euler-Maclaurin main terms -/

private noncomputable def psi (x : ℝ) : ℝ := Int.fract x - 1 / 2

private lemma natFloor_eq_sub_psi {x : ℝ} (hx : 0 ≤ x) :
    (⌊x⌋₊ : ℝ) = x - 1 / 2 - psi x := by
  have h1 : (⌊x⌋₊ : ℝ) = (⌊x⌋ : ℝ) := by
    rw [Int.floor_eq_iff.mpr ⟨Nat.floor_le hx, Nat.lt_floor_add_one x⟩]
    norm_cast
  simp only [psi, Int.fract]
  linarith

private lemma natSqrt_div_eq_floor_div_sqrt (n m : ℕ) (hm : 1 ≤ m) :
    (Nat.sqrt (n ^ 2 / m) : ℝ) = (⌊(n : ℝ) / Real.sqrt (m : ℝ)⌋₊ : ℝ) := by
  congr 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hnn : 0 ≤ (n : ℝ) / Real.sqrt (m : ℝ) := by positivity
  apply le_antisymm
  · rw [Nat.le_floor_iff hnn, le_div_iff₀ hsq_pos]
    have h1 : (Nat.sqrt (n ^ 2 / m)) ^ 2 ≤ n ^ 2 / m := by
      rw [sq]; exact Nat.sqrt_le _
    have h2 : (Nat.sqrt (n ^ 2 / m)) ^ 2 * m ≤ n ^ 2 := (Nat.le_div_iff_mul_le (by omega)).mp h1
    have h2r : ((Nat.sqrt (n ^ 2 / m) : ℝ) * Real.sqrt (m : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le]
      exact_mod_cast h2
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.sqrt (n ^ 2 / m))) hsq_pos.le,
      Nat.cast_nonneg (α := ℝ) n]
  · rw [Nat.le_sqrt, ← sq, Nat.le_div_iff_mul_le (by omega)]
    have h1 : (⌊(n : ℝ) / Real.sqrt (m : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) / Real.sqrt (m : ℝ) :=
      Nat.floor_le hnn
    have h2 : (⌊(n : ℝ) / Real.sqrt (m : ℝ)⌋₊ : ℝ) * Real.sqrt (m : ℝ) ≤ (n : ℝ) :=
      (le_div_iff₀ hsq_pos).mp h1
    have h3 : ((⌊(n : ℝ) / Real.sqrt (m : ℝ)⌋₊ : ℝ) * Real.sqrt (m : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, Real.sq_sqrt hm_pos.le] at h3
    exact_mod_cast h3

private lemma hyperbola_identity (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K ≤ n) :
    let M := n ^ 2 / K ^ 2
    (OMA.S_oeis_a153818.a n : ℝ) =
      (∑ k ∈ Finset.Icc 1 K, ((n ^ 2 / k ^ 2 : ℕ) : ℝ)) +
      (∑ m ∈ Finset.Icc 1 M, ((Nat.sqrt (n ^ 2 / m) : ℕ) : ℝ)) -
      (K : ℝ) * (M : ℝ) := by
  intro M
  have hK2_pos : 0 < K ^ 2 := by positivity
  have hMK2 : M * K ^ 2 ≤ n ^ 2 := Nat.div_mul_le_self (n ^ 2) (K ^ 2)
  have hlt_M1 : n ^ 2 < (M + 1) * K ^ 2 := by
    have h := Nat.lt_div_mul_add (a := n ^ 2) hK2_pos
    dsimp [M]; linarith
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 (n ^ 2)).filter (fun p => p.1 ^ 2 * p.2 ≤ n ^ 2)
  have hS_card : S.card = OMA.S_oeis_a153818.a n := by
    rw [OMA.S_oeis_a153818.a]
    have hbi : S.card = ∑ k ∈ Finset.Icc 1 n,
        ((Finset.Icc 1 (n ^ 2)).filter (fun m => k ^ 2 * m ≤ n ^ 2)).card := by
      dsimp [S]
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_filter]
    rw [hbi]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfilt : (Finset.Icc 1 (n ^ 2)).filter (fun m => k ^ 2 * m ≤ n ^ 2) =
        Finset.Icc 1 (n ^ 2 / k ^ 2) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hm1, _⟩, hle⟩
        exact ⟨hm1, (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)⟩
      · rintro ⟨hm1, hm2⟩
        have hle : m * k ^ 2 ≤ n ^ 2 := (Nat.le_div_iff_mul_le (by positivity)).mp hm2
        have hm_n2 : m ≤ n ^ 2 := by nlinarith [show 1 ≤ k ^ 2 by nlinarith]
        exact ⟨⟨hm1, hm_n2⟩, by linarith⟩
    rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel]
  let S1 := S.filter (fun p => p.1 ≤ K)
  let S2 := S.filter (fun p => K < p.1)
  have hS_split : S.card = S1.card + S2.card := by
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    have hunion : S1 ∪ S2 = S := by
      ext p
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        rcases le_or_gt p.1 K with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS1_card : S1.card = ∑ k ∈ Finset.Icc 1 K, n ^ 2 / k ^ 2 := by
    have hbi : S1.card = ∑ k ∈ Finset.Icc 1 K,
        ((Finset.Icc 1 (n ^ 2)).filter (fun m => k ^ 2 * m ≤ n ^ 2)).card := by
      have h1 : S1 = (Finset.Icc 1 K ×ˢ Finset.Icc 1 (n ^ 2)).filter (fun p => p.1 ^ 2 * p.2 ≤ n ^ 2) := by
        ext ⟨k, m⟩
        simp only [S1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨⟨hk1, _⟩, hm⟩, hle⟩, hkK⟩; exact ⟨⟨⟨hk1, hkK⟩, hm⟩, hle⟩
        · rintro ⟨⟨⟨hk1, hkK⟩, hm⟩, hle⟩; exact ⟨⟨⟨⟨hk1, hkK.trans hKn⟩, hm⟩, hle⟩, hkK⟩
      rw [h1, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_filter]
    rw [hbi]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfilt : (Finset.Icc 1 (n ^ 2)).filter (fun m => k ^ 2 * m ≤ n ^ 2) =
        Finset.Icc 1 (n ^ 2 / k ^ 2) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hm1, _⟩, hle⟩
        exact ⟨hm1, (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)⟩
      · rintro ⟨hm1, hm2⟩
        have hle : m * k ^ 2 ≤ n ^ 2 := (Nat.le_div_iff_mul_le (by positivity)).mp hm2
        have hm_n2 : m ≤ n ^ 2 := by nlinarith [show 1 ≤ k ^ 2 by nlinarith]
        exact ⟨⟨hm1, hm_n2⟩, by linarith⟩
    rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel]
  have hS2_card : S2.card + K * M = ∑ m ∈ Finset.Icc 1 M, Nat.sqrt (n ^ 2 / m) := by
    have hS2_eq : S2.card = ∑ m ∈ Finset.Icc 1 M, (Nat.sqrt (n ^ 2 / m) - K) := by
      have h1 : S2 = (Finset.Icc 1 n ×ˢ Finset.Icc 1 M).filter
          (fun p => K < p.1 ∧ p.1 ^ 2 * p.2 ≤ n ^ 2) := by
        ext ⟨k, m⟩
        simp only [S2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨hk, ⟨hm1, _⟩⟩, hle⟩, hkK⟩
          have hmM : m ≤ M := by
            by_contra hgt
            push Not at hgt
            have h1 : (M + 1) * K ^ 2 ≤ m * k ^ 2 :=
              Nat.mul_le_mul hgt (Nat.pow_le_pow_left hkK.le 2)
            linarith
          exact ⟨⟨hk, ⟨hm1, hmM⟩⟩, hkK, hle⟩
        · rintro ⟨⟨hk, ⟨hm1, hmM⟩⟩, hkK, hle⟩
          have hm_n2 : m ≤ n ^ 2 := hmM.trans (Nat.div_le_self _ _)
          exact ⟨⟨⟨hk, ⟨hm1, hm_n2⟩⟩, hle⟩, hkK⟩
      rw [h1, Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      rw [← Finset.card_filter]
      have hfilt : (Finset.Icc 1 n).filter (fun k => K < k ∧ k ^ 2 * m ≤ n ^ 2) =
          Finset.Icc (K + 1) (Nat.sqrt (n ^ 2 / m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨_, hkK, hle⟩
          refine ⟨hkK, Nat.le_sqrt.mpr ?_⟩
          rw [← sq]
          exact (Nat.le_div_iff_mul_le (by omega)).mpr hle
        · rintro ⟨hkK, hksq⟩
          have hsq : k ^ 2 ≤ n ^ 2 / m := by rw [sq]; exact Nat.le_sqrt.mp hksq
          have hle : k ^ 2 * m ≤ n ^ 2 := (Nat.le_div_iff_mul_le (by omega)).mp hsq
          have hkn : k ≤ n := by
            have : k ^ 2 ≤ n ^ 2 := by nlinarith
            exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp this
          exact ⟨⟨by omega, hkn⟩, hkK, hle⟩
      rw [hfilt, Nat.card_Icc]
      have hK_le_sq : K ≤ Nat.sqrt (n ^ 2 / m) := by
        rw [Nat.le_sqrt, ← sq, Nat.le_div_iff_mul_le (by omega)]
        have : K ^ 2 * m ≤ K ^ 2 * M := Nat.mul_le_mul_left _ hmM
        linarith
      omega
    rw [hS2_eq]
    have hK_le : ∀ m ∈ Finset.Icc 1 M, K ≤ Nat.sqrt (n ^ 2 / m) := by
      intro m hm
      rw [Nat.le_sqrt, ← sq, Nat.le_div_iff_mul_le (by exact (Finset.mem_Icc.mp hm).1)]
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      have : K ^ 2 * m ≤ K ^ 2 * M := Nat.mul_le_mul_left _ hmM
      linarith
    have hsum_add : (∑ m ∈ Finset.Icc 1 M, (Nat.sqrt (n ^ 2 / m) - K)) +
        ∑ _m ∈ Finset.Icc 1 M, K = ∑ m ∈ Finset.Icc 1 M, Nat.sqrt (n ^ 2 / m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => Nat.sub_add_cancel (hK_le m hm)
    have hconst : ∑ _m ∈ Finset.Icc 1 M, K = K * M := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_comm]
    omega
  have hnat : OMA.S_oeis_a153818.a n + K * M =
      (∑ k ∈ Finset.Icc 1 K, n ^ 2 / k ^ 2) + ∑ m ∈ Finset.Icc 1 M, Nat.sqrt (n ^ 2 / m) := by
    omega
  have hreal : (OMA.S_oeis_a153818.a n : ℝ) + (K : ℝ) * (M : ℝ) =
      (∑ k ∈ Finset.Icc 1 K, ((n ^ 2 / k ^ 2 : ℕ) : ℝ)) +
      (∑ m ∈ Finset.Icc 1 M, ((Nat.sqrt (n ^ 2 / m) : ℕ) : ℝ)) := by
    exact_mod_cast hnat
  linarith

private lemma summable_nat_succ_rpow_neg {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-r)) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ r)⁻¹) := Real.summable_nat_rpow_inv.mpr hr
  have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ r)⁻¹) :=
    (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun n => ?_
  rw [Real.rpow_neg (by positivity)]

private lemma zeta_two_re_eq_tsum :
    (riemannZeta 2).re = ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  have hsum : Summable (fun m : ℕ => (1 : ℂ) / (m : ℂ) ^ (2 : ℂ)) := by
    have h1 := LSeriesSummable_one_iff.mpr (show 1 < (2 : ℂ).re by norm_num)
    refine h1.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp [LSeries.term_of_ne_zero hn]
  have hhas : HasSum (fun m : ℕ => (1 : ℂ) / (m : ℂ) ^ (2 : ℂ)) (riemannZeta 2) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by norm_num)]; exact hsum.hasSum
  have hshift := (hasSum_nat_add_iff' 1).mpr hhas
  simp only [Finset.sum_range_one, Nat.cast_zero, Complex.zero_cpow (by norm_num : (2 : ℂ) ≠ 0),
    div_zero, sub_zero] at hshift
  have hre := Complex.reCLM.hasSum hshift
  simp only [Complex.reCLM_apply] at hre
  rw [← hre.tsum_eq]
  congr 1; ext k
  have h1 : ((k + 1 : ℕ) : ℂ) ^ (2 : ℂ) = (((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast; rfl
  rw [h1]
  rw [show (1 : ℂ) / (((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) = (((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) by
    push_cast; rfl, Complex.ofReal_re]

private lemma inv_sq_tele_bound {m : ℝ} (hm : 2 ≤ m) :
    0 ≤ (1 / (m - 1 / 2) - 1 / (m + 1 / 2)) - 1 / m ^ 2 ∧
    (1 / (m - 1 / 2) - 1 / (m + 1 / 2)) - 1 / m ^ 2 ≤
      (1 / 4 : ℝ) * (1 / (m - 1 / 2) ^ 3 - 1 / (m + 1 / 2) ^ 3) := by
  have ha : 0 < m - 1 / 2 := by linarith
  have hb : 0 < m + 1 / 2 := by linarith
  have hc : 0 < m := by linarith
  have hd : 0 < m ^ 2 - 1 / 4 := by nlinarith
  have h1 : 1 / (m - 1 / 2) - 1 / (m + 1 / 2) - 1 / m ^ 2 =
      1 / (4 * m ^ 2 * (m ^ 2 - 1 / 4)) := by
    have hprod : (m - 1 / 2) * (m + 1 / 2) = m ^ 2 - 1 / 4 := by ring
    rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one, hprod,
      show m + 1 / 2 - (m - 1 / 2) = 1 by ring, div_sub_div _ _ hd.ne' (pow_ne_zero 2 hc.ne'),
      one_mul, mul_one, show m ^ 2 - (m ^ 2 - 1 / 4) = 1 / 4 by ring]
    field_simp [hc.ne', hd.ne']
  have h2 : (1 / 4 : ℝ) * (1 / (m - 1 / 2) ^ 3 - 1 / (m + 1 / 2) ^ 3) =
      (3 * m ^ 2 + 1 / 4) / (4 * (m ^ 2 - 1 / 4) ^ 3) := by
    have hprod : (m - 1 / 2) ^ 3 * (m + 1 / 2) ^ 3 = (m ^ 2 - 1 / 4) ^ 3 := by ring
    rw [div_sub_div _ _ (pow_ne_zero 3 ha.ne') (pow_ne_zero 3 hb.ne'), one_mul, mul_one, hprod,
      show (m + 1 / 2) ^ 3 - (m - 1 / 2) ^ 3 = 3 * m ^ 2 + 1 / 4 by ring]
    field_simp [pow_ne_zero 3 hd.ne']
  rw [h1, h2]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg m, sq_nonneg (m ^ 2)]

private lemma sum_inv_sq_approx (K : ℕ) (hK : 1 ≤ K) :
    |(∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2) -
      ((riemannZeta 2).re - 1 / (K : ℝ) + 1 / (2 * (K : ℝ) ^ 2))| ≤ 2 / (K : ℝ) ^ 3 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hsum_all : Summable (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := by
    have h := summable_nat_succ_rpow_neg (show (1 : ℝ) < 2 by norm_num)
    refine h.congr fun j => ?_
    rw [Real.rpow_neg (by positivity), one_div]; norm_cast
  have hhas_all : HasSum (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) (riemannZeta 2).re := by
    rw [zeta_two_re_eq_tsum]; exact hsum_all.hasSum
  have htail_has : HasSum (fun j : ℕ => (1 : ℝ) / ((j + K + 1 : ℕ) : ℝ) ^ 2)
      ((riemannZeta 2).re - ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2) := by
    have h1 := (hasSum_nat_add_iff' K).mpr hhas_all
    have hfin : ∑ i ∈ Finset.range K, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 =
        ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc]; rw [Finset.mem_range] at hi; omega
      · intro _ _ _ _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; rfl
    rw [hfin] at h1
    exact h1
  have htele_has : HasSum
      (fun j : ℕ => 1 / (((j + K + 1 : ℕ) : ℝ) - 1 / 2) - 1 / (((j + K + 1 : ℕ) : ℝ) + 1 / 2))
      (1 / ((K : ℝ) + 1 / 2)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N,
          (1 / (((j + K + 1 : ℕ) : ℝ) - 1 / 2) - 1 / (((j + K + 1 : ℕ) : ℝ) + 1 / 2)) =
          1 / ((K : ℝ) + 1 / 2) - 1 / (((N + K : ℕ) : ℝ) + 1 / 2) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / (((N + K : ℕ) : ℝ) + 1 / 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K)).atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ) / ((K : ℝ) + 1 / 2))).sub h0
    · intro j
      have h1 : (0 : ℝ) < ((j + K + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
      have h2 : 1 / (((j + K + 1 : ℕ) : ℝ) + 1 / 2) ≤ 1 / (((j + K + 1 : ℕ) : ℝ) - 1 / 2) :=
        one_div_le_one_div_of_le h1 (by linarith)
      linarith
  have hdiff_has := htele_has.sub htail_has
  have hmaj_has : HasSum
      (fun j : ℕ => (1 / 4 : ℝ) * (1 / (((j + K + 1 : ℕ) : ℝ) - 1 / 2) ^ 3 -
        1 / (((j + K + 1 : ℕ) : ℝ) + 1 / 2) ^ 3))
      ((1 / 4 : ℝ) * (1 / ((K : ℝ) + 1 / 2) ^ 3)) := by
    have h0 : HasSum
        (fun j : ℕ => 1 / (((j + K + 1 : ℕ) : ℝ) - 1 / 2) ^ 3 -
          1 / (((j + K + 1 : ℕ) : ℝ) + 1 / 2) ^ 3)
        (1 / ((K : ℝ) + 1 / 2) ^ 3) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N,
            (1 / (((j + K + 1 : ℕ) : ℝ) - 1 / 2) ^ 3 - 1 / (((j + K + 1 : ℕ) : ℝ) + 1 / 2) ^ 3) =
            1 / ((K : ℝ) + 1 / 2) ^ 3 - 1 / (((N + K : ℕ) : ℝ) + 1 / 2) ^ 3 := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast; ring
        simp_rw [hpart]
        have hlim : Tendsto (fun N : ℕ => (1 : ℝ) / (((N + K : ℕ) : ℝ) + 1 / 2) ^ 3) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
              ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K)).atTop_add tendsto_const_nhds))
        have hsub := (tendsto_const_nhds (x := (1 : ℝ) / ((K : ℝ) + 1 / 2) ^ 3)).sub hlim
        simpa only [sub_zero] using hsub
      · intro j
        have h1 : (0 : ℝ) < ((j + K + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
        have h2 : 1 / (((j + K + 1 : ℕ) : ℝ) + 1 / 2) ^ 3 ≤ 1 / (((j + K + 1 : ℕ) : ℝ) - 1 / 2) ^ 3 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h1.le (by linarith) 3)
        linarith
    exact h0.mul_left (1 / 4)
  have hsum_nonneg : 0 ≤ 1 / ((K : ℝ) + 1 / 2) -
      ((riemannZeta 2).re - ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2) := by
    rw [← hdiff_has.tsum_eq]
    exact tsum_nonneg fun j => (inv_sq_tele_bound (by norm_cast; omega)).1
  have hsum_le : 1 / ((K : ℝ) + 1 / 2) -
      ((riemannZeta 2).re - ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2) ≤
      (1 / 4 : ℝ) * (1 / ((K : ℝ) + 1 / 2) ^ 3) := by
    rw [← hdiff_has.tsum_eq, ← hmaj_has.tsum_eq]
    exact Summable.tsum_le_tsum (fun j => (inv_sq_tele_bound (by norm_cast; omega)).2)
      hdiff_has.summable hmaj_has.summable
  have hhalf_diff : 1 / ((K : ℝ) + 1 / 2) - (1 / (K : ℝ) - 1 / (2 * (K : ℝ) ^ 2)) =
      1 / (4 * (K : ℝ) ^ 2 * ((K : ℝ) + 1 / 2)) := by
    have h1 : (K : ℝ) + 1 / 2 ≠ 0 := by linarith
    field_simp [hK_pos.ne', h1]; ring
  have hrem1 : (1 / 4 : ℝ) * (1 / ((K : ℝ) + 1 / 2) ^ 3) ≤ 1 / (4 * (K : ℝ) ^ 3) := by
    have h1 : (K : ℝ) ^ 3 ≤ ((K : ℝ) + 1 / 2) ^ 3 := pow_le_pow_left₀ hK_pos.le (by linarith) 3
    have h2 : 1 / ((K : ℝ) + 1 / 2) ^ 3 ≤ 1 / (K : ℝ) ^ 3 :=
      one_div_le_one_div_of_le (by positivity) h1
    have h3 : (1 / 4 : ℝ) * (1 / (K : ℝ) ^ 3) = 1 / (4 * (K : ℝ) ^ 3) := by ring
    linarith
  have hrem2 : 1 / (4 * (K : ℝ) ^ 2 * ((K : ℝ) + 1 / 2)) ≤ 1 / (4 * (K : ℝ) ^ 3) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg (K : ℝ)]
  have hrem2_nn : 0 ≤ 1 / (4 * (K : ℝ) ^ 2 * ((K : ℝ) + 1 / 2)) := by positivity
  have h4le2 : 1 / (4 * (K : ℝ) ^ 3) ≤ 1 / (K : ℝ) ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos hK_pos 3])
  have h2eq : 2 / (K : ℝ) ^ 3 = 2 * (1 / (K : ℝ) ^ 3) := by ring
  rw [abs_le]
  constructor <;> linarith

private noncomputable def emTerm (n : ℕ) (s : ℂ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ (-s) -
    (((n + 1 : ℕ) : ℂ) ^ (1 - s) - ((n + 2 : ℕ) : ℂ) ^ (1 - s)) / (s - 1)

private lemma norm_emTerm_le (n : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    ‖emTerm n s‖ ≤ ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  let x : ℝ := ((n + 1 : ℕ) : ℝ)
  have hx : 0 < x := by positivity
  have hs_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  let F : ℝ → ℂ := fun t => -((t : ℂ) ^ (1 - s)) / (s - 1)
  have hF_deriv : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt F ((t : ℂ) ^ (-s)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : x ≤ x + 1)] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (1 - s))
        ((1 - s) * (t : ℂ) ^ ((1 - s) - 1)) t := by
      have h := ((hasDerivAt_id (t : ℂ)).cpow_const (c := 1 - s)
        (Complex.ofReal_mem_slitPlane.mpr ht0)).comp_ofReal
      simpa using h
    have h2 : HasDerivAt F (-((1 - s) * (t : ℂ) ^ ((1 - s) - 1)) / (s - 1)) t :=
      h1.neg.div_const (s - 1)
    have hsimp : -((1 - s) * (t : ℂ) ^ ((1 - s) - 1)) / (s - 1) = (t : ℂ) ^ (-s) := by
      have hexp : (1 - s) - 1 = -s := by ring
      have hneg : -(1 - s) = s - 1 := by ring
      rw [hexp, ← neg_mul, hneg, mul_div_cancel_left₀ _ hs_ne]
    rwa [hsimp] at h2
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.uIcc x (x + 1)) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : x ≤ x + 1)] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    exact (Complex.continuousAt_ofReal_cpow_const t (-s) (Or.inr ht0.ne')).continuousWithinAt
  have hint_ftc : ∫ t in x..(x + 1), (t : ℂ) ^ (-s) = F (x + 1) - F x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable
  have hF_diff : F (x + 1) - F x =
      (((n + 1 : ℕ) : ℂ) ^ (1 - s) - ((n + 2 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) := by
    have hx1 : (x : ℂ) = ((n + 1 : ℕ) : ℂ) := by simp [x]
    have hx2 : ((x + 1 : ℝ) : ℂ) = ((n + 2 : ℕ) : ℂ) := by dsimp [x]; push_cast; ring
    simp only [F, hx1, hx2]; ring
  have hint_const : ∫ _t in x..(x + 1), ((n + 1 : ℕ) : ℂ) ^ (-s) = ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [intervalIntegral.integral_const]; simp
  have hem_eq : emTerm n s =
      ∫ t in x..(x + 1), (((n + 1 : ℕ) : ℂ) ^ (-s) - (t : ℂ) ^ (-s)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hcont.intervalIntegrable,
      hint_const, hint_ftc, hF_diff, emTerm]
  rw [hem_eq]
  have hbound_pt : ∀ t ∈ Set.uIoc x (x + 1),
      ‖((n + 1 : ℕ) : ℂ) ^ (-s) - (t : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith : x ≤ x + 1)] at ht
    let g : ℝ → ℂ := fun u => (u : ℂ) ^ (-s)
    have hg_deriv : ∀ u ∈ Set.Icc x (x + 1),
        HasDerivWithinAt g ((-s) * (u : ℂ) ^ (-s - 1)) (Set.Icc x (x + 1)) u := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
      have h := ((hasDerivAt_id (u : ℂ)).cpow_const (c := -s)
        (Complex.ofReal_mem_slitPlane.mpr hu0)).comp_ofReal
      have h' : HasDerivAt g ((-s) * (u : ℂ) ^ (-s - 1)) u := by simpa [g] using h
      exact h'.hasDerivWithinAt
    have hg_bound : ∀ u ∈ Set.Icc x (x + 1),
        ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have hre : (-s - 1).re = -s.re - 1 := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx hu.1 (by linarith)) (norm_nonneg _)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
      (convex_Icc x (x + 1)) (Set.left_mem_Icc.mpr (by linarith)) ⟨ht.1.le, ht.2⟩
    rw [norm_sub_rev] at hmvt
    have hnorm_le : ‖t - x‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    have hx1 : (x : ℂ) = ((n + 1 : ℕ) : ℂ) := by simp [x]
    calc ‖((n + 1 : ℕ) : ℂ) ^ (-s) - (t : ℂ) ^ (-s)‖
        = ‖g x - g t‖ := by simp [g, hx1]
      _ ≤ (‖s‖ * x ^ (-s.re - 1)) * ‖t - x‖ := hmvt
      _ ≤ (‖s‖ * x ^ (-s.re - 1)) * 1 := mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = ‖s‖ * x ^ (-s.re - 1) := mul_one _
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_pt
  simpa [x] using hint_le

private lemma zeta_half_re_eq_tsum :
    (riemannZeta (1 / 2)).re =
      -2 + ∑' n : ℕ, (1 / Real.sqrt ((n + 1 : ℕ) : ℝ) -
        2 * (Real.sqrt ((n + 2 : ℕ) : ℝ) - Real.sqrt ((n + 1 : ℕ) : ℝ))) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  let E : ℂ → ℂ := fun w => 1 / (w - 1) + ∑' n : ℕ, emTerm n w
  have hE_diff : DifferentiableOn ℂ E U := by
    intro w0 hw0
    have hw0_re : 0 < w0.re := hw0.1
    have hw0_ne1 : w0 ≠ 1 := hw0.2
    let r : ℝ := min (w0.re / 2) (‖w0 - 1‖ / 2)
    have hr : 0 < r := lt_min (half_pos hw0_re) (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw0_ne1)))
    let B := ball w0 r
    have hB_open : IsOpen B := isOpen_ball
    let u : ℕ → ℝ := fun n => (‖w0‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(w0.re / 2 + 1))
    have hu : Summable u :=
      (summable_nat_succ_rpow_neg (by linarith : 1 < w0.re / 2 + 1)).mul_left _
    have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (emTerm n) B := by
      intro n w hw
      have hdist : ‖w - w0‖ < r := by simpa [B, dist_eq_norm] using hw
      have hw_ne1 : w - 1 ≠ 0 := by
        intro h
        have h1 : w = 1 := sub_eq_zero.mp h
        subst h1
        have : ‖w0 - 1‖ ≤ r := by rw [norm_sub_rev]; exact hdist.le
        have : r ≤ ‖w0 - 1‖ / 2 := min_le_right _ _
        linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hw0_ne1)]
      have hd1 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-z)) w :=
        (differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl (by simp; positivity))
      have hd2 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ (1 - z)) w :=
        (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id)
          (Or.inl (by simp; positivity))
      have hd3 : DifferentiableAt ℂ (fun z : ℂ => ((n + 2 : ℕ) : ℂ) ^ (1 - z)) w :=
        (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id)
          (Or.inl (by simp; positivity))
      exact (hd1.sub ((hd2.sub hd3).div (differentiableAt_id.sub (differentiableAt_const _))
        hw_ne1)).differentiableWithinAt
    have hterm_le : ∀ (n : ℕ) (w : ℂ), w ∈ B → ‖emTerm n w‖ ≤ u n := by
      intro n w hw
      have hdist : ‖w - w0‖ < r := by simpa [B, dist_eq_norm] using hw
      have hr1 : r ≤ w0.re / 2 := min_le_left _ _
      have hr2 : r ≤ ‖w0 - 1‖ / 2 := min_le_right _ _
      have hw_re : w0.re / 2 ≤ w.re := by
        have h1 := (abs_le.mp (Complex.abs_re_le_norm (w - w0))).1
        simp only [sub_re] at h1; linarith
      have hw_ne1 : w ≠ 1 := by
        intro h; subst h; rw [norm_sub_rev] at hdist
        linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hw0_ne1)]
      have hw_norm : ‖w‖ ≤ ‖w0‖ + r := by
        have := norm_sub_norm_le w w0; linarith
      calc ‖emTerm n w‖ ≤ ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) :=
            norm_emTerm_le n (by linarith) hw_ne1
        _ ≤ (‖w0‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(w0.re / 2 + 1)) :=
            mul_le_mul hw_norm
              (Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith))
              (by positivity) (by positivity)
    have hsum_diff : DifferentiableAt ℂ (fun w => ∑' n : ℕ, emTerm n w) w0 :=
      (differentiableOn_tsum_of_summable_norm hu hterm_diff hB_open hterm_le).differentiableAt
        (hB_open.mem_nhds (mem_ball_self hr))
    have h1_diff : DifferentiableAt ℂ (fun w : ℂ => 1 / (w - 1)) w0 :=
      (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
        (sub_ne_zero.mpr hw0_ne1)
    exact (h1_diff.add hsum_diff).differentiableWithinAt
  have hZ_diff : DifferentiableOn ℂ riemannZeta U :=
    fun w hw => (differentiableAt_riemannZeta hw.2).differentiableWithinAt
  have hEq_gt1 : ∀ w : ℂ, 1 < w.re → riemannZeta w = E w := by
    intro w hw
    have hw_ne0 : w ≠ 0 := by intro h; subst h; simp at hw; linarith
    have hw_ne1 : w ≠ 1 := by intro h; subst h; simp at hw
    have hZ_has : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w)) (riemannZeta w) := by
      have hsum : Summable (fun m : ℕ => 1 / (m : ℂ) ^ w) := by
        have h1 := LSeriesSummable_one_iff.mpr hw
        refine h1.congr fun n => ?_
        by_cases hn : n = 0
        · subst hn; simp [LSeries.term, hw_ne0]
        · simp [LSeries.term_of_ne_zero hn]
      have hhas : HasSum (fun m : ℕ => 1 / (m : ℂ) ^ w) (riemannZeta w) := by
        rw [zeta_eq_tsum_one_div_nat_cpow hw]; exact hsum.hasSum
      have hshift := (hasSum_nat_add_iff' 1).mpr hhas
      simp only [Finset.sum_range_one, Nat.cast_zero, Complex.zero_cpow hw_ne0, div_zero,
        sub_zero] at hshift
      refine hshift.congr_fun fun n => ?_
      simp [cpow_neg, one_div]
    have htele_has : HasSum
        (fun n : ℕ => (((n + 1 : ℕ) : ℂ) ^ (1 - w) - ((n + 2 : ℕ) : ℂ) ^ (1 - w)) / (w - 1))
        (1 / (w - 1)) := by
      have htele_sum : Summable (fun n : ℕ =>
          (((n + 1 : ℕ) : ℂ) ^ (1 - w) - ((n + 2 : ℕ) : ℂ) ^ (1 - w)) / (w - 1)) := by
        have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w)) := hZ_has.summable
        have h2 : Summable (fun n : ℕ => emTerm n w) :=
          Summable.of_norm_bounded (g := fun n : ℕ => ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1))
            ((summable_nat_succ_rpow_neg (by linarith : 1 < w.re + 1)).mul_left _ |>.congr fun n => by
              congr 2; ring)
            (fun n => norm_emTerm_le n (by linarith) hw_ne1)
        refine (h1.sub h2).congr fun n => ?_
        simp [emTerm]
      rw [htele_sum.hasSum_iff_tendsto_nat]
      have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range M,
          (((n + 1 : ℕ) : ℂ) ^ (1 - w) - ((n + 2 : ℕ) : ℂ) ^ (1 - w)) / (w - 1) =
          (1 - ((M + 1 : ℕ) : ℂ) ^ (1 - w)) / (w - 1) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ih]; ring
      simp_rw [hpart]
      have hpow0 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℂ) ^ (1 - w)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1 := tendsto_rpow_neg_atTop (show 0 < w.re - 1 by linarith)
        refine (h1.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun M => ?_
        simp only [Function.comp_apply, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos M)]
        congr 1; simp
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub hpow0).div_const (w - 1)
    have hdiff := hZ_has.sub htele_has
    have hEq : ∑' n : ℕ, emTerm n w = riemannZeta w - 1 / (w - 1) := hdiff.tsum_eq
    simp only [E, hEq]; ring
  let V : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im}
  have hV_sub : V ⊆ U := fun w hw => ⟨hw.1, by intro h; subst h; simp [V] at hw⟩
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hV_conn : IsPreconnected V :=
    ((convex_halfSpace_re_gt (0 : ℝ)).inter (convex_halfSpace_im_gt (0 : ℝ))).isPreconnected
  have h_ev : riemannZeta =ᶠ[𝓝 ((2 : ℂ) + I)] E := by
    have hopen1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (show (1 : ℝ) < ((2 : ℂ) + I).re by norm_num)] with w hw
    exact hEq_gt1 w hw
  have hEqOn := ((hZ_diff.mono hV_sub).analyticOnNhd hV_open).eqOn_of_preconnected_of_eventuallyEq
    ((hE_diff.mono hV_sub).analyticOnNhd hV_open) hV_conn ⟨by norm_num, by norm_num⟩ h_ev
  have hseq : Tendsto (fun k : ℕ => (1 / 2 : ℂ) + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)
      atTop (𝓝 (1 / 2 : ℂ)) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h0c : Tendsto (fun k : ℕ => ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℂ))).add (h0c.mul tendsto_const_nhds)
  have hhalf_U : (1 / 2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hZ_cont : ContinuousAt riemannZeta (1 / 2) :=
    (hZ_diff.differentiableAt (hU_open.mem_nhds hhalf_U)).continuousAt
  have hE_cont : ContinuousAt E (1 / 2) :=
    (hE_diff.differentiableAt (hU_open.mem_nhds hhalf_U)).continuousAt
  have hhalf_eq : riemannZeta (1 / 2) = E (1 / 2) := by
    apply tendsto_nhds_unique (hZ_cont.tendsto.comp hseq)
    refine (hE_cont.tendsto.comp hseq).congr fun k => ?_
    have hk_V : (1 / 2 : ℂ) + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I ∈ V := by
      refine ⟨by norm_num, ?_⟩
      simp only [add_im, div_ofNat_im, one_im, zero_div, mul_im, ofReal_re, I_im, mul_one,
        ofReal_im, I_re, mul_zero, add_zero, zero_add]
      positivity
    exact (hEqOn hk_V).symm
  rw [hhalf_eq]
  have hsum_half : Summable (fun n : ℕ => emTerm n (1 / 2)) :=
    Summable.of_norm_bounded (g := fun n : ℕ => ‖(1 / 2 : ℂ)‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))
      ((summable_nat_succ_rpow_neg (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _)
      (fun n => by
        have h := norm_emTerm_le n (s := 1 / 2) (by norm_num) (by norm_num)
        have hre : -((1 / 2 : ℂ).re) - 1 = -(3 / 2 : ℝ) := by norm_num
        rwa [hre] at h)
  have hre_tsum := (Complex.reCLM.hasSum hsum_half.hasSum).tsum_eq
  simp only [Complex.reCLM_apply] at hre_tsum
  dsimp [E]
  rw [← hre_tsum]
  have h1 : (1 / ((1 / 2 : ℂ) - 1)).re = -2 := by
    rw [show (1 : ℂ) / ((1 / 2 : ℂ) - 1) = (-2 : ℂ) by norm_num]
    norm_num
  rw [h1]
  congr 1; congr 1; ext n
  simp only [emTerm]
  have hcast1 : ((n + 1 : ℕ) : ℂ) ^ (-(1 / 2 : ℂ)) = ((1 / Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg (by positivity), one_div]
  have hcast2 : ((n + 1 : ℕ) : ℂ) ^ (1 - (1 / 2 : ℂ)) = ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [show (1 - (1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity)]
    congr 1; rw [Real.sqrt_eq_rpow]
  have hcast3 : ((n + 2 : ℕ) : ℂ) ^ (1 - (1 / 2 : ℂ)) = ((Real.sqrt ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [show (1 - (1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity)]
    congr 1; rw [Real.sqrt_eq_rpow]
  rw [hcast1, hcast2, hcast3]
  rw [show (((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) - (Real.sqrt ((n + 2 : ℕ) : ℝ) : ℂ)) / ((1 / 2 : ℂ) - 1)) =
      ((2 * (Real.sqrt ((n + 2 : ℕ) : ℝ) - Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) by
    push_cast; ring]
  rw [← Complex.ofReal_sub, Complex.ofReal_re]

private lemma mid_sqrt_gap_le {m : ℝ} (hm : 2 ≤ m) :
    |1 / Real.sqrt m - 2 * (Real.sqrt (m + 1 / 2) - Real.sqrt (m - 1 / 2))| ≤
      2 * (1 / (m - 1 / 2) ^ (3 / 2 : ℝ) - 1 / (m + 1 / 2) ^ (3 / 2 : ℝ)) := by
  have hsq_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  have hsqp_pos : 0 < Real.sqrt (m + 1 / 2) := Real.sqrt_pos.mpr (by linarith)
  have hsqm_pos : 0 < Real.sqrt (m - 1 / 2) := Real.sqrt_pos.mpr (by linarith)
  have hdiff : Real.sqrt (m + 1 / 2) - Real.sqrt (m - 1 / 2) =
      1 / (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2)) := by
    rw [eq_div_iff (by linarith)]
    have : (Real.sqrt (m + 1 / 2) - Real.sqrt (m - 1 / 2)) *
        (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2)) =
        (Real.sqrt (m + 1 / 2)) ^ 2 - (Real.sqrt (m - 1 / 2)) ^ 2 := by ring
    rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  have hsum_le : Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2) ≤ 2 * Real.sqrt m := by
    have hsq : (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2)) ^ 2 ≤ (2 * Real.sqrt m) ^ 2 := by
      rw [add_sq, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
        Real.sq_sqrt (by linarith)]
      have hprod : Real.sqrt (m + 1 / 2) * Real.sqrt (m - 1 / 2) ≤ m := by
        rw [← Real.sqrt_mul (by linarith)]
        calc Real.sqrt ((m + 1 / 2) * (m - 1 / 2)) ≤ Real.sqrt (m ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = m := Real.sqrt_sq (by linarith)
      linarith
    nlinarith
  have hgap : 2 * Real.sqrt m - (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2)) ≤
      1 / (4 * m * Real.sqrt m) := by
    have h1 : (2 * Real.sqrt m - (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2))) *
        (2 * Real.sqrt m + (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2))) =
        2 * (m - Real.sqrt (m ^ 2 - 1 / 4)) := by
      have hmul : Real.sqrt (m + 1 / 2) * Real.sqrt (m - 1 / 2) = Real.sqrt (m ^ 2 - 1 / 4) := by
        rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
      have hexp : (2 * Real.sqrt m) ^ 2 - (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2)) ^ 2 =
          2 * (m - Real.sqrt (m ^ 2 - 1 / 4)) := by
        rw [mul_pow, add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
          Real.sq_sqrt (by linarith), mul_assoc, hmul]; ring
      linarith [hexp]
    have h2 : m - Real.sqrt (m ^ 2 - 1 / 4) = (1 / 4) / (m + Real.sqrt (m ^ 2 - 1 / 4)) := by
      rw [eq_div_iff (by positivity)]
      have h3 : (m - Real.sqrt (m ^ 2 - 1 / 4)) * (m + Real.sqrt (m ^ 2 - 1 / 4)) =
          m ^ 2 - (Real.sqrt (m ^ 2 - 1 / 4)) ^ 2 := by ring
      rw [h3, Real.sq_sqrt (by nlinarith)]; ring
    have hden1 : 2 * Real.sqrt m ≤ 2 * Real.sqrt m + (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2)) := by
      linarith
    have hden2 : m ≤ m + Real.sqrt (m ^ 2 - 1 / 4) := by linarith [Real.sqrt_nonneg (m ^ 2 - 1 / 4)]
    have hstep : 2 * (m - Real.sqrt (m ^ 2 - 1 / 4)) ≤ 1 / (2 * m) := by
      rw [h2]
      have : (1 / 4 : ℝ) / (m + Real.sqrt (m ^ 2 - 1 / 4)) ≤ (1 / 4) / m :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) hden2
      have h4 : 2 * ((1 / 4 : ℝ) / m) = 1 / (2 * m) := by ring
      linarith
    have hstep2 : (2 * Real.sqrt m - (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2))) *
        (2 * Real.sqrt m) ≤ 1 / (2 * m) := by
      have : 0 ≤ 2 * Real.sqrt m - (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2)) := by linarith
      have := mul_le_mul_of_nonneg_left hden1 this
      linarith
    rw [le_div_iff₀ (by positivity)]
    have hmul_m : (2 * Real.sqrt m - (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2))) *
        (4 * m * Real.sqrt m) =
        2 * m * ((2 * Real.sqrt m - (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2))) * (2 * Real.sqrt m)) := by
      ring
    rw [hmul_m]
    have hmul2 := mul_le_mul_of_nonneg_left hstep2 (show 0 ≤ 2 * m by linarith)
    have hcancel : 2 * m * (1 / (2 * m)) = 1 := by field_simp [(show m ≠ 0 by linarith)]
    linarith
  have hval_nonpos : 1 / Real.sqrt m - 2 * (Real.sqrt (m + 1 / 2) - Real.sqrt (m - 1 / 2)) ≤ 0 := by
    rw [hdiff]
    have h1 : 1 / Real.sqrt m = 2 / (2 * Real.sqrt m) := by field_simp [hsq_pos.ne']
    rw [h1, mul_one_div]
    have h2 : 2 / (2 * Real.sqrt m) ≤ 2 / (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2)) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hsum_le
    linarith
  rw [abs_of_nonpos hval_nonpos, neg_sub, hdiff]
  have h2 : 2 * (1 / (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2))) - 1 / Real.sqrt m =
      (2 * Real.sqrt m - (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2))) /
        (Real.sqrt m * (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2))) := by
    field_simp [hsq_pos.ne', (show Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2) ≠ 0 by linarith)]
  rw [h2]
  have hden_ge : Real.sqrt m ≤ Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2) := by
    have : Real.sqrt m ≤ Real.sqrt (m + 1 / 2) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hbound1 : (2 * Real.sqrt m - (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2))) /
      (Real.sqrt m * (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2))) ≤
      1 / (4 * m ^ 2 * Real.sqrt m) := by
    calc (2 * Real.sqrt m - (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2))) /
          (Real.sqrt m * (Real.sqrt (m + 1 / 2) + Real.sqrt (m - 1 / 2)))
        ≤ (1 / (4 * m * Real.sqrt m)) / (Real.sqrt m * Real.sqrt m) :=
          div_le_div₀ (by positivity) hgap (by positivity)
            (mul_le_mul_of_nonneg_left hden_ge hsq_pos.le)
      _ = 1 / (4 * m ^ 2 * Real.sqrt m) := by
          rw [Real.mul_self_sqrt (by linarith), div_div]; ring
  have hmvt : 1 / (8 * m ^ 2 * Real.sqrt m) ≤
      1 / (m - 1 / 2) ^ (3 / 2 : ℝ) - 1 / (m + 1 / 2) ^ (3 / 2 : ℝ) := by
    let f : ℝ → ℝ := fun t => -(t ^ (-(3 / 2 : ℝ)))
    have hf_diff : ∀ t ∈ Icc (m - 1 / 2) (m + 1 / 2),
        HasDerivAt f ((3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ))) t := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have h : HasDerivAt f (-(-(3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ) - 1))) t :=
        (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl ht0.ne')).neg
      have hsimp : -(-(3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ) - 1)) = (3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ)) := by
        rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring
      rwa [hsimp] at h
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f
      (fun t => (3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ))) (by linarith)
      (fun t ht => (hf_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => hf_diff t ⟨ht.1.le, ht.2.le⟩)
    have hc_le : c ≤ 2 * m := by linarith [hc.2]
    have hc0 : 0 < c := by linarith [hc.1]
    have hdiff_eq : 1 / (m - 1 / 2) ^ (3 / 2 : ℝ) - 1 / (m + 1 / 2) ^ (3 / 2 : ℝ) =
        (3 / 2 : ℝ) * c ^ (-(5 / 2 : ℝ)) := by
      have h1 : (m + 1 / 2) - (m - 1 / 2) = 1 := by ring
      rw [h1, div_one] at hceq
      dsimp [f] at hceq
      rw [Real.rpow_neg (show 0 ≤ m + 1 / 2 by linarith),
        Real.rpow_neg (show 0 ≤ m - 1 / 2 by linarith)] at hceq
      have ha : 1 / (m - 1 / 2) ^ (3 / 2 : ℝ) = ((m - 1 / 2) ^ (3 / 2 : ℝ))⁻¹ := one_div _
      have hb : 1 / (m + 1 / 2) ^ (3 / 2 : ℝ) = ((m + 1 / 2) ^ (3 / 2 : ℝ))⁻¹ := one_div _
      rw [ha, hb]
      linarith
    rw [hdiff_eq, Real.rpow_neg hc0.le]
    have hpow_le : c ^ (5 / 2 : ℝ) ≤ (2 * m) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow hc0.le hc_le (by norm_num)
    have h2m : (2 * m) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 * (m ^ 2 * Real.sqrt m) := by
      rw [Real.mul_rpow (by norm_num) (by linarith)]
      have ha : (2 : ℝ) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
        rw [show (5 / 2 : ℝ) = (2 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
          ← Real.sqrt_eq_rpow]
        norm_num
      have hb : m ^ (5 / 2 : ℝ) = m ^ 2 * Real.sqrt m := by
        rw [show (5 / 2 : ℝ) = (2 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by linarith),
          ← Real.sqrt_eq_rpow]
        norm_cast
      rw [ha, hb]
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hle_final : c ^ (5 / 2 : ℝ) ≤ 8 * (m ^ 2 * Real.sqrt m) := by
      rw [h2m] at hpow_le
      nlinarith [mul_pos (sq_pos_of_pos (show 0 < m by linarith)) hsq_pos]
    have hinv : (8 * (m ^ 2 * Real.sqrt m))⁻¹ ≤ (c ^ (5 / 2 : ℝ))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hc0 _) hle_final
    have h1eq : 1 / (8 * m ^ 2 * Real.sqrt m) = (8 * (m ^ 2 * Real.sqrt m))⁻¹ := by
      rw [one_div]; ring_nf
    rw [h1eq]
    nlinarith [inv_pos.mpr (Real.rpow_pos_of_pos hc0 (5 / 2 : ℝ))]
  have h2eq : 2 * (1 / (8 * m ^ 2 * Real.sqrt m)) = 1 / (4 * m ^ 2 * Real.sqrt m) := by ring
  linarith

private lemma corr_sqrt_hasSum (M : ℕ) (hM : 1 ≤ M) :
    HasSum
      (fun j : ℕ =>
        2 * (Real.sqrt (((j + M + 1 : ℕ) : ℝ) + 1) - Real.sqrt (((j + M + 1 : ℕ) : ℝ) + 1 / 2)) -
        2 * (Real.sqrt ((j + M + 1 : ℕ) : ℝ) - Real.sqrt (((j + M + 1 : ℕ) : ℝ) - 1 / 2)))
      (-(2 * (Real.sqrt ((M + 1 : ℕ) : ℝ) - Real.sqrt ((M : ℝ) + 1 / 2)))) := by
  let corr : ℕ → ℝ := fun j =>
    2 * (Real.sqrt (((j + M + 1 : ℕ) : ℝ) + 1) - Real.sqrt (((j + M + 1 : ℕ) : ℝ) + 1 / 2)) -
    2 * (Real.sqrt ((j + M + 1 : ℕ) : ℝ) - Real.sqrt (((j + M + 1 : ℕ) : ℝ) - 1 / 2))
  have hneg_has : HasSum (fun j => -corr j)
      (2 * (Real.sqrt ((M + 1 : ℕ) : ℝ) - Real.sqrt ((M : ℝ) + 1 / 2))) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hp : ∀ N : ℕ, ∑ j ∈ Finset.range N, (-corr j) =
          2 * (Real.sqrt ((M + 1 : ℕ) : ℝ) - Real.sqrt ((M : ℝ) + 1 / 2)) -
          2 * (Real.sqrt ((N + M + 1 : ℕ) : ℝ) - Real.sqrt (((N + M : ℕ) : ℝ) + 1 / 2)) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp [corr]; push_cast; ring
      simp_rw [hp]
      have hlim : Tendsto (fun N : ℕ =>
          2 * (Real.sqrt ((N + M + 1 : ℕ) : ℝ) - Real.sqrt (((N + M : ℕ) : ℝ) + 1 / 2)))
          atTop (𝓝 0) := by
        refine squeeze_zero (g := fun N : ℕ => 1 / Real.sqrt (((N + M : ℕ) : ℝ) + 1 / 2)) (fun N => by
          have : Real.sqrt (((N + M : ℕ) : ℝ) + 1 / 2) ≤ Real.sqrt ((N + M + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by push_cast; linarith)
          linarith) (fun N => ?_) ?_
        · let x : ℝ := ((N + M : ℕ) : ℝ) + 1 / 2
          have hx : 0 < x := by dsimp [x]; positivity
          have hx1 : ((N + M + 1 : ℕ) : ℝ) = x + 1 / 2 := by dsimp [x]; push_cast; ring
          rw [hx1]
          have hdiff : Real.sqrt (x + 1 / 2) - Real.sqrt x =
              (1 / 2) / (Real.sqrt (x + 1 / 2) + Real.sqrt x) := by
            rw [eq_div_iff (by positivity)]
            have : (Real.sqrt (x + 1 / 2) - Real.sqrt x) * (Real.sqrt (x + 1 / 2) + Real.sqrt x) =
                (Real.sqrt (x + 1 / 2)) ^ 2 - (Real.sqrt x) ^ 2 := by ring
            rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
          rw [hdiff]
          have hle : (1 / 2 : ℝ) / (Real.sqrt (x + 1 / 2) + Real.sqrt x) ≤ 1 / (2 * Real.sqrt x) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [Real.sqrt_nonneg (x + 1 / 2)]
          have h2 : 2 * (1 / (2 * Real.sqrt x)) = 1 / Real.sqrt x := by
            field_simp [(Real.sqrt_pos.mpr hx).ne']
          linarith
        · exact tendsto_const_nhds.div_atTop
            (Real.tendsto_sqrt_atTop.comp
              ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M)).atTop_add tendsto_const_nhds))
      simpa using (tendsto_const_nhds (x := 2 * (Real.sqrt ((M + 1 : ℕ) : ℝ) -
        Real.sqrt ((M : ℝ) + 1 / 2)))).sub hlim
    · intro j
      dsimp [corr]
      let x : ℝ := ((j + M + 1 : ℕ) : ℝ)
      have hx : 1 ≤ x := by dsimp [x]; norm_cast; omega
      have hd1 : Real.sqrt x - Real.sqrt (x - 1 / 2) =
          (1 / 2) / (Real.sqrt x + Real.sqrt (x - 1 / 2)) := by
        rw [eq_div_iff (by positivity)]
        have : (Real.sqrt x - Real.sqrt (x - 1 / 2)) * (Real.sqrt x + Real.sqrt (x - 1 / 2)) =
            (Real.sqrt x) ^ 2 - (Real.sqrt (x - 1 / 2)) ^ 2 := by ring
        rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
      have hd2 : Real.sqrt (x + 1) - Real.sqrt (x + 1 / 2) =
          (1 / 2) / (Real.sqrt (x + 1) + Real.sqrt (x + 1 / 2)) := by
        rw [eq_div_iff (by positivity)]
        have : (Real.sqrt (x + 1) - Real.sqrt (x + 1 / 2)) * (Real.sqrt (x + 1) + Real.sqrt (x + 1 / 2)) =
            (Real.sqrt (x + 1)) ^ 2 - (Real.sqrt (x + 1 / 2)) ^ 2 := by ring
        rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
      have hle : Real.sqrt (x + 1) - Real.sqrt (x + 1 / 2) ≤ Real.sqrt x - Real.sqrt (x - 1 / 2) := by
        rw [hd1, hd2]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have h1 : Real.sqrt x ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt (by linarith)
        have h2 : Real.sqrt (x - 1 / 2) ≤ Real.sqrt (x + 1 / 2) := Real.sqrt_le_sqrt (by linarith)
        linarith
      linarith
  simpa [corr] using hneg_has.neg

private lemma sum_sqrt_tele (N : ℕ) :
    ∑ i ∈ Finset.range N, 2 * (Real.sqrt ((i + 2 : ℕ) : ℝ) - Real.sqrt ((i + 1 : ℕ) : ℝ)) =
      2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_inv_sqrt_approx (M : ℕ) (hM : 1 ≤ M) :
    |(∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ)) -
      ((riemannZeta (1 / 2)).re + 2 * Real.sqrt ((M : ℝ) + 1 / 2))| ≤ 2 / (M : ℝ) ^ (3 / 2 : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let term : ℕ → ℝ := fun n =>
    1 / Real.sqrt ((n + 1 : ℕ) : ℝ) -
      2 * (Real.sqrt ((n + 2 : ℕ) : ℝ) - Real.sqrt ((n + 1 : ℕ) : ℝ))
  have hterm_sum : Summable term := by
    have hle : ∀ n : ℕ, ‖term n‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      intro n
      set x : ℝ := ((n + 1 : ℕ) : ℝ) with hx_def
      have hx : 1 ≤ x := by rw [hx_def]; norm_cast; omega
      have hsq1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      have hsq2 : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
      have hdiff : Real.sqrt (x + 1) - Real.sqrt x = 1 / (Real.sqrt (x + 1) + Real.sqrt x) := by
        rw [eq_div_iff (by linarith)]
        have : (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x) =
            (Real.sqrt (x + 1)) ^ 2 - (Real.sqrt x) ^ 2 := by ring
        rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
      have hterm_eq : term n =
          (Real.sqrt (x + 1) - Real.sqrt x) / (Real.sqrt x * (Real.sqrt (x + 1) + Real.sqrt x)) := by
        have h2 : ((n + 2 : ℕ) : ℝ) = x + 1 := by rw [hx_def]; push_cast; ring
        dsimp only [term]
        rw [← hx_def, h2, hdiff]
        field_simp [hsq1.ne', (show Real.sqrt (x + 1) + Real.sqrt x ≠ 0 by linarith)]
        have hsqa : (Real.sqrt (x + 1)) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
        have hsqb : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (by linarith)
        linarith [show Real.sqrt (x + 1) ^ 2 - Real.sqrt x ^ 2 = 1 by linarith]
      have hnn : 0 ≤ term n := by
        rw [hterm_eq]
        have : Real.sqrt x ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt (by linarith)
        exact div_nonneg (by linarith) (by positivity)
      rw [Real.norm_of_nonneg hnn, hterm_eq, hdiff]
      have hden : 4 * x * Real.sqrt x ≤
          (Real.sqrt (x + 1) + Real.sqrt x) * (Real.sqrt x * (Real.sqrt (x + 1) + Real.sqrt x)) := by
        have hsq_le : Real.sqrt x ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt (by linarith)
        have hsum_ge : 2 * Real.sqrt x ≤ Real.sqrt (x + 1) + Real.sqrt x := by linarith
        have hsq_ge : 4 * x ≤ (Real.sqrt (x + 1) + Real.sqrt x) ^ 2 := by
          have : (2 * Real.sqrt x) ^ 2 ≤ (Real.sqrt (x + 1) + Real.sqrt x) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsum_ge 2
          rw [mul_pow, Real.sq_sqrt (by linarith)] at this; linarith
        nlinarith [sq (Real.sqrt (x + 1) + Real.sqrt x)]
      have h1 : 1 / (Real.sqrt (x + 1) + Real.sqrt x) /
          (Real.sqrt x * (Real.sqrt (x + 1) + Real.sqrt x)) ≤ 1 / (4 * x * Real.sqrt x) := by
        rw [div_div]
        exact one_div_le_one_div_of_le (by positivity) hden
      have h2 : 1 / (4 * x * Real.sqrt x) ≤ x ^ (-(3 / 2 : ℝ)) := by
        have hpow : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by linarith) (by norm_num)]
          norm_num
        rw [Real.rpow_neg (by linarith), ← one_div, ← hpow]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      exact h1.trans h2
    exact Summable.of_norm_bounded (summable_nat_succ_rpow_neg (by norm_num : (1 : ℝ) < 3 / 2)) hle
  have hshift := (hasSum_nat_add_iff' M).mpr hterm_sum.hasSum
  have hpart : ∑ i ∈ Finset.range M, term i =
      (∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ)) - 2 * Real.sqrt ((M + 1 : ℕ) : ℝ) + 2 := by
    have h1 : ∑ i ∈ Finset.range M, 1 / Real.sqrt ((i + 1 : ℕ) : ℝ) =
        ∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ) := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc]; rw [Finset.mem_range] at hi; omega
      · intro _ _ _ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; rfl
    simp only [term, Finset.sum_sub_distrib, h1, sum_sqrt_tele M]
    ring
  rw [hpart] at hshift
  let corr : ℕ → ℝ := fun j =>
    2 * (Real.sqrt (((j + M + 1 : ℕ) : ℝ) + 1) - Real.sqrt (((j + M + 1 : ℕ) : ℝ) + 1 / 2)) -
    2 * (Real.sqrt ((j + M + 1 : ℕ) : ℝ) - Real.sqrt (((j + M + 1 : ℕ) : ℝ) - 1 / 2))
  have hmid_has := hshift.add (corr_sqrt_hasSum M hM)
  have hmid_eq : ∀ j : ℕ, term (j + M) + corr j =
      1 / Real.sqrt ((j + M + 1 : ℕ) : ℝ) -
        2 * (Real.sqrt (((j + M + 1 : ℕ) : ℝ) + 1 / 2) -
          Real.sqrt (((j + M + 1 : ℕ) : ℝ) - 1 / 2)) := by
    intro j
    dsimp only [term, corr]
    have h1 : ((j + M + 2 : ℕ) : ℝ) = ((j + M + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h1]; ring
  have hmid_abs : ∀ j : ℕ, |term (j + M) + corr j| ≤
      2 * (1 / (((j + M + 1 : ℕ) : ℝ) - 1 / 2) ^ (3 / 2 : ℝ) -
        1 / (((j + M + 1 : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ)) := by
    intro j
    rw [hmid_eq j]
    exact mid_sqrt_gap_le (by norm_cast; omega)
  have hmaj_has : HasSum
      (fun j : ℕ => 2 * (1 / (((j + M + 1 : ℕ) : ℝ) - 1 / 2) ^ (3 / 2 : ℝ) -
        1 / (((j + M + 1 : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ)))
      (2 * (1 / ((M : ℝ) + 1 / 2) ^ (3 / 2 : ℝ))) := by
    have h0 : HasSum
        (fun j : ℕ => 1 / (((j + M + 1 : ℕ) : ℝ) - 1 / 2) ^ (3 / 2 : ℝ) -
          1 / (((j + M + 1 : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ))
        (1 / ((M : ℝ) + 1 / 2) ^ (3 / 2 : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hp : ∀ N : ℕ, ∑ j ∈ Finset.range N,
            (1 / (((j + M + 1 : ℕ) : ℝ) - 1 / 2) ^ (3 / 2 : ℝ) -
              1 / (((j + M + 1 : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ)) =
            1 / ((M : ℝ) + 1 / 2) ^ (3 / 2 : ℝ) -
              1 / (((N + M : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast; ring
        simp_rw [hp]
        have hlim : Tendsto (fun N : ℕ => (1 : ℝ) / (((N + M : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
              ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M)).atTop_add tendsto_const_nhds))
        simpa using (tendsto_const_nhds (x := (1 : ℝ) / ((M : ℝ) + 1 / 2) ^ (3 / 2 : ℝ))).sub hlim
      · intro j
        have h1 : (0 : ℝ) < ((j + M + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
        have h2 : 1 / (((j + M + 1 : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ) ≤
            1 / (((j + M + 1 : ℕ) : ℝ) - 1 / 2) ^ (3 / 2 : ℝ) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos h1 _)
            (Real.rpow_le_rpow h1.le (by linarith) (by norm_num))
        linarith
    exact h0.mul_left 2
  have hsum_norm : Summable (fun j : ℕ => ‖term (j + M) + corr j‖) :=
    hmaj_has.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
      simpa only [Real.norm_eq_abs] using hmid_abs j)
  have htarget_eq : (∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ)) -
      ((riemannZeta (1 / 2)).re + 2 * Real.sqrt ((M : ℝ) + 1 / 2)) =
      -(∑' j : ℕ, (term (j + M) + corr j)) := by
    rw [hmid_has.tsum_eq, zeta_half_re_eq_tsum]
    ring
  rw [htarget_eq, abs_neg, ← Real.norm_eq_abs]
  calc ‖∑' j : ℕ, (term (j + M) + corr j)‖
      ≤ ∑' j : ℕ, ‖term (j + M) + corr j‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j : ℕ, 2 * (1 / (((j + M + 1 : ℕ) : ℝ) - 1 / 2) ^ (3 / 2 : ℝ) -
          1 / (((j + M + 1 : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ)) :=
        Summable.tsum_le_tsum (fun j => by simpa only [Real.norm_eq_abs] using hmid_abs j)
          hsum_norm hmaj_has.summable
    _ = 2 * (1 / ((M : ℝ) + 1 / 2) ^ (3 / 2 : ℝ)) := hmaj_has.tsum_eq
    _ ≤ 2 / (M : ℝ) ^ (3 / 2 : ℝ) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hM_pos _)
          (Real.rpow_le_rpow hM_pos.le (by linarith) (by norm_num))

private lemma main_term_reduction (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K ≤ n)
    (hK_ge : (n : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ (K : ℝ))
    (hK_le : (K : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) (hn : 8 ≤ n) :
    let M := n ^ 2 / K ^ 2
    |((OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
        (riemannZeta (1 / 2)).re * (n : ℝ)) +
      ((∑ k ∈ Finset.Icc 1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)) +
        (∑ m ∈ Finset.Icc 1 M, psi ((n : ℝ) / Real.sqrt (m : ℝ))))| ≤ 100 := by
  intro M
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hM1 : 1 ≤ M := by
    dsimp [M]; exact Nat.div_pos (Nat.pow_le_pow_left hKn 2) (by positivity)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hhyp := hyperbola_identity n K hK1 hKn
  have hsum1 : ∑ k ∈ Finset.Icc 1 K, ((n ^ 2 / k ^ 2 : ℕ) : ℝ) =
      (n : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) - (K : ℝ) / 2 -
      ∑ k ∈ Finset.Icc 1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
    have hpt : ∀ k ∈ Finset.Icc 1 K,
        ((n ^ 2 / k ^ 2 : ℕ) : ℝ) =
          (n : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) - 1 / 2 - psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by have := (Finset.mem_Icc.mp hk).1; omega)
      have hdiv : ((n ^ 2 / k ^ 2 : ℕ) : ℝ) = (⌊(n : ℝ) ^ 2 / (k : ℝ) ^ 2⌋₊ : ℝ) := by
        congr 1
        have h1 : ⌊((n ^ 2 : ℕ) : ℝ) / ((k ^ 2 : ℕ) : ℝ)⌋₊ = n ^ 2 / k ^ 2 := by
          rw [Nat.floor_div_eq_div]
        push_cast at h1
        exact h1.symm
      rw [hdiv, natFloor_eq_sub_psi (by positivity), mul_one_div]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((K + 1 - 1 : ℕ) : ℝ) = (K : ℝ) := by simp
    rw [hcard]; ring
  have hsum2 : ∑ m ∈ Finset.Icc 1 M, ((Nat.sqrt (n ^ 2 / m) : ℕ) : ℝ) =
      (n : ℝ) * (∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ)) - (M : ℝ) / 2 -
      ∑ m ∈ Finset.Icc 1 M, psi ((n : ℝ) / Real.sqrt (m : ℝ)) := by
    have hpt : ∀ m ∈ Finset.Icc 1 M,
        ((Nat.sqrt (n ^ 2 / m) : ℕ) : ℝ) =
          (n : ℝ) * (1 / Real.sqrt (m : ℝ)) - 1 / 2 - psi ((n : ℝ) / Real.sqrt (m : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [natSqrt_div_eq_floor_div_sqrt n m hm1, natFloor_eq_sub_psi (by positivity), mul_one_div]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((M + 1 - 1 : ℕ) : ℝ) = (M : ℝ) := by simp
    rw [hcard]; ring
  let θ : ℝ := (n : ℝ) ^ 2 / (K : ℝ) ^ 2 - (M : ℝ)
  have hθ0 : 0 ≤ θ := by
    dsimp [θ, M]
    have : (M : ℝ) * (K : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast Nat.div_mul_le_self (n ^ 2) (K ^ 2)
    have h1 : (M : ℝ) ≤ (n : ℝ) ^ 2 / (K : ℝ) ^ 2 := (le_div_iff₀ (by positivity)).mpr this
    linarith
  have hθ1 : θ < 1 := by
    dsimp [θ, M]
    have h1 : n ^ 2 < (M + 1) * K ^ 2 := by
      have := Nat.lt_div_mul_add (a := n ^ 2) (show 0 < K ^ 2 by positivity)
      dsimp [M]; linarith
    have h2 : (n : ℝ) ^ 2 < ((M : ℝ) + 1) * (K : ℝ) ^ 2 := by exact_mod_cast h1
    have h3 : (n : ℝ) ^ 2 / (K : ℝ) ^ 2 < (M : ℝ) + 1 := (div_lt_iff₀ (by positivity)).mpr h2
    linarith
  have hK3_n2 : (K : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 8 := by
    have h1 : (K : ℝ) ^ 3 ≤ (2 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hK_pos.le hK_le 3
    have hpow : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have h2 : (2 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 8 * (n : ℝ) ^ 2 := by
      rw [mul_pow, hpow]; norm_num
    rw [div_le_iff₀ (by positivity)]; linarith
  have hn2_K3 : (n : ℝ) ^ 2 / (K : ℝ) ^ 3 ≤ 8 := by
    have h1 : ((n : ℝ) ^ (2 / 3 : ℝ) / 2) ^ 3 ≤ (K : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hK_ge 3
    have hpow : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have h2 : ((n : ℝ) ^ (2 / 3 : ℝ) / 2) ^ 3 = (n : ℝ) ^ 2 / 8 := by
      rw [div_pow, hpow]; norm_num
    rw [div_le_iff₀ (by positivity)]; linarith
  have hM_eq : (M : ℝ) + 1 / 2 = (n : ℝ) ^ 2 / (K : ℝ) ^ 2 + (1 / 2 - θ) := by dsimp [θ]; ring
  have hsqrt_err : |2 * (n : ℝ) * Real.sqrt ((M : ℝ) + 1 / 2) -
      (2 * (n : ℝ) ^ 2 / (K : ℝ) + (1 / 2 - θ) * (K : ℝ))| ≤ 4 := by
    let u : ℝ := (n : ℝ) / (K : ℝ)
    have hu : 0 < u := by positivity
    have hsq_diff : Real.sqrt ((M : ℝ) + 1 / 2) - u =
        (1 / 2 - θ) / (Real.sqrt ((M : ℝ) + 1 / 2) + u) := by
      rw [eq_div_iff (by positivity)]
      have : (Real.sqrt ((M : ℝ) + 1 / 2) - u) * (Real.sqrt ((M : ℝ) + 1 / 2) + u) =
          (Real.sqrt ((M : ℝ) + 1 / 2)) ^ 2 - u ^ 2 := by ring
      rw [this, Real.sq_sqrt (by linarith), hM_eq]
      dsimp [u]; field_simp [hK_pos.ne']; ring
    have halg : 2 * (n : ℝ) * Real.sqrt ((M : ℝ) + 1 / 2) -
        (2 * (n : ℝ) ^ 2 / (K : ℝ) + (1 / 2 - θ) * (K : ℝ)) =
        (1 / 2 - θ) * (K : ℝ) *
          ((u - Real.sqrt ((M : ℝ) + 1 / 2)) / (Real.sqrt ((M : ℝ) + 1 / 2) + u)) := by
      rw [show 2 * (n : ℝ) * Real.sqrt ((M : ℝ) + 1 / 2) -
          (2 * (n : ℝ) ^ 2 / (K : ℝ) + (1 / 2 - θ) * (K : ℝ)) =
          2 * (n : ℝ) * (Real.sqrt ((M : ℝ) + 1 / 2) - u) - (1 / 2 - θ) * (K : ℝ) by
        dsimp [u]; ring]
      rw [hsq_diff]
      dsimp [u]
      field_simp [hK_pos.ne', (show Real.sqrt ((M : ℝ) + 1 / 2) + (n : ℝ) / (K : ℝ) ≠ 0 by positivity)]
      ring
    rw [halg, abs_mul, abs_mul, abs_div, abs_of_pos hK_pos,
      abs_of_pos (show 0 < Real.sqrt ((M : ℝ) + 1 / 2) + u by positivity)]
    have hdiff_abs : |u - Real.sqrt ((M : ℝ) + 1 / 2)| ≤ (1 / 2) / u := by
      rw [abs_sub_comm, hsq_diff, abs_div,
        abs_of_pos (show 0 < Real.sqrt ((M : ℝ) + 1 / 2) + u by positivity)]
      have h1 : |1 / 2 - θ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact div_le_div₀ (by norm_num) h1 hu (by linarith [Real.sqrt_nonneg ((M : ℝ) + 1 / 2)])
    have hquot : |u - Real.sqrt ((M : ℝ) + 1 / 2)| / (Real.sqrt ((M : ℝ) + 1 / 2) + u) ≤
        (1 / 2) / u ^ 2 := by
      calc |u - Real.sqrt ((M : ℝ) + 1 / 2)| / (Real.sqrt ((M : ℝ) + 1 / 2) + u)
          ≤ ((1 / 2) / u) / u :=
            div_le_div₀ (by positivity) hdiff_abs hu (by linarith [Real.sqrt_nonneg ((M : ℝ) + 1 / 2)])
        _ = (1 / 2) / u ^ 2 := by rw [div_div, sq]
    have hθ_abs : |1 / 2 - θ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |1 / 2 - θ| * (K : ℝ) *
          (|u - Real.sqrt ((M : ℝ) + 1 / 2)| / (Real.sqrt ((M : ℝ) + 1 / 2) + u))
        ≤ (1 / 2) * (K : ℝ) * ((1 / 2) / u ^ 2) := by gcongr
      _ = (1 / 4 : ℝ) * ((K : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
          dsimp [u]; field_simp [hK_pos.ne', hn_pos.ne']; ring
      _ ≤ 4 := by linarith [hK3_n2]
  have hM_err : (n : ℝ) * (2 / (M : ℝ) ^ (3 / 2 : ℝ)) ≤ 64 := by
    have hM_ge : (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2) ≤ (M : ℝ) := by
      have h1 : 1 ≤ (M : ℝ) := by exact_mod_cast hM1
      have h2 : (n : ℝ) ^ 2 / (K : ℝ) ^ 2 - 1 ≤ (M : ℝ) := by linarith [hθ1]
      have h3 : (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2) = ((n : ℝ) ^ 2 / (K : ℝ) ^ 2) / 2 := by ring
      linarith
    have hpow : ((n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2)) ^ (3 / 2 : ℝ) ≤ (M : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hM_ge (by norm_num)
    have hsimp : ((n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2)) ^ (3 / 2 : ℝ) =
        (n : ℝ) ^ 3 / (2 * Real.sqrt 2 * (K : ℝ) ^ 3) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity)]
      have ha : ((n : ℝ) ^ 2) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hb : ((K : ℝ) ^ 2) ^ (3 / 2 : ℝ) = (K : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; norm_num
      have hc : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [ha, hb, hc]
    have hinv : (n : ℝ) * (2 / (M : ℝ) ^ (3 / 2 : ℝ)) ≤
        (n : ℝ) * (2 / ((n : ℝ) ^ 3 / (2 * Real.sqrt 2 * (K : ℝ) ^ 3))) := by
      gcongr; rw [← hsimp]; exact hpow
    have halg : (n : ℝ) * (2 / ((n : ℝ) ^ 3 / (2 * Real.sqrt 2 * (K : ℝ) ^ 3))) =
        4 * Real.sqrt 2 * ((K : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
      field_simp [hn_pos.ne', hK_pos.ne']; ring
    rw [halg] at hinv
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [hK3_n2, show 0 ≤ (K : ℝ) ^ 3 / (n : ℝ) ^ 2 by positivity]
  have h1_approx := sum_inv_sq_approx K hK1
  have h2_approx := sum_inv_sqrt_approx M hM1
  have h1_scaled : |(n : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) -
      ((riemannZeta 2).re * (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (K : ℝ) + (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2))| ≤ 16 := by
    have heq : (n : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) -
        ((riemannZeta 2).re * (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (K : ℝ) + (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2)) =
        (n : ℝ) ^ 2 * ((∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) -
          ((riemannZeta 2).re - 1 / (K : ℝ) + 1 / (2 * (K : ℝ) ^ 2))) := by ring
    rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    calc (n : ℝ) ^ 2 * |(∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) -
            ((riemannZeta 2).re - 1 / (K : ℝ) + 1 / (2 * (K : ℝ) ^ 2))|
        ≤ (n : ℝ) ^ 2 * (2 / (K : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h1_approx (by positivity)
      _ = 2 * ((n : ℝ) ^ 2 / (K : ℝ) ^ 3) := by ring
      _ ≤ 16 := by linarith [hn2_K3]
  have h2_scaled : |(n : ℝ) * (∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ)) -
      ((riemannZeta (1 / 2)).re * (n : ℝ) + 2 * (n : ℝ) * Real.sqrt ((M : ℝ) + 1 / 2))| ≤ 64 := by
    have heq : (n : ℝ) * (∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ)) -
        ((riemannZeta (1 / 2)).re * (n : ℝ) + 2 * (n : ℝ) * Real.sqrt ((M : ℝ) + 1 / 2)) =
        (n : ℝ) * ((∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ)) -
          ((riemannZeta (1 / 2)).re + 2 * Real.sqrt ((M : ℝ) + 1 / 2))) := by ring
    rw [heq, abs_mul, abs_of_pos hn_pos]
    exact (mul_le_mul_of_nonneg_left h2_approx hn_pos.le).trans hM_err
  have hcancel :
      ((OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
          (riemannZeta (1 / 2)).re * (n : ℝ)) +
        ((∑ k ∈ Finset.Icc 1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)) +
          (∑ m ∈ Finset.Icc 1 M, psi ((n : ℝ) / Real.sqrt (m : ℝ)))) =
      ((n : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) -
        ((riemannZeta 2).re * (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (K : ℝ) + (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2))) +
      ((n : ℝ) * (∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ)) -
        ((riemannZeta (1 / 2)).re * (n : ℝ) + 2 * (n : ℝ) * Real.sqrt ((M : ℝ) + 1 / 2))) +
      (2 * (n : ℝ) * Real.sqrt ((M : ℝ) + 1 / 2) -
        (2 * (n : ℝ) ^ 2 / (K : ℝ) + (1 / 2 - θ) * (K : ℝ))) +
      θ / 2 := by
    rw [hhyp, hsum1, hsum2]
    have hM_def : (M : ℝ) = (n : ℝ) ^ 2 / (K : ℝ) ^ 2 - θ := by dsimp [θ]; ring
    rw [hM_def]
    field_simp [hK_pos.ne']
    ring
  rw [hcancel]
  have hθ_half : |θ / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have htri1 := abs_add_le
    (((n : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) -
        ((riemannZeta 2).re * (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (K : ℝ) + (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2))) +
      ((n : ℝ) * (∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ)) -
        ((riemannZeta (1 / 2)).re * (n : ℝ) + 2 * (n : ℝ) * Real.sqrt ((M : ℝ) + 1 / 2))) +
      (2 * (n : ℝ) * Real.sqrt ((M : ℝ) + 1 / 2) -
        (2 * (n : ℝ) ^ 2 / (K : ℝ) + (1 / 2 - θ) * (K : ℝ)))) (θ / 2)
  have htri2 := abs_add_le
    (((n : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) -
        ((riemannZeta 2).re * (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (K : ℝ) + (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2))) +
      ((n : ℝ) * (∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ)) -
        ((riemannZeta (1 / 2)).re * (n : ℝ) + 2 * (n : ℝ) * Real.sqrt ((M : ℝ) + 1 / 2))))
    (2 * (n : ℝ) * Real.sqrt ((M : ℝ) + 1 / 2) -
      (2 * (n : ℝ) ^ 2 / (K : ℝ) + (1 / 2 - θ) * (K : ℝ)))
  have htri3 := abs_add_le
    ((n : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) -
      ((riemannZeta 2).re * (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (K : ℝ) + (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2)))
    ((n : ℝ) * (∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ)) -
      ((riemannZeta (1 / 2)).re * (n : ℝ) + 2 * (n : ℝ) * Real.sqrt ((M : ℝ) + 1 / 2)))
  linarith

/-! ## Part 2: Elementary Fejer-dyadic Erdos-Turan inequality for sawtooth sums -/

private noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  dsimp [e]
  rw [Complex.norm_exp]
  have : (2 * (Real.pi : ℂ) * I * (x : ℂ)).re = 0 := by simp
  rw [this, Real.exp_zero]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  dsimp [e]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma e_neg (x : ℝ) : e (-x) = conj (e x) := by
  dsimp [e]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma e_re (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  dsimp [e]
  have h : 2 * (Real.pi : ℂ) * I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [add_re, mul_re, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero,
    Complex.ofReal_re, Complex.ofReal_im]

private lemma e_im (x : ℝ) : (e x).im = Real.sin (2 * Real.pi * x) := by
  dsimp [e]
  have h : 2 * (Real.pi : ℂ) * I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [add_im, mul_im, I_re, I_im, mul_zero, mul_one, add_zero, zero_add,
    Complex.ofReal_re, Complex.ofReal_im]

private lemma e_add_int (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  rw [e_add]
  have hk : e (k : ℝ) = 1 := by
    dsimp [e]
    have h : 2 * (Real.pi : ℂ) * I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * I) := by ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  rw [hk, mul_one]

private lemma e_nat_mul (k : ℕ) (x : ℝ) : e ((k : ℝ) * x) = (e x) ^ k := by
  dsimp [e]
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h1 : e x - 1 = e (x / 2) * (e (x / 2) - e (-(x / 2))) := by
    rw [mul_sub, ← e_add, ← e_add]
    have ha : x / 2 + x / 2 = x := by ring
    have hb : x / 2 + -(x / 2) = 0 := by ring
    rw [ha, hb]; simp [e]
  have h2 : e (x / 2) - e (-(x / 2)) = (2 * Real.sin (Real.pi * x) : ℝ) * I := by
    apply Complex.ext
    · simp only [sub_re, e_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero]
      rw [show 2 * Real.pi * -(x / 2) = -(2 * Real.pi * (x / 2)) by ring, Real.cos_neg, sub_self]
    · simp only [sub_im, e_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      rw [show 2 * Real.pi * (x / 2) = Real.pi * x by ring,
        show 2 * Real.pi * -(x / 2) = -(Real.pi * x) by ring, Real.sin_neg]
      ring
  rw [h1, h2, norm_mul, norm_e, one_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private noncomputable def fejer (m : ℕ) (x : ℝ) : ℝ :=
  1 + 2 * ∑ h ∈ Finset.Ico 1 m, (1 - (h : ℝ) / (m : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * x)

private lemma fejer_eq_norm_sq_div {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (m : ℝ) * fejer m x = ‖∑ k ∈ Finset.range m, e ((k : ℝ) * x)‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsq : ‖∑ k ∈ Finset.range m, e ((k : ℝ) * x)‖ ^ 2 =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) := by
    rw [← Complex.normSq_eq_norm_sq]
    have hmul : (starRingEnd ℂ (∑ k ∈ Finset.range m, e ((k : ℝ) * x)) *
        ∑ j ∈ Finset.range m, e ((j : ℝ) * x)).re =
        ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) := by
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.re_sum]
      simp_rw [Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← e_neg, ← e_add, e_re]
      congr 1; ring
    have hnorm := congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := ∑ k ∈ Finset.range m, e ((k : ℝ) * x)))
    simp only [Complex.ofReal_re] at hnorm
    rw [hnorm, hmul]
  rw [hsq]
  -- Group pairs (j, k) by |j - k|
  have hsplit : ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
      Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) =
      (m : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 m, ((m - h : ℕ) : ℝ) * Real.cos (2 * Real.pi * (h : ℝ) * x) := by
    have hdiag : ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
        Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) =
        (∑ j ∈ Finset.range m, Real.cos (2 * Real.pi * (((j : ℝ) - (j : ℝ)) * x))) +
        (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range j, Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x))) +
        (∑ k ∈ Finset.range m, ∑ j ∈ Finset.range k, Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x))) := by
      have h1 : ∀ j ∈ Finset.range m,
          ∑ k ∈ Finset.range m, Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) =
          Real.cos (2 * Real.pi * (((j : ℝ) - (j : ℝ)) * x)) +
          (∑ k ∈ Finset.range j, Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x))) +
          (∑ k ∈ Finset.Ioo j m, Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x))) := by
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        have hunion : Finset.range m = {j} ∪ Finset.range j ∪ Finset.Ioo j m := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
          omega
        have hd1 : Disjoint ({j} : Finset ℕ) (Finset.range j) := by
          rw [Finset.disjoint_singleton_left, Finset.mem_range]; omega
        have hd2 : Disjoint ({j} ∪ Finset.range j) (Finset.Ioo j m) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_range] at hk1
          simp only [Finset.mem_Ioo] at hk2
          omega
        rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      -- Swap sum over j < k < m
      have hswap : ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ioo j m,
          Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) =
          ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range k,
            Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hp ⊢
          omega
        · intro p1 _ p2 _ h
          cases p1; cases p2; simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, h2⟩; cases eq_of_heq h2; rfl
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          exact ⟨⟨p.2, p.1⟩, by simp [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]; omega, rfl⟩
        · intro _ _; rfl
      exact hswap
    have hdiag_val : ∑ j ∈ Finset.range m, Real.cos (2 * Real.pi * (((j : ℝ) - (j : ℝ)) * x)) = (m : ℝ) := by
      simp
    have hsym : ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range k,
        Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) =
        ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range j,
          Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [show 2 * Real.pi * (((k : ℝ) - (j : ℝ)) * x) = -(2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) by ring,
        Real.cos_neg]
    have hlower : ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range j,
        Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) =
        ∑ h ∈ Finset.Ico 1 m, ((m - h : ℕ) : ℝ) * Real.cos (2 * Real.pi * (h : ℝ) * x) := by
      have hbij : ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range j,
          Real.cos (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) =
          ∑ h ∈ Finset.Ico 1 m, ∑ _k ∈ Finset.range (m - h),
            Real.cos (2 * Real.pi * (h : ℝ) * x) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
          omega
        · intro p1 hp1 p2 hp2 h
          cases p1; cases p2
          simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
          simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨h1, h2⟩
          have h2' := eq_of_heq h2
          subst h2'
          congr 1; omega
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hp
          refine ⟨⟨p.2 + p.1, p.2⟩, by simp [Finset.mem_sigma, Finset.mem_range]; omega, ?_⟩
          ext <;> simp
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          congr 1
          have hsub : ((p.1 - p.2 : ℕ) : ℝ) = (p.1 : ℝ) - (p.2 : ℝ) := Nat.cast_sub hp.2.le
          rw [hsub]; ring
      rw [hbij]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hdiag, hdiag_val, hsym, hlower]; ring
  rw [hsplit, fejer, mul_add, mul_one, ← mul_assoc, mul_comm (m : ℝ) 2, mul_assoc, Finset.mul_sum]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun h hh => ?_
  have hhm : h ≤ m := (Finset.mem_Ico.mp hh).2.le
  rw [Nat.cast_sub hhm]
  field_simp [hm_pos.ne']

private lemma fejer_nonneg {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : 0 ≤ fejer m x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h := fejer_eq_norm_sq_div hm x
  have hnn : 0 ≤ (m : ℝ) * fejer m x := by rw [h]; positivity
  exact nonneg_of_mul_nonneg_right hnn hm_pos

private lemma fejer_sin_sq_identity {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (Real.sin (Real.pi * x)) ^ 2 * ((m : ℝ) * fejer m x) =
      (Real.sin (Real.pi * (m : ℝ) * x)) ^ 2 := by
  rw [fejer_eq_norm_sq_div hm x]
  have hgeom : (e x - 1) * ∑ k ∈ Finset.range m, e ((k : ℝ) * x) = e ((m : ℝ) * x) - 1 := by
    simp_rw [e_nat_mul]
    rw [mul_comm, geom_sum_mul]
  have hnorm := congrArg (fun z : ℂ => ‖z‖ ^ 2) hgeom
  rw [norm_mul, mul_pow, norm_e_sub_one, norm_e_sub_one, mul_pow, mul_pow, sq_abs, sq_abs] at hnorm
  have harg : Real.pi * ((m : ℝ) * x) = Real.pi * (m : ℝ) * x := by ring
  rw [harg] at hnorm
  linarith

private lemma fejer_upper_bound {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 < |t|) (ht1 : |t| ≤ 1 / 2) :
    fejer m t ≤ 1 / (4 * (m : ℝ) * t ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hid := fejer_sin_sq_identity hm t
  have hsin_ge : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    have h1 := Real.mul_le_sin (show 0 ≤ Real.pi * |t| by positivity)
      (show Real.pi * |t| ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp [Real.pi_ne_zero]
    rw [h2] at h1
    have h3 : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
      have hsin_nn : 0 ≤ Real.sin (Real.pi * |t|) := by linarith
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht, abs_of_nonneg (by rwa [abs_of_nonneg ht] at hsin_nn)]
      · rw [abs_of_neg ht] at hsin_nn ⊢
        rw [show Real.pi * t = -(Real.pi * (-t)) by ring, Real.sin_neg, abs_neg, abs_of_nonneg hsin_nn]
    linarith
  have hsin_sq_ge : 4 * t ^ 2 ≤ (Real.sin (Real.pi * t)) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hsin_ge 2
    rw [mul_pow, sq_abs, sq_abs] at h
    linarith
  have hsin_sq_le : (Real.sin (Real.pi * (m : ℝ) * t)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have h1 : (4 * t ^ 2) * ((m : ℝ) * fejer m t) ≤ 1 := by
    have hnn : 0 ≤ (m : ℝ) * fejer m t := mul_nonneg hm_pos.le (fejer_nonneg hm t)
    nlinarith [hid, hsin_sq_ge, hsin_sq_le]
  have ht2_pos : 0 < t ^ 2 := by nlinarith [sq_abs t]
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma fejer_lower_bound {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : |t| ≤ 1 / (2 * (m : ℝ))) :
    (m : ℝ) / 3 ≤ fejer m t := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  by_cases ht0 : t = 0
  · subst ht0
    have h := fejer_eq_norm_sq_div hm 0
    have hsum : ∑ k ∈ Finset.range m, e ((k : ℝ) * 0) = (m : ℂ) := by
      simp [e]
    rw [hsum, Complex.norm_natCast] at h
    have hfeq : fejer m 0 = (m : ℝ) := by
      have : (m : ℝ) * fejer m 0 = (m : ℝ) * (m : ℝ) := by rw [← sq]; exact h
      exact mul_left_cancel₀ hm_pos.ne' this
    linarith
  · have ht_pos : 0 < |t| := abs_pos.mpr ht0
    have hid := fejer_sin_sq_identity hm t
    have hnum_ge : 2 * (m : ℝ) * |t| ≤ |Real.sin (Real.pi * (m : ℝ) * t)| := by
      have harg_le : Real.pi * (m : ℝ) * |t| ≤ Real.pi / 2 := by
        have h1 : (m : ℝ) * |t| ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_left ht hm_pos.le
          have hsimp : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp [hm_pos.ne']
          linarith
        nlinarith [Real.pi_pos]
      have h1 := Real.mul_le_sin (show 0 ≤ Real.pi * (m : ℝ) * |t| by positivity) harg_le
      have h2 : 2 / Real.pi * (Real.pi * (m : ℝ) * |t|) = 2 * (m : ℝ) * |t| := by
        field_simp [Real.pi_ne_zero]
      rw [h2] at h1
      have h3 : |Real.sin (Real.pi * (m : ℝ) * t)| = Real.sin (Real.pi * (m : ℝ) * |t|) := by
        have hsin_nn : 0 ≤ Real.sin (Real.pi * (m : ℝ) * |t|) := by linarith [mul_pos hm_pos ht_pos]
        rcases le_or_gt 0 t with ht' | ht'
        · rw [abs_of_nonneg ht'] at hsin_nn ⊢; exact abs_of_nonneg hsin_nn
        · rw [abs_of_neg ht'] at hsin_nn ⊢
          rw [show Real.pi * (m : ℝ) * t = -(Real.pi * (m : ℝ) * (-t)) by ring,
            Real.sin_neg, abs_neg, abs_of_nonneg hsin_nn]
      linarith
    have hden_le : |Real.sin (Real.pi * t)| ≤ Real.pi * |t| := by
      have h := Real.abs_sin_le_abs (x := Real.pi * t)
      rw [abs_mul, abs_of_pos Real.pi_pos] at h
      exact h
    have hnum_sq : 4 * (m : ℝ) ^ 2 * t ^ 2 ≤ (Real.sin (Real.pi * (m : ℝ) * t)) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hnum_ge 2
      rw [mul_pow, mul_pow, sq_abs, sq_abs] at h
      linarith
    have hden_sq : (Real.sin (Real.pi * t)) ^ 2 ≤ Real.pi ^ 2 * t ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hden_le 2
      rw [mul_pow, sq_abs, sq_abs] at h
      linarith
    have hpi_sq : Real.pi ^ 2 ≤ 12 := by
      have h1 : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    have hmul : (Real.pi ^ 2 * t ^ 2) * ((m : ℝ) * fejer m t) ≥ 4 * (m : ℝ) ^ 2 * t ^ 2 := by
      have hnn : 0 ≤ (m : ℝ) * fejer m t := mul_nonneg hm_pos.le (fejer_nonneg hm t)
      nlinarith [hid, hnum_sq, hden_sq]
    have h12 : 4 * (m : ℝ) ^ 2 * t ^ 2 ≤ 12 * t ^ 2 * ((m : ℝ) * fejer m t) := by
      have hnn : 0 ≤ (m : ℝ) * fejer m t := mul_nonneg hm_pos.le (fejer_nonneg hm t)
      have h1 : Real.pi ^ 2 * t ^ 2 ≤ 12 * t ^ 2 := mul_le_mul_of_nonneg_right hpi_sq (sq_nonneg t)
      exact hmul.trans (mul_le_mul_of_nonneg_right h1 hnn)
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    have hcancel : (m : ℝ) ≤ 3 * fejer m t := by
      have h1 : (4 * (m : ℝ) * t ^ 2) * (m : ℝ) ≤ (4 * (m : ℝ) * t ^ 2) * (3 * fejer m t) := by
        linarith
      exact le_of_mul_le_mul_left h1 (by positivity)
    linarith

private lemma fejer_periodic (m : ℕ) (x : ℝ) (k : ℤ) : fejer m (x + (k : ℝ)) = fejer m x := by
  dsimp [fejer]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  have harg : 2 * Real.pi * (h : ℝ) * (x + (k : ℝ)) =
      2 * Real.pi * (h : ℝ) * x + ((h : ℤ) * k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private lemma fejer_neg (m : ℕ) (x : ℝ) : fejer m (-x) = fejer m x := by
  dsimp [fejer]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show 2 * Real.pi * (h : ℝ) * (-x) = -(2 * Real.pi * (h : ℝ) * x) by ring, Real.cos_neg]

private lemma fejer_continuous (m : ℕ) : Continuous (fejer m) := by
  unfold fejer
  fun_prop

private lemma integral_fejer (m : ℕ) : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejer m t = 1 := by
  have hint_cos : ∀ h : ℕ, 1 ≤ h →
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * (h : ℝ) * t) = 0 := by
    intro h hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    let c : ℝ := 2 * Real.pi * (h : ℝ)
    have hc : c ≠ 0 := by dsimp [c]; positivity
    have hderiv : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun u : ℝ => Real.sin (c * u) / c) (Real.cos (c * t)) t := by
      intro t _
      have h1 := (Real.hasDerivAt_sin (c * t)).comp t ((hasDerivAt_id t).const_mul c)
      have h2 := h1.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => Real.cos (c * t)).intervalIntegrable _ _)
    rw [hftc]
    have ha : Real.sin (c * (1 / 2)) = 0 := by
      rw [show c * (1 / 2) = (h : ℝ) * Real.pi by dsimp [c]; ring]
      exact Real.sin_nat_mul_pi h
    have hb : Real.sin (c * (-1 / 2)) = 0 := by
      rw [show c * (-1 / 2) = -((h : ℝ) * Real.pi) by dsimp [c]; ring, Real.sin_neg,
        Real.sin_nat_mul_pi h, neg_zero]
    rw [ha, hb]; ring
  dsimp [fejer]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous (fun t => 2 * ∑ h ∈ Finset.Ico 1 m,
      (1 - (h : ℝ) / (m : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * t))).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show (1 / 2 : ℝ) - (-1 / 2 : ℝ) = 1 by ring, one_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · have hzero : ∑ h ∈ Finset.Ico 1 m, ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (1 - (h : ℝ) / (m : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * t) = 0 := by
      refine Finset.sum_eq_zero fun h hh => ?_
      rw [intervalIntegral.integral_const_mul, hint_cos h (Finset.mem_Ico.mp hh).1, mul_zero]
    rw [hzero, mul_zero, add_zero]
  · intro h _
    exact (by fun_prop : Continuous fun t : ℝ =>
      (1 - (h : ℝ) / (m : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * t)).intervalIntegrable _ _

private noncomputable def sawtoothSmooth (H : ℕ) (x : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ h ∈ Finset.Ico 1 H,
    (1 - (h : ℝ) / (H : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * x) / (h : ℝ)

private lemma sawtoothSmooth_eq_conv (H : ℕ) (x : ℝ) :
    sawtoothSmooth H x = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), psi (x - t) * fejer H t := by
  let u : ℝ := Int.fract x
  have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hu1 : u < 1 := Int.fract_lt_one x
  have hpsi_shift : ∀ t : ℝ, psi (x - t) = psi (u - t) := by
    intro t
    dsimp only [psi, u]
    have h : x - t = (Int.fract x - t) + (⌊x⌋ : ℝ) := by linarith [Int.fract_add_floor x]
    rw [h, Int.fract_add_intCast]
  have hsmooth_shift : sawtoothSmooth H x = sawtoothSmooth H u := by
    dsimp only [sawtoothSmooth, u]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1; congr 1
    have h1 : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
    conv_lhs => rw [h1]
    rw [show 2 * Real.pi * (h : ℝ) * (Int.fract x + (⌊x⌋ : ℝ)) =
      2 * Real.pi * (h : ℝ) * Int.fract x + ((h : ℤ) * ⌊x⌋ : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  rw [hsmooth_shift]
  simp_rw [hpsi_shift]
  have hconv_01 : sawtoothSmooth H u = ∫ y in (0 : ℝ)..1, (y - 1 / 2) * fejer H (u - y) := by
    have hint0 : ∫ y in (0 : ℝ)..1, (y - 1 / 2) = 0 := by
      have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => t ^ 2 / 2 - t / 2) (y - 1 / 2) y := by
        intro y _
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2 - t / 2) (2 * y ^ (2 - 1) / 2 - 1 / 2) y :=
          ((hasDerivAt_pow 2 y).div_const 2).sub ((hasDerivAt_id y).div_const 2)
        have hsimp : 2 * y ^ (2 - 1) / 2 - 1 / 2 = y - 1 / 2 := by ring
        rwa [hsimp] at h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun y : ℝ => y - 1 / 2).intervalIntegrable _ _)]
      norm_num
    have hint_cos : ∀ h : ℕ, 1 ≤ h →
        ∫ y in (0 : ℝ)..1, (y - 1 / 2) * Real.cos (2 * Real.pi * (h : ℝ) * y) = 0 := by
      intro h hh
      let c : ℝ := 2 * Real.pi * (h : ℝ)
      have hc : c ≠ 0 := by
        have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
        dsimp [c]; positivity
      let F : ℝ → ℝ := fun t => (t - 1 / 2) * Real.sin (c * t) / c + Real.cos (c * t) / c ^ 2
      have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((y - 1 / 2) * Real.cos (c * y)) y := by
        intro y _
        have hd1 : HasDerivAt (fun t => t - 1 / 2) 1 y := (hasDerivAt_id y).sub_const _
        have hd2 : HasDerivAt (fun t => Real.sin (c * t)) (Real.cos (c * y) * c) y := by
          have h := (Real.hasDerivAt_sin (c * y)).comp y ((hasDerivAt_id y).const_mul c)
          simpa [Function.comp_def] using h
        have hd3 : HasDerivAt (fun t => Real.cos (c * t)) (-Real.sin (c * y) * c) y := by
          have h := (Real.hasDerivAt_cos (c * y)).comp y ((hasDerivAt_id y).const_mul c)
          simpa [Function.comp_def, neg_mul] using h
        have hF := ((hd1.mul hd2).div_const c).add (hd3.div_const (c ^ 2))
        have hsimp : (1 * Real.sin (c * y) + (y - 1 / 2) * (Real.cos (c * y) * c)) / c +
            (-Real.sin (c * y) * c) / c ^ 2 = (y - 1 / 2) * Real.cos (c * y) := by
          field_simp [hc]; ring
        rwa [hsimp] at hF
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun y : ℝ => (y - 1 / 2) * Real.cos (c * y)).intervalIntegrable _ _)]
      dsimp [F]
      have hsin1 : Real.sin c = 0 := by
        rw [show c = ((2 * h : ℕ) : ℝ) * Real.pi by dsimp [c]; push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * h)
      have hcos1 : Real.cos c = 1 := by
        rw [show c = (h : ℤ) * (2 * Real.pi) by dsimp [c]; push_cast; ring]
        have := Real.cos_add_int_mul_two_pi 0 (h : ℤ)
        rw [zero_add, Real.cos_zero] at this
        exact this
      simp [hsin1, hcos1]
    have hint_sin : ∀ h : ℕ, 1 ≤ h →
        ∫ y in (0 : ℝ)..1, (y - 1 / 2) * Real.sin (2 * Real.pi * (h : ℝ) * y) =
          -1 / (2 * Real.pi * (h : ℝ)) := by
      intro h hh
      let c : ℝ := 2 * Real.pi * (h : ℝ)
      have hc : c ≠ 0 := by
        have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
        dsimp [c]; positivity
      let F : ℝ → ℝ := fun t => -((t - 1 / 2) * Real.cos (c * t)) / c + Real.sin (c * t) / c ^ 2
      have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((y - 1 / 2) * Real.sin (c * y)) y := by
        intro y _
        have hd1 : HasDerivAt (fun t => t - 1 / 2) 1 y := (hasDerivAt_id y).sub_const _
        have hd2 : HasDerivAt (fun t => Real.cos (c * t)) (-Real.sin (c * y) * c) y := by
          have h := (Real.hasDerivAt_cos (c * y)).comp y ((hasDerivAt_id y).const_mul c)
          simpa [Function.comp_def, neg_mul] using h
        have hd3 : HasDerivAt (fun t => Real.sin (c * t)) (Real.cos (c * y) * c) y := by
          have h := (Real.hasDerivAt_sin (c * y)).comp y ((hasDerivAt_id y).const_mul c)
          simpa [Function.comp_def] using h
        have hF := ((hd1.mul hd2).neg.div_const c).add (hd3.div_const (c ^ 2))
        have hsimp : -(1 * Real.cos (c * y) + (y - 1 / 2) * (-Real.sin (c * y) * c)) / c +
            (Real.cos (c * y) * c) / c ^ 2 = (y - 1 / 2) * Real.sin (c * y) := by
          field_simp [hc]; ring
        rwa [hsimp] at hF
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun y : ℝ => (y - 1 / 2) * Real.sin (c * y)).intervalIntegrable _ _)]
      dsimp [F]
      have hsin1 : Real.sin c = 0 := by
        rw [show c = ((2 * h : ℕ) : ℝ) * Real.pi by dsimp [c]; push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * h)
      have hcos1 : Real.cos c = 1 := by
        rw [show c = (h : ℤ) * (2 * Real.pi) by dsimp [c]; push_cast; ring]
        have := Real.cos_add_int_mul_two_pi 0 (h : ℤ)
        rw [zero_add, Real.cos_zero] at this
        exact this
      simp only [mul_one, mul_zero, hsin1, hcos1, Real.cos_zero, Real.sin_zero]
      dsimp [c]
      ring
    have hexpand : ∀ y : ℝ, (y - 1 / 2) * fejer H (u - y) =
        (y - 1 / 2) + 2 * ∑ h ∈ Finset.Ico 1 H,
          ((1 - (h : ℝ) / (H : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * u) *
            ((y - 1 / 2) * Real.cos (2 * Real.pi * (h : ℝ) * y)) +
          (1 - (h : ℝ) / (H : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * u) *
            ((y - 1 / 2) * Real.sin (2 * Real.pi * (h : ℝ) * y))) := by
      intro y
      dsimp [fejer]
      rw [mul_add, mul_one, mul_left_comm (y - 1 / 2) 2, Finset.mul_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [show 2 * Real.pi * (h : ℝ) * (u - y) =
        2 * Real.pi * (h : ℝ) * u - 2 * Real.pi * (h : ℝ) * y by ring, Real.cos_sub]
      ring
    simp_rw [hexpand]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun y : ℝ => y - 1 / 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y : ℝ => 2 * ∑ h ∈ Finset.Ico 1 H,
        ((1 - (h : ℝ) / (H : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * u) *
          ((y - 1 / 2) * Real.cos (2 * Real.pi * (h : ℝ) * y)) +
        (1 - (h : ℝ) / (H : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * u) *
          ((y - 1 / 2) * Real.sin (2 * Real.pi * (h : ℝ) * y)))).intervalIntegrable _ _),
      hint0, zero_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · have hterm_int : ∀ h ∈ Finset.Ico 1 H,
          ∫ y in (0 : ℝ)..1,
            ((1 - (h : ℝ) / (H : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * u) *
              ((y - 1 / 2) * Real.cos (2 * Real.pi * (h : ℝ) * y)) +
            (1 - (h : ℝ) / (H : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * u) *
              ((y - 1 / 2) * Real.sin (2 * Real.pi * (h : ℝ) * y))) =
          (1 - (h : ℝ) / (H : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * u) * (-1 / (2 * Real.pi * (h : ℝ))) := by
        intro h hh
        have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
        rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun y : ℝ => (1 - (h : ℝ) / (H : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * u) *
            ((y - 1 / 2) * Real.cos (2 * Real.pi * (h : ℝ) * y))).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun y : ℝ => (1 - (h : ℝ) / (H : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * u) *
            ((y - 1 / 2) * Real.sin (2 * Real.pi * (h : ℝ) * y))).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hint_cos h hh1, hint_sin h hh1, mul_zero, zero_add]
      rw [Finset.sum_congr rfl hterm_int, sawtoothSmooth, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
      have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
      field_simp [Real.pi_ne_zero, hh_ne]
    · intro h _
      exact (by fun_prop : Continuous fun y : ℝ =>
        (1 - (h : ℝ) / (H : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * u) *
          ((y - 1 / 2) * Real.cos (2 * Real.pi * (h : ℝ) * y)) +
        (1 - (h : ℝ) / (H : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * u) *
          ((y - 1 / 2) * Real.sin (2 * Real.pi * (h : ℝ) * y))).intervalIntegrable _ _
  rw [hconv_01]
  -- Now relate ∫ y in 0..1, (y - 1/2) * fejer H (u - y) to ∫ t in (-1/2)..(1/2), psi (u - t) * fejer H t
  have hae : ∫ y in (0 : ℝ)..1, (y - 1 / 2) * fejer H (u - y) =
      ∫ y in (0 : ℝ)..1, psi y * fejer H (u - y) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ y : ℝ ∂volume, y ≠ 1 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with y hy hy_mem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy_mem
    have hy0 : 0 ≤ y := hy_mem.1.le
    have hy1 : y < 1 := lt_of_le_of_ne hy_mem.2 hy
    have hfl : ⌊y⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hy0, hy1⟩
    simp [psi, Int.fract, hfl]
  rw [hae]
  have hsub : ∫ y in (0 : ℝ)..1, psi y * fejer H (u - y) =
      ∫ t in (u - 1)..u, psi (u - t) * fejer H t := by
    have h := intervalIntegral.integral_comp_sub_left (fun t => psi t * fejer H (u - t)) u
      (a := u - 1) (b := u)
    have h1 : u - (u - 1) = 1 := by ring
    have h2 : u - u = 0 := by ring
    rw [h1, h2] at h
    have h3 : ∀ t : ℝ, psi (u - t) * fejer H (u - (u - t)) = psi (u - t) * fejer H t := by
      intro t; congr 2; ring
    simp_rw [h3] at h
    exact h.symm
  rw [hsub]
  -- Use 1-periodicity of f t := psi (u - t) * fejer H t to shift [u-1, u] to [-1/2, 1/2]
  let f : ℝ → ℝ := fun t => psi (u - t) * fejer H t
  have hf_per : ∀ t : ℝ, f (t + 1) = f t := by
    intro t
    dsimp [f]
    have h1 : psi (u - (t + 1)) = psi (u - t) := by
      dsimp [psi]
      rw [show u - (t + 1) = (u - t) + ((-1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast]
    have h2 : fejer H (t + 1) = fejer H t := by
      simpa using fejer_periodic H t 1
    rw [h1, h2]
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
    intro a b
    have hpsi_m : Measurable (fun t : ℝ => psi (u - t)) := by
      unfold psi Int.fract
      exact ((measurable_const.sub measurable_id).sub
        (measurable_from_top.comp (Int.measurable_floor.comp (measurable_const.sub measurable_id)))).sub
        measurable_const
    have hfejer_m : Measurable (fejer H) := (fejer_continuous H).measurable
    have hbd : ∀ t : ℝ, ‖f t‖ ≤ ‖fejer H t‖ := by
      intro t
      dsimp only [f]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hpsi_le : |psi (u - t)| ≤ 1 := by
        rw [abs_le]
        dsimp [psi]
        constructor <;> linarith [Int.fract_nonneg (u - t), Int.fract_lt_one (u - t)]
      nlinarith [abs_nonneg (fejer H t)]
    exact ((fejer_continuous H).intervalIntegrable a b).mono_fun (hpsi_m.mul hfejer_m).aestronglyMeasurable
      (Eventually.of_forall hbd)
  change ∫ t in (u - 1)..u, f t = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f t
  by_cases hu_half : u ≤ 1 / 2
  · have h1 := (intervalIntegral.integral_add_adjacent_intervals (hf_int (u - 1) (-1 / 2))
      (hf_int (-1 / 2) u)).symm
    have h2 : ∫ t in (u - 1)..(-1 / 2 : ℝ), f t = ∫ t in u..(1 / 2 : ℝ), f t := by
      have h := intervalIntegral.integral_comp_add_right f 1 (a := u - 1) (b := -1 / 2)
      simp_rw [hf_per] at h
      rw [show u - 1 + 1 = u by ring, show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at h
      exact h
    rw [h1, h2, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hf_int (-1 / 2) u) (hf_int u (1 / 2))
  · have h1 := (intervalIntegral.integral_add_adjacent_intervals (hf_int (u - 1) (1 / 2))
      (hf_int (1 / 2) u)).symm
    have h2 : ∫ t in (1 / 2 : ℝ)..u, f t = ∫ t in (-1 / 2 : ℝ)..(u - 1), f t := by
      have h := intervalIntegral.integral_comp_add_right f 1 (a := -1 / 2) (b := u - 1)
      simp_rw [hf_per] at h
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring, show u - 1 + 1 = u by ring] at h
      exact h.symm
    rw [h1, h2, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hf_int (-1 / 2) (u - 1)) (hf_int (u - 1) (1 / 2))

private lemma abs_psi_sub_smooth_le {L : ℕ} (hL : 1 ≤ L) (x : ℝ) :
    let H : ℕ := 2 ^ L
    |psi x - sawtoothSmooth H x| ≤
      (6 / (H : ℝ)) * ∑ r ∈ Finset.range (L + 1), fejer (2 ^ r) x := by
  intro H
  have hH1 : 1 ≤ H := Nat.one_le_pow L 2 (by norm_num)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  let u : ℝ := Int.fract x
  have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hu1 : u < 1 := Int.fract_lt_one x
  have hfejer_shift : ∀ m : ℕ, fejer m x = fejer m u := by
    intro m
    have h1 : x = u + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
    conv_lhs => rw [h1]
    exact fejer_periodic m u ⌊x⌋
  -- First show |psi x - sawtoothSmooth H x| ≤ 1 always
  have herr_eq : sawtoothSmooth H x - psi x =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (psi (x - t) - psi x) * fejer H t := by
    rw [sawtoothSmooth_eq_conv H x]
    have hconst : psi x = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), psi x * fejer H t := by
      rw [intervalIntegral.integral_const_mul, integral_fejer H, mul_one]
    conv_lhs => rw [hconst]
    have h1 : IntervalIntegrable (fun t => psi (x - t) * fejer H t) volume (-1 / 2) (1 / 2) := by
      have hpsi_m : Measurable (fun t : ℝ => psi (x - t)) := by
        unfold psi Int.fract
        exact ((measurable_const.sub measurable_id).sub
          (measurable_from_top.comp (Int.measurable_floor.comp (measurable_const.sub measurable_id)))).sub
          measurable_const
      exact ((fejer_continuous H).intervalIntegrable _ _).mono_fun
        (hpsi_m.mul (fejer_continuous H).measurable).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          dsimp only
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          have : |psi (x - t)| ≤ 1 := by
            rw [abs_le]; dsimp [psi]
            constructor <;> linarith [Int.fract_nonneg (x - t), Int.fract_lt_one (x - t)]
          nlinarith [abs_nonneg (fejer H t)])
    have h2 : IntervalIntegrable (fun t => psi x * fejer H t) volume (-1 / 2) (1 / 2) :=
      ((fejer_continuous H).intervalIntegrable _ _).const_mul _
    rw [← intervalIntegral.integral_sub h1 h2]
    congr 1; ext t; ring
  have hdiff_le1 : ∀ t : ℝ, |psi (x - t) - psi x| ≤ 1 := by
    intro t
    dsimp [psi]
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg (x - t), Int.fract_lt_one (x - t),
      Int.fract_nonneg x, Int.fract_lt_one x]
  have hbd1 : |psi x - sawtoothSmooth H x| ≤ 1 := by
    rw [abs_sub_comm, herr_eq]
    calc |∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (psi (x - t) - psi x) * fejer H t|
        ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |(psi (x - t) - psi x) * fejer H t| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejer H t := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ ((fejer_continuous H).intervalIntegrable _ _) ?_
          · have hpsi_m : Measurable (fun t : ℝ => |(psi (x - t) - psi x) * fejer H t|) := by
              unfold psi Int.fract
              have hm1 : Measurable (fun t : ℝ => x - t - (⌊x - t⌋ : ℝ) - 1 / 2 - (x - (⌊x⌋ : ℝ) - 1 / 2)) :=
                (((measurable_const.sub measurable_id).sub
                  (measurable_from_top.comp (Int.measurable_floor.comp (measurable_const.sub measurable_id)))).sub
                  measurable_const).sub measurable_const
              exact (hm1.mul (fejer_continuous H).measurable).abs
            exact ((fejer_continuous H).intervalIntegrable _ _).mono_fun hpsi_m.aestronglyMeasurable
              (Eventually.of_forall fun t => by
                dsimp only
                rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (fejer_nonneg hH1 t),
                  Real.norm_of_nonneg (fejer_nonneg hH1 t)]
                nlinarith [hdiff_le1 t, fejer_nonneg hH1 t])
          · intro t _
            rw [abs_mul, abs_of_nonneg (fejer_nonneg hH1 t)]
            nlinarith [hdiff_le1 t, fejer_nonneg hH1 t]
      _ = 1 := integral_fejer H
  let d : ℝ := min u (1 - u)
  have hd0 : 0 ≤ d := le_min hu0 (by linarith)
  have hd_half : d ≤ 1 / 2 := by
    by_cases h : u ≤ 1 / 2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hfejer_d : ∀ m : ℕ, 1 ≤ m → d ≤ 1 / (2 * (m : ℝ)) → (m : ℝ) / 3 ≤ fejer m x := by
    intro m hm hdm
    rw [hfejer_shift m]
    by_cases hu_half : u ≤ 1 / 2
    · have hdu : d = u := min_eq_left (by linarith)
      rw [hdu] at hdm
      exact fejer_lower_bound hm (by rwa [abs_of_nonneg hu0])
    · have hdu : d = 1 - u := min_eq_right (by linarith)
      rw [hdu] at hdm
      have hper : fejer m u = fejer m (u - 1) := by
        have h := fejer_periodic m (u - 1) 1
        simpa [sub_add_cancel] using h
      rw [hper]
      apply fejer_lower_bound hm
      rw [abs_of_nonpos (by linarith)]; linarith
  by_cases hsmall : d ≤ 1 / (2 * (H : ℝ))
  · have hterm : (H : ℝ) / 3 ≤ fejer (2 ^ L) x := hfejer_d H hH1 hsmall
    have hsum_ge : fejer (2 ^ L) x ≤ ∑ r ∈ Finset.range (L + 1), fejer (2 ^ r) x :=
      Finset.single_le_sum (fun r _ => fejer_nonneg (Nat.one_le_pow r 2 (by norm_num)) x)
        (Finset.mem_range.mpr (Nat.lt_succ_self L))
    have h2 : 2 ≤ (6 / (H : ℝ)) * ∑ r ∈ Finset.range (L + 1), fejer (2 ^ r) x := by
      have hmul : (6 / (H : ℝ)) * ((H : ℝ) / 3) = 2 := by field_simp [hH_pos.ne']; ring
      have := mul_le_mul_of_nonneg_left (hterm.trans hsum_ge) (by positivity : (0 : ℝ) ≤ 6 / (H : ℝ))
      linarith
    linarith
  · push Not at hsmall
    have hd_pos : 0 < d := lt_trans (by positivity) hsmall
    have hbd_d : |psi x - sawtoothSmooth H x| ≤ 1 / (2 * (H : ℝ) * d) := by
      rw [abs_sub_comm, herr_eq]
      let g : ℝ → ℝ := fun t => (psi (x - t) - psi x) * fejer H t
      have hgm : Measurable g := by
        unfold g psi Int.fract
        have hm1 : Measurable (fun t : ℝ => x - t - (⌊x - t⌋ : ℝ) - 1 / 2 - (x - (⌊x⌋ : ℝ) - 1 / 2)) :=
          (((measurable_const.sub measurable_id).sub
            (measurable_from_top.comp (Int.measurable_floor.comp (measurable_const.sub measurable_id)))).sub
            measurable_const).sub measurable_const
        exact hm1.mul (fejer_continuous H).measurable
      have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
        intro a b
        exact ((fejer_continuous H).intervalIntegrable a b).mono_fun hgm.aestronglyMeasurable
          (Eventually.of_forall fun t => by
            dsimp only [g]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
            nlinarith [hdiff_le1 t, abs_nonneg (fejer H t)])
      have hsplit : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g t =
          (∫ t in (-1 / 2 : ℝ)..(-d), g t) + (∫ t in (-d)..d, g t) + (∫ t in d..(1 / 2 : ℝ), g t) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hg_int (-1 / 2) (-d)) (hg_int (-d) d),
          intervalIntegral.integral_add_adjacent_intervals (hg_int (-1 / 2) d) (hg_int d (1 / 2))]
      have hmid0 : ∫ t in (-d)..d, g t = 0 := by
        have hae : ∫ t in (-d)..d, g t = ∫ t in (-d)..d, (-t) * fejer H t := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ t : ℝ ∂volume, t ≠ -d ∧ t ≠ d := by
            have h1 : ∀ᵐ t : ℝ ∂volume, t ≠ -d := by rw [ae_iff]; simp
            have h2 : ∀ᵐ t : ℝ ∂volume, t ≠ d := by rw [ae_iff]; simp
            exact h1.and h2
          filter_upwards [hne] with t ⟨ht1, ht2⟩ ht_mem
          rw [Set.uIoc_of_le (by linarith : -d ≤ d)] at ht_mem
          have hlt1 : -d < t := ht_mem.1
          have hlt2 : t < d := lt_of_le_of_ne ht_mem.2 ht2
          have hu_t0 : 0 < u - t := by linarith [min_le_left u (1 - u)]
          have hu_t1 : u - t < 1 := by linarith [min_le_right u (1 - u)]
          have hpsi_eq : psi (x - t) - psi x = -t := by
            have h1 : psi (x - t) = psi (u - t) := by
              dsimp only [psi, u]
              rw [show x - t = (Int.fract x - t) + (⌊x⌋ : ℝ) by linarith [Int.fract_add_floor x],
                Int.fract_add_intCast]
            have h2 : psi x = u - 1 / 2 := rfl
            have hfl : ⌊u - t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hu_t0.le, hu_t1⟩
            rw [h1, h2]; dsimp only [psi, Int.fract]; rw [hfl]; simp
          dsimp [g]; rw [hpsi_eq]
        rw [hae]
        have hodd : ∫ t in (-d)..d, (-t) * fejer H t = -(∫ t in (-d)..d, (-t) * fejer H t) := by
          have h := intervalIntegral.integral_comp_neg (fun t => (-t) * fejer H t) (a := -d) (b := d)
          rw [neg_neg] at h
          have hneg : ∀ t : ℝ, (-(-t)) * fejer H (-t) = -((-t) * fejer H t) := by
            intro t; rw [fejer_neg]; ring
          simp_rw [hneg] at h
          rw [intervalIntegral.integral_neg] at h
          exact h.symm
        linarith
      have hinv_cont : ContinuousOn (fun t : ℝ => 1 / (4 * (H : ℝ) * t ^ 2)) (Set.uIcc d (1 / 2 : ℝ)) := by
        intro t ht
        rw [Set.uIcc_of_le hd_half] at ht
        have ht0 : 0 < t := lt_of_lt_of_le hd_pos ht.1
        have hden_ne : 4 * (H : ℝ) * t ^ 2 ≠ 0 := mul_ne_zero (by positivity) (pow_ne_zero 2 ht0.ne')
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) hden_ne).continuousWithinAt
      have hinv_int : ∫ t in d..(1 / 2 : ℝ), 1 / (4 * (H : ℝ) * t ^ 2) ≤ 1 / (4 * (H : ℝ) * d) := by
        have hderiv : ∀ t ∈ Set.uIcc d (1 / 2 : ℝ),
            HasDerivAt (fun s : ℝ => -(1 / (4 * (H : ℝ) * s))) (1 / (4 * (H : ℝ) * t ^ 2)) t := by
          intro t ht
          rw [Set.uIcc_of_le hd_half] at ht
          have ht0 : t ≠ 0 := (lt_of_lt_of_le hd_pos ht.1).ne'
          have hne4 : 4 * (H : ℝ) * t ≠ 0 := mul_ne_zero (by positivity) ht0
          have hd0 : HasDerivAt (fun s : ℝ => 4 * (H : ℝ) * s) (4 * (H : ℝ) * 1) t :=
            (hasDerivAt_id t).const_mul (4 * (H : ℝ))
          have hd1 : HasDerivAt (fun s : ℝ => 1 / (4 * (H : ℝ) * s))
              ((0 * (4 * (H : ℝ) * t) - 1 * (4 * (H : ℝ) * 1)) / (4 * (H : ℝ) * t) ^ 2) t :=
            (hasDerivAt_const t (1 : ℝ)).div hd0 hne4
          have h2 := hd1.neg
          have hsimp : -((0 * (4 * (H : ℝ) * t) - 1 * (4 * (H : ℝ) * 1)) / (4 * (H : ℝ) * t) ^ 2) =
              1 / (4 * (H : ℝ) * t ^ 2) := by
            field_simp [hH_pos.ne', ht0]; ring
          rwa [hsimp] at h2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinv_cont.intervalIntegrable]
        have hpos : 0 ≤ 1 / (4 * (H : ℝ) * (1 / 2)) := by positivity
        linarith
      have hright_bd : |∫ t in d..(1 / 2 : ℝ), g t| ≤ 1 / (4 * (H : ℝ) * d) := by
        calc |∫ t in d..(1 / 2 : ℝ), g t|
            ≤ ∫ t in d..(1 / 2 : ℝ), |g t| := intervalIntegral.abs_integral_le_integral_abs hd_half
          _ ≤ ∫ t in d..(1 / 2 : ℝ), 1 / (4 * (H : ℝ) * t ^ 2) := by
              refine intervalIntegral.integral_mono_on hd_half (hg_int d (1 / 2)).abs hinv_cont.intervalIntegrable ?_
              intro t ht
              dsimp [g]
              rw [abs_mul, abs_of_nonneg (fejer_nonneg hH1 t)]
              have ht0 : 0 < |t| := by rw [abs_of_pos (lt_of_lt_of_le hd_pos ht.1)]; exact lt_of_lt_of_le hd_pos ht.1
              have ht1 : |t| ≤ 1 / 2 := by rw [abs_of_pos (lt_of_lt_of_le hd_pos ht.1)]; exact ht.2
              have hf := fejer_upper_bound hH1 ht0 ht1
              nlinarith [hdiff_le1 t, fejer_nonneg hH1 t]
          _ ≤ 1 / (4 * (H : ℝ) * d) := hinv_int
      have hleft_bd : |∫ t in (-1 / 2 : ℝ)..(-d), g t| ≤ 1 / (4 * (H : ℝ) * d) := by
        have hneg_eq : ∫ t in (-1 / 2 : ℝ)..(-d), |g t| = ∫ t in d..(1 / 2 : ℝ), |g (-t)| := by
          have h := intervalIntegral.integral_comp_neg (fun t => |g t|) (a := d) (b := 1 / 2)
          rw [show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by ring] at h
          exact h.symm
        have hneg_int : IntervalIntegrable (fun t => |g (-t)|) volume d (1 / 2) := by
          exact ((fejer_continuous H).intervalIntegrable d (1 / 2)).mono_fun
            (hgm.comp measurable_neg).abs.aestronglyMeasurable
            (Eventually.of_forall fun t => by
              dsimp only [g]
              rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_mul, fejer_neg]
              nlinarith [hdiff_le1 (-t), abs_nonneg (fejer H t)])
        calc |∫ t in (-1 / 2 : ℝ)..(-d), g t|
            ≤ ∫ t in (-1 / 2 : ℝ)..(-d), |g t| :=
              intervalIntegral.abs_integral_le_integral_abs (by linarith)
          _ = ∫ t in d..(1 / 2 : ℝ), |g (-t)| := hneg_eq
          _ ≤ ∫ t in d..(1 / 2 : ℝ), 1 / (4 * (H : ℝ) * t ^ 2) := by
              refine intervalIntegral.integral_mono_on hd_half hneg_int hinv_cont.intervalIntegrable ?_
              intro t ht
              dsimp [g]
              rw [abs_mul, fejer_neg, abs_of_nonneg (fejer_nonneg hH1 t)]
              have ht0 : 0 < |t| := by rw [abs_of_pos (lt_of_lt_of_le hd_pos ht.1)]; exact lt_of_lt_of_le hd_pos ht.1
              have ht1 : |t| ≤ 1 / 2 := by rw [abs_of_pos (lt_of_lt_of_le hd_pos ht.1)]; exact ht.2
              have hf := fejer_upper_bound hH1 ht0 ht1
              nlinarith [hdiff_le1 (-t), fejer_nonneg hH1 t]
          _ ≤ 1 / (4 * (H : ℝ) * d) := hinv_int
      rw [hsplit, hmid0, add_zero]
      have htri := abs_add_le (∫ t in (-1 / 2 : ℝ)..(-d), g t) (∫ t in d..(1 / 2 : ℝ), g t)
      have hsum_eq : 1 / (4 * (H : ℝ) * d) + 1 / (4 * (H : ℝ) * d) = 1 / (2 * (H : ℝ) * d) := by
        field_simp [hH_pos.ne', hd_pos.ne']; ring
      linarith
    -- Find r ∈ {0, ..., L - 1} with 1 / (2^(r+2)) < d ≤ 1 / (2^(r+1))
    have hex_r : ∃ r : ℕ, r < L ∧ 1 / ((2 ^ (r + 2) : ℕ) : ℝ) < d ∧ d ≤ 1 / (2 * ((2 ^ r : ℕ) : ℝ)) := by
      -- Pick largest r < L with d ≤ 1 / (2 * 2^r), i.e. 2^(r+1) ≤ 1/d
      let S := (Finset.range L).filter (fun r => d ≤ 1 / (2 * ((2 ^ r : ℕ) : ℝ)))
      have h0_mem : 0 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range, pow_zero, Nat.cast_one, mul_one]
        exact ⟨by omega, hd_half⟩
      have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
      let r := S.max' hS_ne
      have hr_mem : r ∈ S := Finset.max'_mem S hS_ne
      have hr_lt : r < L := (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
      have hr_le : d ≤ 1 / (2 * ((2 ^ r : ℕ) : ℝ)) := (Finset.mem_filter.mp hr_mem).2
      refine ⟨r, hr_lt, ?_, hr_le⟩
      by_cases hr1 : r + 1 < L
      · have hnot : r + 1 ∉ S := fun hm => by
          have := Finset.le_max' S (r + 1) hm
          omega
        simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_le] at hnot
        have hgt := hnot hr1
        have heq : 2 * ((2 ^ (r + 1) : ℕ) : ℝ) = ((2 ^ (r + 2) : ℕ) : ℝ) := by
          rw [pow_succ, pow_succ]; push_cast; ring
        rwa [heq] at hgt
      · have hr_eq : r + 1 = L := by omega
        have heq : 2 * (H : ℝ) = ((2 ^ (r + 2) : ℕ) : ℝ) := by
          dsimp [H]; rw [← hr_eq, pow_succ]; push_cast; ring
        rw [← heq]; exact hsmall
    obtain ⟨r, hrL, hd_gt, hd_le⟩ := hex_r
    have hterm : ((2 ^ r : ℕ) : ℝ) / 3 ≤ fejer (2 ^ r) x :=
      hfejer_d (2 ^ r) (Nat.one_le_pow r 2 (by norm_num)) hd_le
    have hsum_ge : fejer (2 ^ r) x ≤ ∑ k ∈ Finset.range (L + 1), fejer (2 ^ k) x :=
      Finset.single_le_sum (fun k _ => fejer_nonneg (Nat.one_le_pow k 2 (by norm_num)) x)
        (Finset.mem_range.mpr (by omega))
    have hinv_d : 1 / (2 * (H : ℝ) * d) ≤ (6 / (H : ℝ)) * (((2 ^ r : ℕ) : ℝ) / 3) := by
      have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      have hd_gt' : 1 / (4 * ((2 ^ r : ℕ) : ℝ)) < d := by
        have : ((2 ^ (r + 2) : ℕ) : ℝ) = 4 * ((2 ^ r : ℕ) : ℝ) := by
          rw [pow_succ, pow_succ]; push_cast; ring
        rwa [this] at hd_gt
      have h1 : 1 / d < 4 * ((2 ^ r : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hd_pos]
        have := (div_lt_iff₀ (show (0 : ℝ) < 4 * ((2 ^ r : ℕ) : ℝ) by positivity)).mp hd_gt'
        linarith
      have h2 : 1 / (2 * (H : ℝ) * d) = (1 / (2 * (H : ℝ))) * (1 / d) := by ring
      have h3 : (6 / (H : ℝ)) * (((2 ^ r : ℕ) : ℝ) / 3) = (1 / (2 * (H : ℝ))) * (4 * ((2 ^ r : ℕ) : ℝ)) := by
        field_simp [hH_pos.ne']; ring
      rw [h2, h3]
      exact (mul_le_mul_of_nonneg_left h1.le (by positivity))
    have h4 : (6 / (H : ℝ)) * (((2 ^ r : ℕ) : ℝ) / 3) ≤
        (6 / (H : ℝ)) * ∑ k ∈ Finset.range (L + 1), fejer (2 ^ k) x :=
      mul_le_mul_of_nonneg_left (hterm.trans hsum_ge) (by positivity)
    linarith

private lemma erdos_turan_sawtooth {ι : Type*} (I : Finset ι) (f : ι → ℝ) {L : ℕ} (hL : 1 ≤ L) :
    let H : ℕ := 2 ^ L
    |∑ j ∈ I, psi (f j)| ≤
      (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (I.card : ℝ) +
      13 * ((L + 1 : ℕ) : ℝ) * ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
  intro H
  have hH1 : 1 ≤ H := Nat.one_le_pow L 2 (by norm_num)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  -- Split |∑ psi(f j)| ≤ |∑ sawtoothSmooth H (f j)| + ∑ |psi (f j) - sawtoothSmooth H (f j)|
  have htri : |∑ j ∈ I, psi (f j)| ≤
      |∑ j ∈ I, sawtoothSmooth H (f j)| + ∑ j ∈ I, |psi (f j) - sawtoothSmooth H (f j)| := by
    have heq : ∑ j ∈ I, psi (f j) =
        (∑ j ∈ I, sawtoothSmooth H (f j)) + ∑ j ∈ I, (psi (f j) - sawtoothSmooth H (f j)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    have h1 := abs_add_le (∑ j ∈ I, sawtoothSmooth H (f j)) (∑ j ∈ I, (psi (f j) - sawtoothSmooth H (f j)))
    have h2 := Finset.abs_sum_le_sum_abs (fun j => psi (f j) - sawtoothSmooth H (f j)) I
    linarith
  -- Bound 1: |∑ sawtoothSmooth H (f j)| ≤ ∑_{h=1}^{H-1} (1 / (π h)) ‖∑ e(h f j)‖
  have hbd_smooth : |∑ j ∈ I, sawtoothSmooth H (f j)| ≤
      ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
    dsimp [sawtoothSmooth]
    rw [← Finset.mul_sum, Finset.sum_comm, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    have h1 : |∑ h ∈ Finset.Ico 1 H, ∑ j ∈ I,
          (1 - (h : ℝ) / (H : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * f j) / (h : ℝ)| ≤
        ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h hh => ?_)
      have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
      have hhH : h < H := (Finset.mem_Ico.mp hh).2
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
      have hfactor : ∑ j ∈ I, (1 - (h : ℝ) / (H : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * f j) / (h : ℝ) =
          ((1 - (h : ℝ) / (H : ℝ)) / (h : ℝ)) * ∑ j ∈ I, Real.sin (2 * Real.pi * (h : ℝ) * f j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor, abs_mul]
      have hcoeff_nn : 0 ≤ 1 - (h : ℝ) / (H : ℝ) := by
        have : (h : ℝ) / (H : ℝ) ≤ 1 := (div_le_one hH_pos).mpr (by exact_mod_cast hhH.le)
        linarith
      have hcoeff_le : |(1 - (h : ℝ) / (H : ℝ)) / (h : ℝ)| ≤ 1 / (h : ℝ) := by
        rw [abs_of_nonneg (div_nonneg hcoeff_nn hh_pos.le)]
        apply div_le_div_of_nonneg_right _ hh_pos.le
        have : 0 ≤ (h : ℝ) / (H : ℝ) := by positivity
        linarith
      have hsin_le : |∑ j ∈ I, Real.sin (2 * Real.pi * (h : ℝ) * f j)| ≤ ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
        have him : ∑ j ∈ I, Real.sin (2 * Real.pi * (h : ℝ) * f j) =
            (∑ j ∈ I, e ((h : ℝ) * f j)).im := by
          rw [Complex.im_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [e_im]; congr 1; ring
        rw [him]
        exact Complex.abs_im_le_norm _
      exact mul_le_mul hcoeff_le hsin_le (abs_nonneg _) (by positivity)
    have hpi : 1 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
    calc (1 / Real.pi) * |∑ h ∈ Finset.Ico 1 H, ∑ j ∈ I,
            (1 - (h : ℝ) / (H : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * f j) / (h : ℝ)|
        ≤ 1 * ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ :=
          mul_le_mul hpi h1 (abs_nonneg _) zero_le_one
      _ = ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := one_mul _
  -- Bound 2: ∑ |psi (f j) - sawtoothSmooth H (f j)| ≤ (6/H) ∑_{r=0}^L ∑_j fejer (2^r) (f j)
  have hbd_fejer : ∀ r : ℕ, r ≤ L →
      ∑ j ∈ I, fejer (2 ^ r) (f j) ≤
        (I.card : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
    intro r hr
    dsimp [fejer]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_comm]
    have hsub : Finset.Ico 1 (2 ^ r) ⊆ Finset.Ico 1 H := by
      intro h hh
      simp only [Finset.mem_Ico] at hh ⊢
      exact ⟨hh.1, lt_of_lt_of_le hh.2 (Nat.pow_le_pow_right (by norm_num) hr)⟩
    have hsum_le : ∑ h ∈ Finset.Ico (1 : ℕ) (2 ^ r), ∑ j ∈ I,
          (1 - (h : ℝ) / ((2 ^ r : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * f j) ≤
        ∑ h ∈ Finset.Ico 1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
      calc ∑ h ∈ Finset.Ico (1 : ℕ) (2 ^ r), ∑ j ∈ I,
            (1 - (h : ℝ) / ((2 ^ r : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * f j)
          ≤ ∑ h ∈ Finset.Ico (1 : ℕ) (2 ^ r), ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
            refine Finset.sum_le_sum fun h hh => ?_
            rw [← Finset.mul_sum]
            have hh2r : h < 2 ^ r := (Finset.mem_Ico.mp hh).2
            have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
            have hcoeff_nn : 0 ≤ 1 - (h : ℝ) / ((2 ^ r : ℕ) : ℝ) := by
              have : (h : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤ 1 := (div_le_one h2r_pos).mpr (by exact_mod_cast hh2r.le)
              linarith
            have hcoeff_le1 : 1 - (h : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤ 1 := by
              have : 0 ≤ (h : ℝ) / ((2 ^ r : ℕ) : ℝ) := by positivity
              linarith
            have hcos_le : ∑ j ∈ I, Real.cos (2 * Real.pi * (h : ℝ) * f j) ≤
                ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
              have hre : ∑ j ∈ I, Real.cos (2 * Real.pi * (h : ℝ) * f j) =
                  (∑ j ∈ I, e ((h : ℝ) * f j)).re := by
                rw [Complex.re_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [e_re]; congr 1; ring
              rw [hre]
              exact Complex.re_le_norm _
            calc (1 - (h : ℝ) / ((2 ^ r : ℕ) : ℝ)) * ∑ j ∈ I, Real.cos (2 * Real.pi * (h : ℝ) * f j)
                ≤ (1 - (h : ℝ) / ((2 ^ r : ℕ) : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ :=
                  mul_le_mul_of_nonneg_left hcos_le hcoeff_nn
              _ ≤ 1 * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ :=
                  mul_le_mul_of_nonneg_right hcoeff_le1 (norm_nonneg _)
              _ = ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := one_mul _
        _ ≤ ∑ h ∈ Finset.Ico 1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    linarith
  have hbd_rem : ∑ j ∈ I, |psi (f j) - sawtoothSmooth H (f j)| ≤
      (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (I.card : ℝ) +
      12 * ((L + 1 : ℕ) : ℝ) * ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
    have h1 : ∑ j ∈ I, |psi (f j) - sawtoothSmooth H (f j)| ≤
        (6 / (H : ℝ)) * ∑ r ∈ Finset.range (L + 1), ∑ j ∈ I, fejer (2 ^ r) (f j) := by
      calc ∑ j ∈ I, |psi (f j) - sawtoothSmooth H (f j)|
          ≤ ∑ j ∈ I, (6 / (H : ℝ)) * ∑ r ∈ Finset.range (L + 1), fejer (2 ^ r) (f j) :=
            Finset.sum_le_sum fun j _ => abs_psi_sub_smooth_le hL (f j)
        _ = (6 / (H : ℝ)) * ∑ r ∈ Finset.range (L + 1), ∑ j ∈ I, fejer (2 ^ r) (f j) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
    have h2 : ∑ r ∈ Finset.range (L + 1), ∑ j ∈ I, fejer (2 ^ r) (f j) ≤
        ((L + 1 : ℕ) : ℝ) * ((I.card : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖) := by
      calc ∑ r ∈ Finset.range (L + 1), ∑ j ∈ I, fejer (2 ^ r) (f j)
          ≤ ∑ _r ∈ Finset.range (L + 1),
              ((I.card : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖) :=
            Finset.sum_le_sum fun r hr => hbd_fejer r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
        _ = ((L + 1 : ℕ) : ℝ) * ((I.card : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h3 : (1 / (H : ℝ)) * ∑ h ∈ Finset.Ico 1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ ≤
        ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h hh => ?_
      have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
      have hhH : h < H := (Finset.mem_Ico.mp hh).2
      have hdiv : 1 / (H : ℝ) ≤ 1 / (h : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast (show 0 < h by omega)) (by exact_mod_cast hhH.le)
      exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h5 : (6 / (H : ℝ)) * (((L + 1 : ℕ) : ℝ) *
        ((I.card : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖)) =
        (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (I.card : ℝ) +
        12 * ((L + 1 : ℕ) : ℝ) * ((1 / (H : ℝ)) * ∑ h ∈ Finset.Ico 1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖) := by
      ring
    rw [h5] at h4
    have h6 : 12 * ((L + 1 : ℕ) : ℝ) * ((1 / (H : ℝ)) * ∑ h ∈ Finset.Ico 1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖) ≤
        12 * ((L + 1 : ℕ) : ℝ) * ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have hL_ge1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by norm_cast; omega
  have hsum_nn : 0 ≤ ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ :=
    Finset.sum_nonneg fun _ _ => by positivity
  nlinarith [htri, hbd_smooth, hbd_rem]

/-! ## Part 3: Kusmin-Landau and van der Corput 2nd & 3rd derivative tests -/

private lemma e_sub_one_inv_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (e t - 1)⁻¹ = (-(1 / 2 : ℝ) : ℂ) - (((1 / 2 : ℝ) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) : ℝ) : ℂ) * I := by
  have hsin_pos : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hne : e t - 1 ≠ 0 := by
    rw [← norm_pos_iff, norm_e_sub_one]
    have : 0 < |Real.sin (Real.pi * t)| := abs_pos.mpr hsin_pos.ne'
    linarith
  rw [inv_eq_iff_eq_inv]
  apply eq_inv_of_mul_eq_one_left
  apply Complex.ext
  · have hre : (e t - 1).re = -2 * (Real.sin (Real.pi * t)) ^ 2 := by
      rw [sub_re, one_re, e_re, show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    have him : (e t - 1).im = 2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
      rw [sub_im, one_im, sub_zero, e_im, show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul]
    simp only [mul_re, sub_re, sub_im, neg_re, neg_im, ofReal_re, ofReal_im, mul_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, one_re, hre, him]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
    field_simp [hsin_pos.ne']
    linarith
  · have hre : (e t - 1).re = -2 * (Real.sin (Real.pi * t)) ^ 2 := by
      rw [sub_re, one_re, e_re, show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    have him : (e t - 1).im = 2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
      rw [sub_im, one_im, sub_zero, e_im, show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul]
    simp only [mul_im, sub_re, sub_im, neg_re, neg_im, ofReal_re, ofReal_im, mul_re, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, one_im, hre, him]
    field_simp [hsin_pos.ne']
    ring

private lemma cos_div_sin_antitone {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) :
    Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ≤ Real.cos (Real.pi * s) / Real.sin (Real.pi * s) := by
  have ht0 : 0 < t := lt_of_lt_of_le hs0 hst
  have hss : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hst' : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ hst' hss]
  have hsub : Real.cos (Real.pi * s) * Real.sin (Real.pi * t) -
      Real.cos (Real.pi * t) * Real.sin (Real.pi * s) = Real.sin (Real.pi * (t - s)) := by
    rw [show Real.pi * (t - s) = Real.pi * t - Real.pi * s by ring, Real.sin_sub]
    ring
  have hnn : 0 ≤ Real.sin (Real.pi * (t - s)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith

private lemma kusmin_landau_mono (g : ℕ → ℝ) (a N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (m : ℤ)
    (hmono : ∀ j : ℕ, j + 2 < N →
      g (a + j + 1) - g (a + j) ≤ g (a + j + 2) - g (a + j + 1))
    (hbound : ∀ j : ℕ, j + 1 < N →
      (m : ℝ) + δ ≤ g (a + j + 1) - g (a + j) ∧ g (a + j + 1) - g (a + j) ≤ (m : ℝ) + 1 - δ) :
    ‖∑ j ∈ Finset.range N, e (g (a + j))‖ ≤ 2 / δ := by
  by_cases hN2 : N ≤ 2
  · calc ‖∑ j ∈ Finset.range N, e (g (a + j))‖
        ≤ ∑ j ∈ Finset.range N, ‖e (g (a + j))‖ := norm_sum_le _ _
      _ = (N : ℝ) := by simp [norm_e]
      _ ≤ 2 := by exact_mod_cast hN2
      _ ≤ 2 / δ := by
          rw [le_div_iff₀ hδ0]
          nlinarith
  · push Not at hN2
    let u : ℕ → ℂ := fun j => e (g (a + j))
    let Δ : ℕ → ℝ := fun j => g (a + j + 1) - g (a + j) - (m : ℝ)
    let w : ℕ → ℂ := fun j => (e (Δ j) - 1)⁻¹
    have hΔ_bd : ∀ j : ℕ, j + 1 < N → δ ≤ Δ j ∧ Δ j ≤ 1 - δ := by
      intro j hj
      have h := hbound j hj
      dsimp [Δ]; constructor <;> linarith
    have hΔ_sin : ∀ j : ℕ, j + 1 < N → 2 * δ ≤ Real.sin (Real.pi * Δ j) := by
      intro j hj
      obtain ⟨h1, h2⟩ := hΔ_bd j hj
      by_cases hhalf : Δ j ≤ 1 / 2
      · have h := Real.mul_le_sin (show 0 ≤ Real.pi * Δ j by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
        have hsimp : 2 / Real.pi * (Real.pi * Δ j) = 2 * Δ j := by field_simp [Real.pi_ne_zero]
        linarith
      · have h := Real.mul_le_sin (show 0 ≤ Real.pi * (1 - Δ j) by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
        have hsimp : 2 / Real.pi * (Real.pi * (1 - Δ j)) = 2 * (1 - Δ j) := by field_simp [Real.pi_ne_zero]
        have hsin : Real.sin (Real.pi * (1 - Δ j)) = Real.sin (Real.pi * Δ j) := by
          rw [show Real.pi * (1 - Δ j) = Real.pi - Real.pi * Δ j by ring, Real.sin_pi_sub]
        linarith
    have hw_norm : ∀ j : ℕ, j + 1 < N → ‖w j‖ ≤ 1 / (4 * δ) := by
      intro j hj
      have hs := hΔ_sin j hj
      dsimp [w]
      rw [norm_inv, norm_e_sub_one, abs_of_pos (by linarith)]
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hcot_abs : ∀ j : ℕ, j + 1 < N →
        |Real.cos (Real.pi * Δ j) / Real.sin (Real.pi * Δ j)| ≤ 1 / (2 * δ) := by
      intro j hj
      have hs := hΔ_sin j hj
      have hs_pos : 0 < Real.sin (Real.pi * Δ j) := by linarith
      rw [abs_div, abs_of_pos hs_pos]
      calc |Real.cos (Real.pi * Δ j)| / Real.sin (Real.pi * Δ j)
          ≤ 1 / Real.sin (Real.pi * Δ j) := div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hs_pos.le
        _ ≤ 1 / (2 * δ) := one_div_le_one_div_of_le (by positivity) hs
    have hu_step : ∀ j : ℕ, j + 1 < N → u j = w j * (u (j + 1) - u j) := by
      intro j hj
      have hs := hΔ_sin j hj
      have hne : e (Δ j) - 1 ≠ 0 := by
        rw [← norm_pos_iff, norm_e_sub_one, abs_of_pos (by linarith)]; linarith
      have hdiff : u (j + 1) - u j = u j * (e (Δ j) - 1) := by
        dsimp [u, Δ]
        have h1 : g (a + (j + 1)) = g (a + j) + (g (a + j + 1) - g (a + j) - (m : ℝ)) + (m : ℝ) := by
          rw [show a + (j + 1) = a + j + 1 by omega]; ring
        rw [h1, e_add_int, e_add]
        ring
      rw [hdiff, show w j * (u j * (e (Δ j) - 1)) = u j * (w j * (e (Δ j) - 1)) by ring]
      dsimp [w]
      rw [inv_mul_cancel₀ hne, mul_one]
    have hsbp : ∀ K : ℕ, 1 ≤ K → K < N →
        ∑ j ∈ Finset.range K, u j =
          w (K - 1) * u K - w 0 * u 0 - ∑ j ∈ Finset.range (K - 1), (w (j + 1) - w j) * u (j + 1) := by
      intro K hK1 hKN
      induction K with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          rw [Finset.sum_range_one, Nat.add_sub_cancel, Finset.range_zero, Finset.sum_empty, sub_zero]
          have hstep0 := hu_step 0 (by omega)
          linear_combination hstep0
        · have hk1 : 1 ≤ k := by omega
          rw [Finset.sum_range_succ, ih hk1 (by omega)]
          have hsub : k + 1 - 1 = k := by omega
          have hstep := hu_step k (by omega)
          have hrk : Finset.range k = insert (k - 1) (Finset.range (k - 1)) := by
            have : k = (k - 1) + 1 := by omega
            conv_lhs => rw [this, Finset.range_add_one]
          rw [hsub, hrk, Finset.sum_insert (Finset.notMem_range_self)]
          have hk_eq : k - 1 + 1 = k := by omega
          rw [hk_eq]
          linear_combination hstep
    have hsplit_last : ∑ j ∈ Finset.range N, u j = (∑ j ∈ Finset.range (N - 1), u j) + u (N - 1) := by
      have : N = (N - 1) + 1 := by omega
      conv_lhs => rw [this, Finset.sum_range_succ]
    rw [show ∑ j ∈ Finset.range N, e (g (a + j)) = ∑ j ∈ Finset.range N, u j from rfl,
      hsplit_last, hsbp (N - 1) (by omega) (by omega)]
    -- Telescope ∑ ‖w (j+1) - w j‖
    have hdw_sum : ∑ j ∈ Finset.range (N - 2), ‖w (j + 1) - w j‖ ≤ 1 / (2 * δ) := by
      have hterm : ∀ j ∈ Finset.range (N - 2),
          ‖w (j + 1) - w j‖ =
            (1 / 2 : ℝ) * (Real.cos (Real.pi * Δ j) / Real.sin (Real.pi * Δ j) -
              Real.cos (Real.pi * Δ (j + 1)) / Real.sin (Real.pi * Δ (j + 1))) := by
        intro j hj
        have hj2 : j + 2 < N := by rw [Finset.mem_range] at hj; omega
        obtain ⟨h1a, h1b⟩ := hΔ_bd j (by omega)
        obtain ⟨h2a, h2b⟩ := hΔ_bd (j + 1) (by omega)
        have hw1 := e_sub_one_inv_eq (by linarith : 0 < Δ j) (by linarith : Δ j < 1)
        have hw2 := e_sub_one_inv_eq (by linarith : 0 < Δ (j + 1)) (by linarith : Δ (j + 1) < 1)
        have hdiff_w : w (j + 1) - w j =
            (((1 / 2 : ℝ) * (Real.cos (Real.pi * Δ j) / Real.sin (Real.pi * Δ j) -
              Real.cos (Real.pi * Δ (j + 1)) / Real.sin (Real.pi * Δ (j + 1))) : ℝ) : ℂ) * I := by
          dsimp [w]; rw [hw1, hw2]; push_cast; ring
        rw [hdiff_w, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hΔ_le : Δ j ≤ Δ (j + 1) := by
          dsimp [Δ]
          have h := hmono j hj2
          rw [show a + (j + 1) + 1 = a + j + 2 by omega, show a + (j + 1) = a + j + 1 by omega]
          linarith
        have hcot_le := cos_div_sin_antitone (by linarith : 0 < Δ j) hΔ_le (by linarith : Δ (j + 1) < 1)
        exact abs_of_nonneg (by linarith)
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have htele : ∀ K : ℕ, ∑ j ∈ Finset.range K,
          (Real.cos (Real.pi * Δ j) / Real.sin (Real.pi * Δ j) -
            Real.cos (Real.pi * Δ (j + 1)) / Real.sin (Real.pi * Δ (j + 1))) =
          Real.cos (Real.pi * Δ 0) / Real.sin (Real.pi * Δ 0) -
            Real.cos (Real.pi * Δ K) / Real.sin (Real.pi * Δ K) := by
        intro K
        induction K with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; ring
      rw [htele (N - 2)]
      have h0 := hcot_abs 0 (by omega)
      have hN := hcot_abs (N - 2) (by omega)
      linarith [(abs_le.mp h0).2, (abs_le.mp hN).1]
    have hnorm_sum : ‖∑ j ∈ Finset.range (N - 1 - 1), (w (j + 1) - w j) * u (j + 1)‖ ≤ 1 / (2 * δ) := by
      have h1 : N - 1 - 1 = N - 2 := by omega
      rw [h1]
      calc ‖∑ j ∈ Finset.range (N - 2), (w (j + 1) - w j) * u (j + 1)‖
          ≤ ∑ j ∈ Finset.range (N - 2), ‖(w (j + 1) - w j) * u (j + 1)‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range (N - 2), ‖w (j + 1) - w j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, norm_e, mul_one]
        _ ≤ 1 / (2 * δ) := hdw_sum
    have hu_norm : ∀ k : ℕ, ‖u k‖ = 1 := fun k => norm_e _
    have htri1 := norm_add_le
      (w (N - 1 - 1) * u (N - 1) - w 0 * u 0 - ∑ j ∈ Finset.range (N - 1 - 1), (w (j + 1) - w j) * u (j + 1))
      (u (N - 1))
    have htri2 := norm_sub_le (w (N - 1 - 1) * u (N - 1) - w 0 * u 0)
      (∑ j ∈ Finset.range (N - 1 - 1), (w (j + 1) - w j) * u (j + 1))
    have htri3 := norm_sub_le (w (N - 1 - 1) * u (N - 1)) (w 0 * u 0)
    have hw_end : ‖w (N - 1 - 1) * u (N - 1)‖ ≤ 1 / (4 * δ) := by
      rw [norm_mul, hu_norm, mul_one]; exact hw_norm (N - 1 - 1) (by omega)
    have hw_start : ‖w 0 * u 0‖ ≤ 1 / (4 * δ) := by
      rw [norm_mul, hu_norm, mul_one]; exact hw_norm 0 (by omega)
    have h1_le : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have halg : 1 / (4 * δ) + 1 / (4 * δ) + 1 / (2 * δ) = 1 / δ := by field_simp [hδ0.ne']; ring
    have halg2 : 1 / δ + 1 / δ = 2 / δ := by ring
    linarith [hu_norm (N - 1)]

private lemma vdc_second_diff_pos (g : ℕ → ℝ) (a N : ℕ) {lam A : ℝ}
    (hlam : 0 < lam) (hA : 1 ≤ A)
    (hdiff : ∀ j : ℕ, j + 2 < N →
      lam ≤ (g (a + j + 2) - g (a + j + 1)) - (g (a + j + 1) - g (a + j)) ∧
      (g (a + j + 2) - g (a + j + 1)) - (g (a + j + 1) - g (a + j)) ≤ A * lam) :
    ‖∑ j ∈ Finset.range N, e (g (a + j))‖ ≤ 6 * A * (N : ℝ) * Real.sqrt lam + 11 / Real.sqrt lam := by
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  by_cases hN2 : N ≤ 2
  · by_cases hbig : 1 / 16 ≤ lam
    · have hsq_ge : 1 / 4 ≤ Real.sqrt lam := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      calc ‖∑ j ∈ Finset.range N, e (g (a + j))‖
          ≤ ∑ j ∈ Finset.range N, ‖e (g (a + j))‖ := norm_sum_le _ _
        _ = (N : ℝ) := by simp [norm_e]
        _ ≤ 6 * A * (N : ℝ) * Real.sqrt lam + 11 / Real.sqrt lam := by
            have h0 : 1 ≤ 6 * A * Real.sqrt lam := by nlinarith
            have h1 : (N : ℝ) ≤ 6 * A * (N : ℝ) * Real.sqrt lam := by
              nlinarith [Nat.cast_nonneg (α := ℝ) N]
            linarith [show (0 : ℝ) < 11 / Real.sqrt lam by positivity]
    · have hsq_le : Real.sqrt lam ≤ 1 / 4 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      have h11 : 2 ≤ 11 / Real.sqrt lam := by
        rw [le_div_iff₀ hsq_pos]; linarith
      calc ‖∑ j ∈ Finset.range N, e (g (a + j))‖
          ≤ ∑ j ∈ Finset.range N, ‖e (g (a + j))‖ := norm_sum_le _ _
        _ = (N : ℝ) := by simp [norm_e]
        _ ≤ 2 := by exact_mod_cast hN2
        _ ≤ 6 * A * (N : ℝ) * Real.sqrt lam + 11 / Real.sqrt lam := by
            linarith [show (0 : ℝ) ≤ 6 * A * (N : ℝ) * Real.sqrt lam by positivity]
  · push Not at hN2
    by_cases hbig : 1 / 16 ≤ lam
    · have hsq_ge : 1 / 4 ≤ Real.sqrt lam := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      calc ‖∑ j ∈ Finset.range N, e (g (a + j))‖
          ≤ ∑ j ∈ Finset.range N, ‖e (g (a + j))‖ := norm_sum_le _ _
        _ = (N : ℝ) := by simp [norm_e]
        _ ≤ 6 * A * (N : ℝ) * Real.sqrt lam + 11 / Real.sqrt lam := by
            have h0 : 1 ≤ 6 * A * Real.sqrt lam := by nlinarith
            have h1 : (N : ℝ) ≤ 6 * A * (N : ℝ) * Real.sqrt lam := by
              nlinarith [Nat.cast_nonneg (α := ℝ) N]
            linarith [show (0 : ℝ) < 11 / Real.sqrt lam by positivity]
    · push Not at hbig
      let δ : ℝ := Real.sqrt lam
      have hδ_pos : 0 < δ := hsq_pos
      have hδ_lt : δ < 1 / 4 := by
        dsimp [δ]; rw [Real.sqrt_lt' (by norm_num)]; linarith
      let Δ : ℕ → ℝ := fun j => g (a + j + 1) - g (a + j)
      have hΔ_step : ∀ j : ℕ, j + 2 < N → lam ≤ Δ (j + 1) - Δ j ∧ Δ (j + 1) - Δ j ≤ A * lam := by
        intro j hj
        have h := hdiff j hj
        dsimp [Δ]
        rw [show a + (j + 1) + 1 = a + j + 2 by omega, show a + (j + 1) = a + j + 1 by omega]
        exact h
      have hΔ_lin : ∀ i j : ℕ, i ≤ j → j + 1 < N →
          ((j - i : ℕ) : ℝ) * lam ≤ Δ j - Δ i ∧ Δ j - Δ i ≤ ((j - i : ℕ) : ℝ) * (A * lam) := by
        intro i j hij hjN
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
        rw [Nat.add_sub_cancel_left]
        induction k with
        | zero => simp
        | succ k ih =>
          obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
          obtain ⟨s1, s2⟩ := hΔ_step (i + k) (by omega)
          have heq : Δ (i + (k + 1)) - Δ i = (Δ (i + k + 1) - Δ (i + k)) + (Δ (i + k) - Δ i) := by
            rw [show i + (k + 1) = i + k + 1 by omega]; ring
          rw [heq]
          push_cast
          constructor <;> nlinarith
      let m₀ : ℤ := ⌊Δ 0⌋
      let m₁ : ℤ := ⌊Δ (N - 2)⌋
      have hm₀₁ : m₀ ≤ m₁ := Int.floor_mono (by
        have h := (hΔ_lin 0 (N - 2) (Nat.zero_le _) (by omega)).1
        have hnn : 0 ≤ ((N - 2 - 0 : ℕ) : ℝ) * lam := by positivity
        linarith)
      -- Split off last element j = N - 1, then partition range (N - 1) by ⌊Δ j⌋ ∈ Icc m₀ m₁
      have hsplit_last : ∑ j ∈ Finset.range N, e (g (a + j)) =
          (∑ j ∈ Finset.range (N - 1), e (g (a + j))) + e (g (a + (N - 1))) := by
        have : N = (N - 1) + 1 := by omega
        conv_lhs => rw [this, Finset.sum_range_succ]
      have hpart : ∑ j ∈ Finset.range (N - 1), e (g (a + j)) =
          ∑ m ∈ Finset.Icc m₀ m₁,
            ∑ j ∈ (Finset.range (N - 1)).filter (fun j => ⌊Δ j⌋ = m), e (g (a + j)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => ⌊Δ j⌋)]
        intro j hj
        have hj1 : j + 1 < N := by rw [Finset.mem_range] at hj; omega
        rw [Finset.mem_Icc]
        constructor
        · exact Int.floor_mono (by
            have h := (hΔ_lin 0 j (Nat.zero_le _) hj1).1
            have : 0 ≤ ((j - 0 : ℕ) : ℝ) * lam := by positivity
            linarith)
        · exact Int.floor_mono (by
            have h := (hΔ_lin j (N - 2) (by omega) (by omega)).1
            have : 0 ≤ ((N - 2 - j : ℕ) : ℝ) * lam := by positivity
            linarith)
      -- Bound each fiber m ∈ Icc m₀ m₁ by 2/δ + 2*(δ/lam + 1)
      have hfiber_bd : ∀ m ∈ Finset.Icc m₀ m₁,
          ‖∑ j ∈ (Finset.range (N - 1)).filter (fun j => ⌊Δ j⌋ = m), e (g (a + j))‖ ≤
            2 / δ + 2 * (δ / lam + 1) := by
        intro m _
        let Fm := (Finset.range (N - 1)).filter (fun j => ⌊Δ j⌋ = m)
        let Lm := Fm.filter (fun j => Δ j < (m : ℝ) + δ)
        let Mm := Fm.filter (fun j => (m : ℝ) + δ ≤ Δ j ∧ Δ j ≤ (m : ℝ) + 1 - δ)
        let Rm := Fm.filter (fun j => (m : ℝ) + 1 - δ < Δ j)
        have hF_split : ∑ j ∈ Fm, e (g (a + j)) =
            (∑ j ∈ Lm, e (g (a + j))) + (∑ j ∈ Mm, e (g (a + j))) + (∑ j ∈ Rm, e (g (a + j))) := by
          have hd1 : Disjoint Lm Mm := by
            rw [Finset.disjoint_left]; intro j h1 h2
            have a1 := (Finset.mem_filter.mp h1).2
            have a2 := (Finset.mem_filter.mp h2).2
            linarith
          have hd2 : Disjoint (Lm ∪ Mm) Rm := by
            rw [Finset.disjoint_left]; intro j h1 h2
            have a2 := (Finset.mem_filter.mp h2).2
            rcases Finset.mem_union.mp h1 with hL | hM
            · have a1 := (Finset.mem_filter.mp hL).2; linarith
            · have a1 := (Finset.mem_filter.mp hM).2; linarith
          have hunion : Lm ∪ Mm ∪ Rm = Fm := by
            ext j
            simp only [Lm, Mm, Rm, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
            · intro hj
              by_cases h1 : Δ j < (m : ℝ) + δ
              · exact Or.inl (Or.inl ⟨hj, h1⟩)
              · by_cases h2 : Δ j ≤ (m : ℝ) + 1 - δ
                · exact Or.inl (Or.inr ⟨hj, le_of_not_gt h1, h2⟩)
                · exact Or.inr ⟨hj, lt_of_not_ge h2⟩
          rw [← Finset.sum_union hd1, ← Finset.sum_union hd2, hunion]
        -- Helper: any subset of range (N-1) where Δ lies in an interval of length δ has card ≤ δ/lam + 1
        have hcard_small : ∀ (S : Finset ℕ) (lo hi : ℝ), S ⊆ Finset.range (N - 1) →
            hi - lo ≤ δ → (∀ j ∈ S, lo ≤ Δ j ∧ Δ j ≤ hi) → (S.card : ℝ) ≤ δ / lam + 1 := by
          intro S lo hi hS_sub hlen hS_bd
          by_cases hne : S.Nonempty
          · let p := S.min' hne
            let q := S.max' hne
            have hp : p ∈ S := Finset.min'_mem S hne
            have hq : q ∈ S := Finset.max'_mem S hne
            have hpq : p ≤ q := Finset.min'_le S q hq
            have hqN : q + 1 < N := by
              have := Finset.mem_range.mp (hS_sub hq); omega
            have hdiff_pq := (hΔ_lin p q hpq hqN).1
            have hΔ_bd : Δ q - Δ p ≤ δ := by
              linarith [(hS_bd p hp).1, (hS_bd q hq).2]
            have hsub_Icc : S ⊆ Finset.Icc p q := fun j hj =>
              Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
            have hcard_le : S.card ≤ q - p + 1 := by
              calc S.card ≤ (Finset.Icc p q).card := Finset.card_le_card hsub_Icc
                _ = q + 1 - p := Nat.card_Icc p q
                _ = q - p + 1 := by omega
            have hcard_r : (S.card : ℝ) ≤ ((q - p : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
            have hqp_le : ((q - p : ℕ) : ℝ) ≤ δ / lam := (le_div_iff₀ hlam).mpr (hdiff_pq.trans hΔ_bd)
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
        have hLm_bd : ‖∑ j ∈ Lm, e (g (a + j))‖ ≤ δ / lam + 1 := by
          calc ‖∑ j ∈ Lm, e (g (a + j))‖
              ≤ ∑ j ∈ Lm, ‖e (g (a + j))‖ := norm_sum_le _ _
            _ = (Lm.card : ℝ) := by simp [norm_e]
            _ ≤ δ / lam + 1 := hcard_small Lm (m : ℝ) ((m : ℝ) + δ)
                (fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)
                (by ring_nf; rfl)
                (fun j hj => by
                  have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
                  have h2 := (Finset.mem_filter.mp hj).2
                  exact ⟨by rw [← h1]; exact Int.floor_le _, h2.le⟩)
        have hRm_bd : ‖∑ j ∈ Rm, e (g (a + j))‖ ≤ δ / lam + 1 := by
          calc ‖∑ j ∈ Rm, e (g (a + j))‖
              ≤ ∑ j ∈ Rm, ‖e (g (a + j))‖ := norm_sum_le _ _
            _ = (Rm.card : ℝ) := by simp [norm_e]
            _ ≤ δ / lam + 1 := hcard_small Rm ((m : ℝ) + 1 - δ) ((m : ℝ) + 1)
                (fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)
                (by ring_nf; rfl)
                (fun j hj => by
                  have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
                  have h2 := (Finset.mem_filter.mp hj).2
                  exact ⟨h2.le, by rw [← h1]; exact (Int.lt_floor_add_one _).le⟩)
        have hMm_bd : ‖∑ j ∈ Mm, e (g (a + j))‖ ≤ 2 / δ := by
          by_cases hne : Mm.Nonempty
          · let p := Mm.min' hne
            let q := Mm.max' hne
            have hp : p ∈ Mm := Finset.min'_mem Mm hne
            have hq : q ∈ Mm := Finset.max'_mem Mm hne
            have hpq : p ≤ q := Finset.min'_le Mm q hq
            have hqN : q + 1 < N := by
              have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1; omega
            have hMm_eq : Mm = Finset.Icc p q := by
              ext j
              simp only [Finset.mem_Icc]
              constructor
              · intro hj; exact ⟨Finset.min'_le Mm j hj, Finset.le_max' Mm j hj⟩
              · rintro ⟨hpj, hjq⟩
                have hjN : j + 1 < N := by omega
                have h1 := (hΔ_lin p j hpj hjN).1
                have h2 := (hΔ_lin j q hjq hqN).1
                have hp_bd := (Finset.mem_filter.mp hp).2
                have hq_bd := (Finset.mem_filter.mp hq).2
                have hj_lo : (m : ℝ) + δ ≤ Δ j := by nlinarith [Nat.cast_nonneg (α := ℝ) (j - p)]
                have hj_hi : Δ j ≤ (m : ℝ) + 1 - δ := by nlinarith [Nat.cast_nonneg (α := ℝ) (q - j)]
                have hfl : ⌊Δ j⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
                simp only [Mm, Fm, Finset.mem_filter, Finset.mem_range]
                exact ⟨⟨by omega, hfl⟩, hj_lo, hj_hi⟩
            rw [hMm_eq]
            have hbij : ∑ j ∈ Finset.Icc p q, e (g (a + j)) =
                ∑ k ∈ Finset.range (q - p + 1), e (g ((a + p) + k)) := by
              refine Finset.sum_bij (fun j _ => j - p) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_range]; rw [Finset.mem_Icc] at hj; omega
              · intro j1 h1 j2 h2 h; rw [Finset.mem_Icc] at h1 h2; omega
              · intro k hk; rw [Finset.mem_range] at hk
                exact ⟨p + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro j hj; rw [Finset.mem_Icc] at hj; congr 2; omega
            rw [hbij]
            apply kusmin_landau_mono g (a + p) (q - p + 1) hδ_pos (by linarith) m
            · intro k hk
              have h := (hΔ_step (p + k) (by omega)).1
              dsimp [Δ] at h
              have e1 : a + p + k + 1 = a + (p + k) + 1 := by omega
              have e2 : a + p + k = a + (p + k) := by omega
              have e3 : a + p + k + 2 = a + (p + k) + 1 + 1 := by omega
              have e4 : a + (p + k + 1) = a + (p + k) + 1 := by omega
              rw [e3, e1, e2]; rw [e4] at h; linarith
            · intro k hk
              have hmem : p + k ∈ Mm := by rw [hMm_eq, Finset.mem_Icc]; omega
              have hbd := (Finset.mem_filter.mp hmem).2
              dsimp [Δ] at hbd
              rw [show a + p + k + 1 = a + (p + k) + 1 by omega,
                show a + p + k = a + (p + k) by omega]
              exact hbd
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
        rw [hF_split]
        have ht1 := norm_add_le ((∑ j ∈ Lm, e (g (a + j))) + ∑ j ∈ Mm, e (g (a + j)))
          (∑ j ∈ Rm, e (g (a + j)))
        have ht2 := norm_add_le (∑ j ∈ Lm, e (g (a + j))) (∑ j ∈ Mm, e (g (a + j)))
        linarith
      -- Count number of fibers: card (Icc m₀ m₁) ≤ A * lam * N + 2
      have hcard_m : ((Finset.Icc m₀ m₁).card : ℝ) ≤ A * lam * (N : ℝ) + 2 := by
        have h1 : ((Finset.Icc m₀ m₁).card : ℝ) = ((m₁ - m₀ : ℤ) : ℝ) + 1 := by
          rw [Int.card_Icc]
          have hnn : 0 ≤ m₁ + 1 - m₀ := by omega
          have : ((Int.toNat (m₁ + 1 - m₀) : ℤ) : ℝ) = ((m₁ + 1 - m₀ : ℤ) : ℝ) := by
            rw [Int.toNat_of_nonneg hnn]
          rw [← Int.cast_natCast, this]; push_cast; ring
        rw [h1]
        have h2 : (m₁ : ℝ) - (m₀ : ℝ) ≤ Δ (N - 2) - Δ 0 + 1 := by
          have ha : (m₁ : ℝ) ≤ Δ (N - 2) := Int.floor_le _
          have hb : Δ 0 < (m₀ : ℝ) + 1 := Int.lt_floor_add_one _
          linarith
        have h3 := (hΔ_lin 0 (N - 2) (Nat.zero_le _) (by omega)).2
        have hN2_le : ((N - 2 - 0 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show N - 2 - 0 ≤ N by omega)
        push_cast
        nlinarith [mul_pos (show 0 < A by linarith) hlam]
      have hfib_sum : ‖∑ j ∈ Finset.range (N - 1), e (g (a + j))‖ ≤
          (A * lam * (N : ℝ) + 2) * (2 / δ + 2 * (δ / lam + 1)) := by
        rw [hpart]
        calc ‖∑ m ∈ Finset.Icc m₀ m₁,
              ∑ j ∈ (Finset.range (N - 1)).filter (fun j => ⌊Δ j⌋ = m), e (g (a + j))‖
            ≤ ∑ m ∈ Finset.Icc m₀ m₁,
                ‖∑ j ∈ (Finset.range (N - 1)).filter (fun j => ⌊Δ j⌋ = m), e (g (a + j))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.Icc m₀ m₁, (2 / δ + 2 * (δ / lam + 1)) := Finset.sum_le_sum hfiber_bd
          _ = ((Finset.Icc m₀ m₁).card : ℝ) * (2 / δ + 2 * (δ / lam + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (A * lam * (N : ℝ) + 2) * (2 / δ + 2 * (δ / lam + 1)) :=
              mul_le_mul_of_nonneg_right hcard_m (by positivity)
      have hfac : 2 / δ + 2 * (δ / lam + 1) ≤ 5 / δ := by
        have hdl : δ / lam = 1 / δ := by
          dsimp [δ]; rw [div_eq_div_iff hlam.ne' hsq_pos.ne', one_mul, ← sq, Real.sq_sqrt hlam.le]
        rw [hdl]
        have h2 : 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
        have hsum : 2 / δ + 2 * (1 / δ + 1) = 4 / δ + 2 := by ring
        have h5 : 5 / δ = 4 / δ + 1 / δ := by ring
        linarith
      have h1_le : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
      have hprod : (A * lam * (N : ℝ) + 2) * (5 / δ) = 5 * A * (N : ℝ) * δ + 10 / δ := by
        have hld : lam / δ = δ := by
          dsimp [δ]; rw [div_eq_iff hsq_pos.ne', ← sq, Real.sq_sqrt hlam.le]
        calc (A * lam * (N : ℝ) + 2) * (5 / δ)
            = 5 * A * (N : ℝ) * (lam / δ) + 10 / δ := by ring
          _ = 5 * A * (N : ℝ) * δ + 10 / δ := by rw [hld]
      rw [hsplit_last]
      have htri := norm_add_le (∑ j ∈ Finset.range (N - 1), e (g (a + j))) (e (g (a + (N - 1))))
      rw [norm_e] at htri
      have hstep := hfib_sum.trans (mul_le_mul_of_nonneg_left hfac (by positivity))
      rw [hprod] at hstep
      have hNN : 0 ≤ A * (N : ℝ) * δ := by positivity
      have hcomb : ‖∑ j ∈ Finset.range (N - 1), e (g (a + j)) + e (g (a + (N - 1)))‖ ≤
          6 * A * (N : ℝ) * δ + 11 / δ := by
        have h11 : 10 / δ + 1 ≤ 11 / δ := by
          have : 10 / δ + 1 / δ = 11 / δ := by ring
          linarith [h1_le]
        linarith [htri, hstep, hNN]
      exact hcomb

private lemma vdc_second_diff_abs (g : ℕ → ℝ) (a N : ℕ) {lam A : ℝ}
    (hlam : 0 < lam) (hA : 1 ≤ A)
    (hdiff : (∀ j : ℕ, j + 2 < N →
        lam ≤ (g (a + j + 2) - g (a + j + 1)) - (g (a + j + 1) - g (a + j)) ∧
        (g (a + j + 2) - g (a + j + 1)) - (g (a + j + 1) - g (a + j)) ≤ A * lam) ∨
      (∀ j : ℕ, j + 2 < N →
        lam ≤ -((g (a + j + 2) - g (a + j + 1)) - (g (a + j + 1) - g (a + j))) ∧
        -((g (a + j + 2) - g (a + j + 1)) - (g (a + j + 1) - g (a + j))) ≤ A * lam)) :
    ‖∑ j ∈ Finset.range N, e (g (a + j))‖ ≤ 6 * A * (N : ℝ) * Real.sqrt lam + 11 / Real.sqrt lam := by
  rcases hdiff with hpos | hneg
  · exact vdc_second_diff_pos g a N hlam hA hpos
  · have hconj : ‖∑ j ∈ Finset.range N, e (g (a + j))‖ = ‖∑ j ∈ Finset.range N, e (-g (a + j))‖ := by
      rw [← Complex.norm_conj, map_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => (e_neg _).symm
    rw [hconj]
    apply vdc_second_diff_pos (fun k => -g k) a N hlam hA
    intro j hj
    have h := hneg j hj
    constructor <;> linarith

private lemma weyl_a_process (u : ℕ → ℂ) (N Q : ℕ) (hQ1 : 1 ≤ Q) (hQN : Q ≤ N)
    (hu : ∀ j : ℕ, j < N → ‖u j‖ ≤ 1) :
    ‖∑ j ∈ Finset.range N, u j‖ ^ 2 ≤
      2 * (N : ℝ) ^ 2 / (Q : ℝ) +
      (4 * (N : ℝ) / (Q : ℝ)) * ∑ r ∈ Finset.Ico 1 Q,
        ‖∑ j ∈ Finset.range (N - r), u (j + r) * conj (u j)‖ := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  let v : ℤ → ℂ := fun k => if 0 ≤ k ∧ k < (N : ℤ) then u k.toNat else 0
  have hv_sum : (Q : ℂ) * ∑ j ∈ Finset.range N, u j =
      ∑ m ∈ Finset.Ico (-(Q : ℤ) + 1) (N : ℤ), ∑ q ∈ Finset.range Q, v (m + (q : ℤ)) := by
    rw [Finset.sum_comm]
    have hinner : ∀ q ∈ Finset.range Q,
        ∑ m ∈ Finset.Ico (-(Q : ℤ) + 1) (N : ℤ), v (m + (q : ℤ)) = ∑ j ∈ Finset.range N, u j := by
      intro q hq
      have hqQ : q < Q := Finset.mem_range.mp hq
      have hsub : (Finset.Ico (-(Q : ℤ) + 1) (N : ℤ)).filter (fun m => 0 ≤ m + (q : ℤ) ∧ m + (q : ℤ) < (N : ℤ)) =
          Finset.Ico (-(q : ℤ)) ((N : ℤ) - (q : ℤ)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [← Finset.sum_filter_of_ne (p := fun m => 0 ≤ m + (q : ℤ) ∧ m + (q : ℤ) < (N : ℤ))]
      · rw [hsub]
        refine Finset.sum_bij (fun m _ => (m + (q : ℤ)).toNat) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_range]; rw [Finset.mem_Ico] at hm; omega
        · intro m1 h1 m2 h2 h; rw [Finset.mem_Ico] at h1 h2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨(j : ℤ) - (q : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm; rw [Finset.mem_Ico] at hm; dsimp [v]; rw [if_pos ⟨by omega, by omega⟩]
      · intro m _ hne; dsimp [v] at hne; by_contra h; exact hne (if_neg h)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Cauchy-Schwarz: ‖∑_{m ∈ I} S_m‖^2 ≤ I.card * ∑_{m ∈ I} ‖S_m‖^2
  let M_set := Finset.Ico (-(Q : ℤ) + 1) (N : ℤ)
  have hM_card : (M_set.card : ℝ) ≤ 2 * (N : ℝ) := by
    dsimp [M_set]
    rw [Int.card_Ico]
    have hnn : 0 ≤ (N : ℤ) - (-(Q : ℤ) + 1) := by omega
    have : ((Int.toNat ((N : ℤ) - (-(Q : ℤ) + 1)) : ℤ) : ℝ) = (((N : ℤ) - (-(Q : ℤ) + 1) : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hnn]
    rw [← Int.cast_natCast, this]; push_cast
    have : (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQN
    linarith
  have hcs : (Q : ℝ) ^ 2 * ‖∑ j ∈ Finset.range N, u j‖ ^ 2 ≤
      (M_set.card : ℝ) * ∑ m ∈ M_set, ‖∑ q ∈ Finset.range Q, v (m + (q : ℤ))‖ ^ 2 := by
    have hnorm := congrArg (fun z : ℂ => ‖z‖ ^ 2) hv_sum
    rw [norm_mul, mul_pow, Complex.norm_natCast] at hnorm
    rw [hnorm]
    calc ‖∑ m ∈ M_set, ∑ q ∈ Finset.range Q, v (m + (q : ℤ))‖ ^ 2
        ≤ (∑ m ∈ M_set, ‖∑ q ∈ Finset.range Q, v (m + (q : ℤ))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ m ∈ M_set, (1 : ℝ) * ‖∑ q ∈ Finset.range Q, v (m + (q : ℤ))‖) ^ 2 := by simp
      _ ≤ (∑ _m ∈ M_set, (1 : ℝ) ^ 2) * ∑ m ∈ M_set, ‖∑ q ∈ Finset.range Q, v (m + (q : ℤ))‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq M_set _ _
      _ = (M_set.card : ℝ) * ∑ m ∈ M_set, ‖∑ q ∈ Finset.range Q, v (m + (q : ℤ))‖ ^ 2 := by simp
  -- Expand ∑_{m ∈ M_set} ‖∑_{q < Q} v(m + q)‖^2
  have hexpand : ∑ m ∈ M_set, ‖∑ q ∈ Finset.range Q, v (m + (q : ℤ))‖ ^ 2 ≤
      (Q : ℝ) * (N : ℝ) + 2 * (Q : ℝ) * ∑ r ∈ Finset.Ico 1 Q,
        ‖∑ j ∈ Finset.range (N - r), u (j + r) * conj (u j)‖ := by
    have hnormSq : ∀ m : ℤ, ‖∑ q ∈ Finset.range Q, v (m + (q : ℤ))‖ ^ 2 =
        ∑ q₁ ∈ Finset.range Q, ∑ q₂ ∈ Finset.range Q, (v (m + (q₁ : ℤ)) * conj (v (m + (q₂ : ℤ)))).re := by
      intro m
      rw [← Complex.normSq_eq_norm_sq]
      have h := congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := ∑ q ∈ Finset.range Q, v (m + (q : ℤ))))
      simp only [Complex.ofReal_re] at h
      rw [h, mul_comm, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.re_sum]
      simp_rw [Complex.re_sum]
    simp_rw [hnormSq]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := M_set)]
    -- For each pair (q₁, q₂), compute ∑_{m ∈ M_set} (v(m + q₁) * conj(v(m + q₂))).re
    have hpair : ∀ q₁ q₂ : ℕ, q₁ < Q → q₂ < Q →
        ∑ m ∈ M_set, (v (m + (q₁ : ℤ)) * conj (v (m + (q₂ : ℤ)))).re ≤
          if q₁ = q₂ then (N : ℝ)
          else if q₂ < q₁ then ‖∑ j ∈ Finset.range (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
          else ‖∑ j ∈ Finset.range (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖ := by
      intro q₁ q₂ h1 h2
      have hinner_eq : ∀ q_hi q_lo : ℕ, q_hi < Q → q_lo ≤ q_hi →
          ∑ m ∈ M_set, v (m + (q_hi : ℤ)) * conj (v (m + (q_lo : ℤ))) =
            ∑ j ∈ Finset.range (N - (q_hi - q_lo)), u (j + (q_hi - q_lo)) * conj (u j) := by
        intro q_hi q_lo hhi hle
        have hfilt : M_set.filter (fun m => 0 ≤ m + (q_lo : ℤ) ∧ m + (q_hi : ℤ) < (N : ℤ)) =
            Finset.Ico (-(q_lo : ℤ)) ((N : ℤ) - (q_hi : ℤ)) := by
          ext m; dsimp [M_set]; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [← Finset.sum_filter_of_ne (p := fun m => 0 ≤ m + (q_lo : ℤ) ∧ m + (q_hi : ℤ) < (N : ℤ))]
        · rw [hfilt]
          refine Finset.sum_bij (fun m _ => (m + (q_lo : ℤ)).toNat) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_range]; rw [Finset.mem_Ico] at hm; omega
          · intro m1 hm1 m2 hm2 heq; rw [Finset.mem_Ico] at hm1 hm2; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨(j : ℤ) - (q_lo : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm; rw [Finset.mem_Ico] at hm
            dsimp [v]
            rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
            congr 2; omega
        · intro m _ hne; by_contra h; apply hne
          by_cases ha : 0 ≤ m + (q_lo : ℤ)
          · have hb : ¬ (m + (q_hi : ℤ) < (N : ℤ)) := fun hlt => h ⟨ha, hlt⟩
            have hv0 : v (m + (q_hi : ℤ)) = 0 := if_neg (fun hh => hb hh.2)
            rw [hv0, zero_mul]
          · have hv0 : v (m + (q_lo : ℤ)) = 0 := if_neg (fun hh => ha hh.1)
            rw [hv0, map_zero, mul_zero]
      by_cases heq : q₁ = q₂
      · subst heq; simp only [↓reduceIte]
        rw [← Complex.re_sum, hinner_eq q₁ q₁ h1 le_rfl]
        simp only [Nat.sub_self, add_zero, Nat.sub_zero]
        rw [Complex.re_sum]
        calc ∑ j ∈ Finset.range N, (u j * conj (u j)).re
            ≤ ∑ j ∈ Finset.range N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hre : (u j * conj (u j)).re = ‖u j‖ ^ 2 := by
                rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
              rw [hre]
              have := hu j (Finset.mem_range.mp hj)
              nlinarith [norm_nonneg (u j)]
          _ = (N : ℝ) := by simp
      · simp only [heq, ↓reduceIte]
        by_cases hlt : q₂ < q₁
        · simp only [hlt, ↓reduceIte]
          rw [← Complex.re_sum, hinner_eq q₁ q₂ h1 hlt.le]
          exact Complex.re_le_norm _
        · simp only [hlt, ↓reduceIte]
          have hlt' : q₁ < q₂ := by omega
          have hconj_eq : ∑ m ∈ M_set, (v (m + (q₁ : ℤ)) * conj (v (m + (q₂ : ℤ)))).re =
              ∑ m ∈ M_set, (v (m + (q₂ : ℤ)) * conj (v (m + (q₁ : ℤ)))).re := by
            refine Finset.sum_congr rfl fun m _ => ?_
            have h := Complex.conj_re (v (m + (q₂ : ℤ)) * conj (v (m + (q₁ : ℤ))))
            rw [map_mul, Complex.conj_conj, mul_comm] at h
            exact h
          rw [hconj_eq, ← Complex.re_sum, hinner_eq q₂ q₁ h2 hlt'.le]
          exact Complex.re_le_norm _
    calc ∑ q₁ ∈ Finset.range Q, ∑ q₂ ∈ Finset.range Q,
          ∑ m ∈ M_set, (v (m + (q₁ : ℤ)) * conj (v (m + (q₂ : ℤ)))).re
        ≤ ∑ q₁ ∈ Finset.range Q, ∑ q₂ ∈ Finset.range Q,
            (if q₁ = q₂ then (N : ℝ)
             else if q₂ < q₁ then ‖∑ j ∈ Finset.range (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
             else ‖∑ j ∈ Finset.range (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖) :=
          Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun q₂ hq₂ =>
            hpair q₁ q₂ (Finset.mem_range.mp hq₁) (Finset.mem_range.mp hq₂)
      _ ≤ (Q : ℝ) * (N : ℝ) + 2 * (Q : ℝ) * ∑ r ∈ Finset.Ico 1 Q,
            ‖∑ j ∈ Finset.range (N - r), u (j + r) * conj (u j)‖ := by
          -- Split diagonal, lower triangle, upper triangle
          have hinner_split : ∀ q₁ ∈ Finset.range Q,
              ∑ q₂ ∈ Finset.range Q,
                (if q₁ = q₂ then (N : ℝ)
                 else if q₂ < q₁ then ‖∑ j ∈ Finset.range (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
                 else ‖∑ j ∈ Finset.range (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖) ≤
              (N : ℝ) + 2 * ∑ r ∈ Finset.Ico 1 Q, ‖∑ j ∈ Finset.range (N - r), u (j + r) * conj (u j)‖ := by
            intro q₁ hq₁
            have hq1Q : q₁ < Q := Finset.mem_range.mp hq₁
            have hunion : Finset.range Q = {q₁} ∪ Finset.range q₁ ∪ Finset.Ioo q₁ Q := by
              ext q₂; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]; omega
            have hd1 : Disjoint ({q₁} : Finset ℕ) (Finset.range q₁) := by
              rw [Finset.disjoint_singleton_left, Finset.mem_range]; omega
            have hd2 : Disjoint ({q₁} ∪ Finset.range q₁) (Finset.Ioo q₁ Q) := by
              rw [Finset.disjoint_left]; intro q₂ h1 h2
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_range] at h1
              simp only [Finset.mem_Ioo] at h2; omega
            rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, if_pos rfl]
            have hlow : ∑ q₂ ∈ Finset.range q₁,
                (if q₁ = q₂ then (N : ℝ)
                 else if q₂ < q₁ then ‖∑ j ∈ Finset.range (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
                 else ‖∑ j ∈ Finset.range (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖) ≤
                ∑ r ∈ Finset.Ico 1 Q, ‖∑ j ∈ Finset.range (N - r), u (j + r) * conj (u j)‖ := by
              have h1 : ∑ q₂ ∈ Finset.range q₁,
                  (if q₁ = q₂ then (N : ℝ)
                   else if q₂ < q₁ then ‖∑ j ∈ Finset.range (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
                   else ‖∑ j ∈ Finset.range (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖) =
                  ∑ r ∈ Finset.Icc 1 q₁, ‖∑ j ∈ Finset.range (N - r), u (j + r) * conj (u j)‖ := by
                refine Finset.sum_bij (fun q₂ _ => q₁ - q₂) ?_ ?_ ?_ ?_
                · intro q₂ hq₂; rw [Finset.mem_Icc]; rw [Finset.mem_range] at hq₂; omega
                · intro a1 ha1 a2 ha2 h; rw [Finset.mem_range] at ha1 ha2; omega
                · intro r hr; rw [Finset.mem_Icc] at hr
                  exact ⟨q₁ - r, Finset.mem_range.mpr (by omega), by omega⟩
                · intro q₂ hq₂; rw [Finset.mem_range] at hq₂
                  rw [if_neg (by omega), if_pos hq₂]
              rw [h1]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun r hr => by simp only [Finset.mem_Icc, Finset.mem_Ico] at hr ⊢; omega)
                (fun _ _ _ => norm_nonneg _)
            have hhi : ∑ q₂ ∈ Finset.Ioo q₁ Q,
                (if q₁ = q₂ then (N : ℝ)
                 else if q₂ < q₁ then ‖∑ j ∈ Finset.range (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
                 else ‖∑ j ∈ Finset.range (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖) ≤
                ∑ r ∈ Finset.Ico 1 Q, ‖∑ j ∈ Finset.range (N - r), u (j + r) * conj (u j)‖ := by
              have h1 : ∑ q₂ ∈ Finset.Ioo q₁ Q,
                  (if q₁ = q₂ then (N : ℝ)
                   else if q₂ < q₁ then ‖∑ j ∈ Finset.range (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
                   else ‖∑ j ∈ Finset.range (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖) =
                  ∑ r ∈ Finset.Ico 1 (Q - q₁), ‖∑ j ∈ Finset.range (N - r), u (j + r) * conj (u j)‖ := by
                refine Finset.sum_bij (fun q₂ _ => q₂ - q₁) ?_ ?_ ?_ ?_
                · intro q₂ hq₂; rw [Finset.mem_Ico]; rw [Finset.mem_Ioo] at hq₂; omega
                · intro a1 ha1 a2 ha2 h; rw [Finset.mem_Ioo] at ha1 ha2; omega
                · intro r hr; rw [Finset.mem_Ico] at hr
                  exact ⟨q₁ + r, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro q₂ hq₂; rw [Finset.mem_Ioo] at hq₂
                  rw [if_neg (by omega), if_neg (by omega)]
              rw [h1]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun r hr => by simp only [Finset.mem_Ico] at hr ⊢; omega)
                (fun _ _ _ => norm_nonneg _)
            linarith
          calc ∑ q₁ ∈ Finset.range Q, ∑ q₂ ∈ Finset.range Q,
                (if q₁ = q₂ then (N : ℝ)
                 else if q₂ < q₁ then ‖∑ j ∈ Finset.range (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
                 else ‖∑ j ∈ Finset.range (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖)
              ≤ ∑ _q₁ ∈ Finset.range Q,
                  ((N : ℝ) + 2 * ∑ r ∈ Finset.Ico 1 Q, ‖∑ j ∈ Finset.range (N - r), u (j + r) * conj (u j)‖) :=
                Finset.sum_le_sum hinner_split
            _ = (Q : ℝ) * (N : ℝ) + 2 * (Q : ℝ) * ∑ r ∈ Finset.Ico 1 Q,
                  ‖∑ j ∈ Finset.range (N - r), u (j + r) * conj (u j)‖ := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hcomb : (Q : ℝ) ^ 2 * ‖∑ j ∈ Finset.range N, u j‖ ^ 2 ≤
      2 * (N : ℝ) * ((Q : ℝ) * (N : ℝ) + 2 * (Q : ℝ) * ∑ r ∈ Finset.Ico 1 Q,
        ‖∑ j ∈ Finset.range (N - r), u (j + r) * conj (u j)‖) := by
    have hnn : 0 ≤ ∑ m ∈ M_set, ‖∑ q ∈ Finset.range Q, v (m + (q : ℤ))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 := hcs.trans (mul_le_mul_of_nonneg_right hM_card hnn)
    exact h1.trans (mul_le_mul_of_nonneg_left hexpand (by positivity))
  have hdiv := div_le_div_of_nonneg_right hcomb (show (0 : ℝ) ≤ (Q : ℝ) ^ 2 by positivity)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hQ_pos.ne')] at hdiv
  refine hdiv.trans_eq ?_
  field_simp [hQ_pos.ne']; ring

private lemma vdc_third_diff_abs (g : ℕ → ℝ) (a N : ℕ) {lam3 A : ℝ}
    (hlam3 : 0 < lam3) (hA : 1 ≤ A)
    (hdiff3 : (∀ j : ℕ, j + 3 < N →
        let d2 k := (g (a + k + 2) - g (a + k + 1)) - (g (a + k + 1) - g (a + k))
        lam3 ≤ d2 (j + 1) - d2 j ∧ d2 (j + 1) - d2 j ≤ A * lam3) ∨
      (∀ j : ℕ, j + 3 < N →
        let d2 k := (g (a + k + 2) - g (a + k + 1)) - (g (a + k + 1) - g (a + k))
        lam3 ≤ -(d2 (j + 1) - d2 j) ∧ -(d2 (j + 1) - d2 j) ≤ A * lam3)) :
    ‖∑ j ∈ Finset.range N, e (g (a + j))‖ ≤
      6 * Real.sqrt A * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) +
      12 * Real.sqrt (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) := by
  have hN_nn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  by_cases hbig : 1 ≤ lam3
  · have hpow : 1 ≤ lam3 ^ (1 / 6 : ℝ) := Real.one_le_rpow hbig (by norm_num)
    have hsqA : 1 ≤ Real.sqrt A := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hA
    calc ‖∑ j ∈ Finset.range N, e (g (a + j))‖
        ≤ ∑ j ∈ Finset.range N, ‖e (g (a + j))‖ := norm_sum_le _ _
      _ = (N : ℝ) := by simp [norm_e]
      _ ≤ 6 * Real.sqrt A * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) +
            12 * Real.sqrt (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) := by
          have h1 : (N : ℝ) ≤ 6 * Real.sqrt A * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) := by
            nlinarith [mul_nonneg hN_nn (show 0 ≤ Real.sqrt A by positivity)]
          linarith [show (0 : ℝ) ≤ 12 * Real.sqrt (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) by positivity]
  · push Not at hbig
    let Qreal : ℝ := lam3 ^ (-(1 / 3 : ℝ))
    have hQreal_gt1 : 1 < Qreal := by
      dsimp [Qreal]
      rw [Real.rpow_neg hlam3.le, one_lt_inv_iff₀]
      exact ⟨Real.rpow_pos_of_pos hlam3 _, Real.rpow_lt_one hlam3.le hbig (by norm_num)⟩
    by_cases hQbig : (N : ℝ) < Qreal
    · -- Trivial bound N ≤ √N * Qreal^(1/2) = √N * lam3^(-1/6)
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt Qreal ≥ (N : ℝ) := by
        have h1 : Real.sqrt (N : ℝ) ≤ Real.sqrt Qreal := Real.sqrt_le_sqrt hQbig.le
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (N : ℝ))
        rw [Real.mul_self_sqrt hN_nn] at h2
        exact h2
      have hsqQ : Real.sqrt Qreal = lam3 ^ (-(1 / 6 : ℝ)) := by
        dsimp [Qreal]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam3.le]; norm_num
      rw [hsqQ] at hsq
      calc ‖∑ j ∈ Finset.range N, e (g (a + j))‖
          ≤ ∑ j ∈ Finset.range N, ‖e (g (a + j))‖ := norm_sum_le _ _
        _ = (N : ℝ) := by simp [norm_e]
        _ ≤ 6 * Real.sqrt A * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) +
              12 * Real.sqrt (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) := by
            linarith [show (0 : ℝ) ≤ 6 * Real.sqrt A * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) by positivity,
              show (0 : ℝ) ≤ Real.sqrt (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) by positivity]
    · push Not at hQbig
      let Q : ℕ := ⌊Qreal⌋₊
      have hQ1 : 1 ≤ Q := Nat.le_floor (by norm_cast; linarith)
      have hQN : Q ≤ N := Nat.floor_le_of_le hQbig
      have hQ_le : (Q : ℝ) ≤ Qreal := Nat.floor_le (by linarith)
      have hQ_ge : Qreal / 2 ≤ (Q : ℝ) := by
        have h1 : Qreal < (Q : ℝ) + 1 := Nat.lt_floor_add_one Qreal
        have h2 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        linarith
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
      have hweyl := weyl_a_process (fun j => e (g (a + j))) N Q hQ1 hQN (fun _ _ => by rw [norm_e])
      have htele_r : ∀ r j : ℕ,
          ((g (a + j + 2 + r) - g (a + j + 2)) - (g (a + j + 1 + r) - g (a + j + 1))) -
          ((g (a + j + 1 + r) - g (a + j + 1)) - (g (a + j + r) - g (a + j))) =
          ∑ t ∈ Finset.range r,
            (((g (a + (j + t + 1) + 2) - g (a + (j + t + 1) + 1)) -
              (g (a + (j + t + 1) + 1) - g (a + (j + t + 1)))) -
             ((g (a + (j + t) + 2) - g (a + (j + t) + 1)) -
              (g (a + (j + t) + 1) - g (a + (j + t))))) := by
        intro r j
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ← ih]
          have e1 : a + j + 2 + (r + 1) = a + (j + r + 1) + 2 := by omega
          have e2 : a + j + 1 + (r + 1) = a + (j + r + 1) + 1 := by omega
          have e3 : a + j + (r + 1) = a + (j + r + 1) := by omega
          have e4 : a + j + 2 + r = a + (j + r) + 2 := by omega
          have e5 : a + j + 1 + r = a + (j + r) + 1 := by omega
          have e6 : a + j + r = a + (j + r) := by omega
          rw [e1, e2, e3, e4, e5, e6]; ring
      have hr_bd : ∀ r ∈ Finset.Ico 1 Q,
          ‖∑ j ∈ Finset.range (N - r), e (g (a + (j + r))) * conj (e (g (a + j)))‖ ≤
            6 * A * (N : ℝ) * Real.sqrt ((r : ℝ) * lam3) + 11 / Real.sqrt ((r : ℝ) * lam3) := by
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
        have hrewrite : ∑ j ∈ Finset.range (N - r), e (g (a + (j + r))) * conj (e (g (a + j))) =
            ∑ j ∈ Finset.range (N - r), e ((fun k => g (k + r) - g k) (a + j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← e_neg, ← e_add, show a + (j + r) = a + j + r by omega]; ring_nf
        rw [hrewrite]
        have hstep_nr : ‖∑ j ∈ Finset.range (N - r), e ((fun k => g (k + r) - g k) (a + j))‖ ≤
            6 * A * ((N - r : ℕ) : ℝ) * Real.sqrt ((r : ℝ) * lam3) + 11 / Real.sqrt ((r : ℝ) * lam3) := by
          apply vdc_second_diff_abs (fun k => g (k + r) - g k) a (N - r) (mul_pos hr_pos hlam3) hA
          rcases hdiff3 with hpos | hneg
          · left; intro j hj
            rw [htele_r r j]
            constructor
            · calc (r : ℝ) * lam3 = ∑ _t ∈ Finset.range r, lam3 := by simp
                _ ≤ _ := Finset.sum_le_sum fun t ht => (hpos (j + t) (by rw [Finset.mem_range] at ht; omega)).1
            · calc _ ≤ ∑ _t ∈ Finset.range r, A * lam3 :=
                    Finset.sum_le_sum fun t ht => (hpos (j + t) (by rw [Finset.mem_range] at ht; omega)).2
                _ = A * ((r : ℝ) * lam3) := by simp; ring
          · right; intro j hj
            rw [htele_r r j, ← Finset.sum_neg_distrib]
            constructor
            · calc (r : ℝ) * lam3 = ∑ _t ∈ Finset.range r, lam3 := by simp
                _ ≤ _ := Finset.sum_le_sum fun t ht => (hneg (j + t) (by rw [Finset.mem_range] at ht; omega)).1
            · calc _ ≤ ∑ _t ∈ Finset.range r, A * lam3 :=
                    Finset.sum_le_sum fun t ht => (hneg (j + t) (by rw [Finset.mem_range] at ht; omega)).2
                _ = A * ((r : ℝ) * lam3) := by simp; ring
        have hNr : ((N - r : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N r
        nlinarith [mul_pos (show 0 < 6 * A by linarith) (Real.sqrt_pos.mpr (mul_pos hr_pos hlam3))]
      -- Sum √r ≤ Q * √Q and ∑ 1/√r ≤ 2 * √Q
      have hsum_sqrt : ∑ r ∈ Finset.Ico 1 Q, Real.sqrt (r : ℝ) ≤ (Q : ℝ) * Real.sqrt (Q : ℝ) := by
        calc ∑ r ∈ Finset.Ico 1 Q, Real.sqrt (r : ℝ)
            ≤ ∑ _r ∈ Finset.Ico 1 Q, Real.sqrt (Q : ℝ) :=
              Finset.sum_le_sum fun r hr => Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_Ico.mp hr).2.le)
          _ = ((Q - 1 : ℕ) : ℝ) * Real.sqrt (Q : ℝ) := by simp
          _ ≤ (Q : ℝ) * Real.sqrt (Q : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le Q 1) (Real.sqrt_nonneg _)
      have hsum_inv_sqrt : ∑ r ∈ Finset.Ico 1 Q, 1 / Real.sqrt (r : ℝ) ≤ 2 * Real.sqrt (Q : ℝ) := by
        have hIcc : ∀ K : ℕ, ∑ r ∈ Finset.Icc 1 K, 1 / Real.sqrt (r : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
          intro K
          induction K with
          | zero => simp
          | succ k ih =>
            rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
              ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.sum_insert (by simp)]
            have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
                2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
              have hd : Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) =
                  1 / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by
                rw [eq_div_iff (by positivity)]
                have : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                    (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) =
                    (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt (k : ℝ)) ^ 2 := by ring
                rw [this, Real.sq_sqrt hk1_pos.le, Real.sq_sqrt (Nat.cast_nonneg k)]; push_cast; ring
              rw [hd, mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hk1_pos) (by positivity)]
              nlinarith [Real.sqrt_le_sqrt (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by push_cast; linarith)]
            linarith
        calc ∑ r ∈ Finset.Ico 1 Q, 1 / Real.sqrt (r : ℝ)
            ≤ ∑ r ∈ Finset.Icc 1 Q, 1 / Real.sqrt (r : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun r hr => by simp only [Finset.mem_Ico, Finset.mem_Icc] at hr ⊢; omega)
                (fun _ _ _ => by positivity)
          _ ≤ 2 * Real.sqrt (Q : ℝ) := hIcc Q
      have hsum_r : ∑ r ∈ Finset.Ico 1 Q,
          ‖∑ j ∈ Finset.range (N - r), e (g (a + (j + r))) * conj (e (g (a + j)))‖ ≤
          6 * A * (N : ℝ) * (Q : ℝ) * Real.sqrt ((Q : ℝ) * lam3) +
          22 * Real.sqrt (Q : ℝ) / Real.sqrt lam3 := by
        calc ∑ r ∈ Finset.Ico 1 Q,
              ‖∑ j ∈ Finset.range (N - r), e (g (a + (j + r))) * conj (e (g (a + j)))‖
            ≤ ∑ r ∈ Finset.Ico 1 Q,
                (6 * A * (N : ℝ) * Real.sqrt ((r : ℝ) * lam3) + 11 / Real.sqrt ((r : ℝ) * lam3)) :=
              Finset.sum_le_sum hr_bd
          _ = (6 * A * (N : ℝ) * Real.sqrt lam3) * (∑ r ∈ Finset.Ico 1 Q, Real.sqrt (r : ℝ)) +
              (11 / Real.sqrt lam3) * (∑ r ∈ Finset.Ico 1 Q, 1 / Real.sqrt (r : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun r _ => ?_
                rw [Real.sqrt_mul (Nat.cast_nonneg r)]; ring
              · refine Finset.sum_congr rfl fun r _ => ?_
                rw [Real.sqrt_mul (Nat.cast_nonneg r)]; ring
          _ ≤ (6 * A * (N : ℝ) * Real.sqrt lam3) * ((Q : ℝ) * Real.sqrt (Q : ℝ)) +
              (11 / Real.sqrt lam3) * (2 * Real.sqrt (Q : ℝ)) := by
              gcongr
          _ = 6 * A * (N : ℝ) * (Q : ℝ) * Real.sqrt ((Q : ℝ) * lam3) +
              22 * Real.sqrt (Q : ℝ) / Real.sqrt lam3 := by
              rw [Real.sqrt_mul hQ_pos.le]; ring
      -- Substitute into hweyl and simplify using Qreal/2 ≤ Q ≤ Qreal
      have hsq_bd : ‖∑ j ∈ Finset.range N, e (g (a + j))‖ ^ 2 ≤
          (36 * A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ)) + (144 * (N : ℝ) * lam3 ^ (-(1 / 3 : ℝ))) := by
        have hstep1 : ‖∑ j ∈ Finset.range N, e (g (a + j))‖ ^ 2 ≤
            2 * (N : ℝ) ^ 2 / (Q : ℝ) +
            (4 * (N : ℝ) / (Q : ℝ)) * (6 * A * (N : ℝ) * (Q : ℝ) * Real.sqrt ((Q : ℝ) * lam3) +
              22 * Real.sqrt (Q : ℝ) / Real.sqrt lam3) :=
          hweyl.trans (by gcongr)
        have hterm1 : 2 * (N : ℝ) ^ 2 / (Q : ℝ) ≤ 4 * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ) := by
          have h1 : 1 / (Q : ℝ) ≤ 2 / Qreal := by
            rw [div_le_div_iff₀ hQ_pos (by linarith)]; linarith
          have h2 : 1 / Qreal = lam3 ^ (1 / 3 : ℝ) := by
            dsimp [Qreal]; rw [Real.rpow_neg hlam3.le, one_div, inv_inv]
          calc 2 * (N : ℝ) ^ 2 / (Q : ℝ) = 2 * (N : ℝ) ^ 2 * (1 / (Q : ℝ)) := by ring
            _ ≤ 2 * (N : ℝ) ^ 2 * (2 / Qreal) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 4 * (N : ℝ) ^ 2 * (1 / Qreal) := by ring
            _ = 4 * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ) := by rw [h2]
        have hterm2 : (4 * (N : ℝ) / (Q : ℝ)) * (6 * A * (N : ℝ) * (Q : ℝ) * Real.sqrt ((Q : ℝ) * lam3)) ≤
            24 * A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ) := by
          have hsimp : (4 * (N : ℝ) / (Q : ℝ)) * (6 * A * (N : ℝ) * (Q : ℝ) * Real.sqrt ((Q : ℝ) * lam3)) =
              24 * A * (N : ℝ) ^ 2 * Real.sqrt ((Q : ℝ) * lam3) := by
            field_simp [hQ_pos.ne']; ring
          rw [hsimp]
          have hsqQ : Real.sqrt ((Q : ℝ) * lam3) ≤ lam3 ^ (1 / 3 : ℝ) := by
            calc Real.sqrt ((Q : ℝ) * lam3) ≤ Real.sqrt (Qreal * lam3) :=
                  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hQ_le hlam3.le)
              _ = lam3 ^ (1 / 3 : ℝ) := by
                  dsimp [Qreal]
                  rw [show lam3 ^ (-(1 / 3 : ℝ)) * lam3 = lam3 ^ (2 / 3 : ℝ) by
                    conv_lhs => arg 2; rw [← Real.rpow_one lam3]
                    rw [← Real.rpow_add hlam3]; norm_num,
                    Real.sqrt_eq_rpow (lam3 ^ (2 / 3 : ℝ)), ← Real.rpow_mul hlam3.le]
                  norm_num
          exact mul_le_mul_of_nonneg_left hsqQ (by positivity)
        have hterm3 : (4 * (N : ℝ) / (Q : ℝ)) * (22 * Real.sqrt (Q : ℝ) / Real.sqrt lam3) ≤
            144 * (N : ℝ) * lam3 ^ (-(1 / 3 : ℝ)) := by
          have hsimp : (4 * (N : ℝ) / (Q : ℝ)) * (22 * Real.sqrt (Q : ℝ) / Real.sqrt lam3) =
              88 * (N : ℝ) / Real.sqrt ((Q : ℝ) * lam3) := by
            rw [Real.sqrt_mul hQ_pos.le]
            have hqsq : Real.sqrt (Q : ℝ) * Real.sqrt (Q : ℝ) = (Q : ℝ) := Real.mul_self_sqrt hQ_pos.le
            field_simp [hQ_pos.ne', (Real.sqrt_pos.mpr hQ_pos).ne', (Real.sqrt_pos.mpr hlam3).ne']
            nlinarith [hqsq]
          rw [hsimp]
          have hlo : lam3 ^ (1 / 3 : ℝ) / Real.sqrt 2 ≤ Real.sqrt ((Q : ℝ) * lam3) := by
            have h1 : (Qreal / 2) * lam3 = lam3 ^ (2 / 3 : ℝ) / 2 := by
              dsimp [Qreal]
              rw [div_mul_eq_mul_div]
              congr 1
              conv_lhs => arg 2; rw [← Real.rpow_one lam3]
              rw [← Real.rpow_add hlam3]; norm_num
            calc lam3 ^ (1 / 3 : ℝ) / Real.sqrt 2
                = Real.sqrt (lam3 ^ (2 / 3 : ℝ) / 2) := by
                  rw [Real.sqrt_div (Real.rpow_nonneg hlam3.le _), Real.sqrt_eq_rpow (lam3 ^ (2 / 3 : ℝ)),
                    ← Real.rpow_mul hlam3.le]; norm_num
              _ = Real.sqrt ((Qreal / 2) * lam3) := by rw [h1]
              _ ≤ Real.sqrt ((Q : ℝ) * lam3) :=
                  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hQ_ge hlam3.le)
          have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have hinv : 1 / Real.sqrt ((Q : ℝ) * lam3) ≤ Real.sqrt 2 * lam3 ^ (-(1 / 3 : ℝ)) := by
            have h1 := one_div_le_one_div_of_le (by positivity) hlo
            rw [one_div_div, div_eq_mul_inv (Real.sqrt 2), ← Real.rpow_neg hlam3.le] at h1
            exact h1
          calc 88 * (N : ℝ) / Real.sqrt ((Q : ℝ) * lam3)
              = 88 * (N : ℝ) * (1 / Real.sqrt ((Q : ℝ) * lam3)) := by ring
            _ ≤ 88 * (N : ℝ) * (Real.sqrt 2 * lam3 ^ (-(1 / 3 : ℝ))) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ ≤ 144 * (N : ℝ) * lam3 ^ (-(1 / 3 : ℝ)) := by
                nlinarith [mul_nonneg hN_nn (Real.rpow_nonneg hlam3.le (-(1 / 3 : ℝ)))]
        rw [mul_add] at hstep1
        have hA4 : 4 * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ) ≤ 4 * A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ) := by
          nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) (Real.rpow_nonneg hlam3.le (1 / 3 : ℝ))]
        linarith [show 0 ≤ A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ) by positivity]
      -- Take square roots using √(X + Y) ≤ √X + √Y
      have hsq_le := Real.sqrt_le_sqrt hsq_bd
      rw [Real.sqrt_sq (norm_nonneg _)] at hsq_le
      have hsubadd : Real.sqrt (36 * A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ) +
          144 * (N : ℝ) * lam3 ^ (-(1 / 3 : ℝ))) ≤
          Real.sqrt (36 * A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ)) +
          Real.sqrt (144 * (N : ℝ) * lam3 ^ (-(1 / 3 : ℝ))) := by
        have h1 : 0 ≤ Real.sqrt (36 * A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ)) := Real.sqrt_nonneg _
        have h2 : 0 ≤ Real.sqrt (144 * (N : ℝ) * lam3 ^ (-(1 / 3 : ℝ))) := Real.sqrt_nonneg _
        rw [Real.sqrt_le_left (by positivity), add_sq,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith
      have ha : Real.sqrt (36 * A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ)) =
          6 * Real.sqrt A * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show Real.sqrt 36 = 6 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_sq hN_nn, Real.sqrt_eq_rpow (lam3 ^ (1 / 3 : ℝ)), ← Real.rpow_mul hlam3.le]
        norm_num
      have hb : Real.sqrt (144 * (N : ℝ) * lam3 ^ (-(1 / 3 : ℝ))) =
          12 * Real.sqrt (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show Real.sqrt 144 = 12 by rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_eq_rpow (lam3 ^ (-(1 / 3 : ℝ))), ← Real.rpow_mul hlam3.le]
        norm_num
      linarith [hsq_le.trans hsubadd, ha, hb]

/-! ## Part 4: Dyadic bounds and proof of Cloitre's conjecture -/

private lemma second_diff_bounds_of_deriv2 (f f' f'' : ℝ → ℝ) (a N : ℕ) (lo hi : ℝ)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ), HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ), lo ≤ f'' x ∧ f'' x ≤ hi) :
    ∀ j : ℕ, j + 2 < N →
      lo ≤ (f ((a + j + 2 : ℕ) : ℝ) - f ((a + j + 1 : ℕ) : ℝ)) -
           (f ((a + j + 1 : ℕ) : ℝ) - f ((a + j : ℕ) : ℝ)) ∧
      (f ((a + j + 2 : ℕ) : ℝ) - f ((a + j + 1 : ℕ) : ℝ)) -
      (f ((a + j + 1 : ℕ) : ℝ) - f ((a + j : ℕ) : ℝ)) ≤ hi := by
  intro j hj
  let x₀ : ℝ := ((a + j : ℕ) : ℝ)
  have hx₀_ge : (a : ℝ) ≤ x₀ := by dsimp [x₀]; exact_mod_cast Nat.le_add_right a j
  have hx₀_le : x₀ + 2 ≤ ((a + N : ℕ) : ℝ) := by
    dsimp [x₀]; exact_mod_cast (show a + j + 2 ≤ a + N by omega)
  let d₁ : ℝ → ℝ := fun t => f (t + 1) - f t
  have hd₁ : ∀ t ∈ Set.Icc x₀ (x₀ + 1), HasDerivAt d₁ (f' (t + 1) - f' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => f (s + 1)) (f' (t + 1) * 1) t :=
      (hf (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp t ((hasDerivAt_id t).add_const 1)
    rw [mul_one] at h1
    exact h1.sub (hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hd₁_cont : ContinuousOn d₁ (Set.Icc x₀ (x₀ + 1)) := fun t ht =>
    (hd₁ t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope1⟩ := exists_hasDerivAt_eq_slope d₁ (fun t => f' (t + 1) - f' t)
    (by linarith : x₀ < x₀ + 1) hd₁_cont (fun t ht => hd₁ t (Set.Ioo_subset_Icc_self ht))
  have hc_ge : (a : ℝ) ≤ c := by linarith [hc.1]
  have hc_le : c + 1 ≤ ((a + N : ℕ) : ℝ) := by linarith [hc.2]
  have hf'_cont : ContinuousOn f' (Set.Icc c (c + 1)) := fun t ht =>
    (hf' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope2⟩ := exists_hasDerivAt_eq_slope f' f''
    (by linarith : c < c + 1) hf'_cont
    (fun t ht => hf' t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hξ_mem : ξ ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ) := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hcast1 : ((a + j + 1 : ℕ) : ℝ) = x₀ + 1 := by dsimp [x₀]; push_cast; ring
  have hcast2 : ((a + j + 2 : ℕ) : ℝ) = x₀ + 2 := by dsimp [x₀]; push_cast; ring
  have heq : (f ((a + j + 2 : ℕ) : ℝ) - f ((a + j + 1 : ℕ) : ℝ)) -
      (f ((a + j + 1 : ℕ) : ℝ) - f ((a + j : ℕ) : ℝ)) = f'' ξ := by
    rw [hcast1, hcast2]
    have h1 : f' (c + 1) - f' c = d₁ (x₀ + 1) - d₁ x₀ := by
      have hden : (x₀ + 1) - x₀ = 1 := by ring
      rw [hden, div_one] at hslope1; exact hslope1
    have h2 : f'' ξ = f' (c + 1) - f' c := by
      have hden : (c + 1) - c = 1 := by ring
      rw [hden, div_one] at hslope2; exact hslope2
    rw [h2, h1]; dsimp [d₁]; rw [show x₀ + 1 + 1 = x₀ + 2 by ring]
  rw [heq]
  exact hf'' ξ hξ_mem

private lemma third_diff_bounds_of_deriv3 (f f' f'' f''' : ℝ → ℝ) (a N : ℕ) (lo hi : ℝ)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ), HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ), HasDerivAt f'' (f''' x) x)
    (hf''' : ∀ x ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ), lo ≤ f''' x ∧ f''' x ≤ hi) :
    ∀ j : ℕ, j + 3 < N →
      let d2 := fun k => (f ((a + k + 2 : ℕ) : ℝ) - f ((a + k + 1 : ℕ) : ℝ)) -
          (f ((a + k + 1 : ℕ) : ℝ) - f ((a + k : ℕ) : ℝ))
      lo ≤ d2 (j + 1) - d2 j ∧ d2 (j + 1) - d2 j ≤ hi := by
  intro j hj
  dsimp only
  let x₀ : ℝ := ((a + j : ℕ) : ℝ)
  have hx₀_ge : (a : ℝ) ≤ x₀ := by dsimp [x₀]; exact_mod_cast Nat.le_add_right a j
  have hx₀_le : x₀ + 3 ≤ ((a + N : ℕ) : ℝ) := by
    dsimp [x₀]; exact_mod_cast (show a + j + 3 ≤ a + N by omega)
  let g₂ : ℝ → ℝ := fun t => (f (t + 2) - f (t + 1)) - (f (t + 1) - f t)
  let g₂' : ℝ → ℝ := fun t => (f' (t + 2) - f' (t + 1)) - (f' (t + 1) - f' t)
  have hg₂ : ∀ t ∈ Set.Icc x₀ (x₀ + 1), HasDerivAt g₂ (g₂' t) t := by
    intro t ht
    have h0 := hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 : HasDerivAt (fun s => f (s + 1)) (f' (t + 1)) t := by
      simpa [Function.comp_def, mul_one] using
        (hf (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp t ((hasDerivAt_id t).add_const 1)
    have h2 : HasDerivAt (fun s => f (s + 2)) (f' (t + 2)) t := by
      simpa [Function.comp_def, mul_one] using
        (hf (t + 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp t ((hasDerivAt_id t).add_const 2)
    exact (h2.sub h1).sub (h1.sub h0)
  obtain ⟨c₁, hc₁, hs1⟩ := exists_hasDerivAt_eq_slope g₂ g₂' (by linarith : x₀ < x₀ + 1)
    (fun t ht => (hg₂ t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg₂ t (Set.Ioo_subset_Icc_self ht))
  let g₁ : ℝ → ℝ := fun t => f' (t + 1) - f' t
  let g₁' : ℝ → ℝ := fun t => f'' (t + 1) - f'' t
  have hg₁ : ∀ t ∈ Set.Icc c₁ (c₁ + 1), HasDerivAt g₁ (g₁' t) t := by
    intro t ht
    have h0 := hf' t ⟨by linarith [hc₁.1, ht.1], by linarith [hc₁.2, ht.2]⟩
    have h1 : HasDerivAt (fun s => f' (s + 1)) (f'' (t + 1)) t := by
      simpa [Function.comp_def, mul_one] using
        (hf' (t + 1) ⟨by linarith [hc₁.1, ht.1], by linarith [hc₁.2, ht.2]⟩).comp t
          ((hasDerivAt_id t).add_const 1)
    exact h1.sub h0
  obtain ⟨c₂, hc₂, hs2⟩ := exists_hasDerivAt_eq_slope g₁ g₁' (by linarith : c₁ < c₁ + 1)
    (fun t ht => (hg₁ t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg₁ t (Set.Ioo_subset_Icc_self ht))
  obtain ⟨ξ, hξ, hs3⟩ := exists_hasDerivAt_eq_slope f'' f''' (by linarith : c₂ < c₂ + 1)
    (fun t ht => (hf'' t ⟨by linarith [hc₁.1, hc₂.1, ht.1], by linarith [hc₁.2, hc₂.2, ht.2]⟩).continuousAt.continuousWithinAt)
    (fun t ht => hf'' t ⟨by linarith [hc₁.1, hc₂.1, ht.1], by linarith [hc₁.2, hc₂.2, ht.2]⟩)
  have hξ_mem : ξ ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ) :=
    ⟨by linarith [hc₁.1, hc₂.1, hξ.1], by linarith [hc₁.2, hc₂.2, hξ.2]⟩
  have hcast1 : ((a + j + 1 : ℕ) : ℝ) = x₀ + 1 := by dsimp [x₀]; push_cast; ring
  have hcast2 : ((a + j + 2 : ℕ) : ℝ) = x₀ + 2 := by dsimp [x₀]; push_cast; ring
  have hcast1a : ((a + (j + 1) : ℕ) : ℝ) = x₀ + 1 := by dsimp [x₀]; push_cast; ring
  have hcast1b : ((a + (j + 1) + 1 : ℕ) : ℝ) = x₀ + 2 := by dsimp [x₀]; push_cast; ring
  have hcast1c : ((a + (j + 1) + 2 : ℕ) : ℝ) = x₀ + 3 := by dsimp [x₀]; push_cast; ring
  have heq : (f ((a + (j + 1) + 2 : ℕ) : ℝ) - f ((a + (j + 1) + 1 : ℕ) : ℝ) -
      (f ((a + (j + 1) + 1 : ℕ) : ℝ) - f ((a + (j + 1) : ℕ) : ℝ))) -
      (f ((a + j + 2 : ℕ) : ℝ) - f ((a + j + 1 : ℕ) : ℝ) -
      (f ((a + j + 1 : ℕ) : ℝ) - f ((a + j : ℕ) : ℝ))) = f''' ξ := by
    rw [hcast1, hcast2, hcast1a, hcast1b, hcast1c]
    have h1 : g₂' c₁ = g₂ (x₀ + 1) - g₂ x₀ := by
      have hd : (x₀ + 1) - x₀ = 1 := by ring
      rw [hd, div_one] at hs1; exact hs1
    have h2 : g₁' c₂ = g₁ (c₁ + 1) - g₁ c₁ := by
      have hd : (c₁ + 1) - c₁ = 1 := by ring
      rw [hd, div_one] at hs2; exact hs2
    have h3 : f''' ξ = f'' (c₂ + 1) - f'' c₂ := by
      have hd : (c₂ + 1) - c₂ = 1 := by ring
      rw [hd, div_one] at hs3; exact hs3
    have h2' : g₂' c₁ = g₁ (c₁ + 1) - g₁ c₁ := by
      dsimp [g₂', g₁]; rw [show c₁ + 1 + 1 = c₁ + 2 by ring]
    rw [h3, show f'' (c₂ + 1) - f'' c₂ = g₁' c₂ from rfl, h2, ← h2', h1]
    dsimp [g₂]
    rw [show x₀ + 1 + 2 = x₀ + 3 by ring, show x₀ + 1 + 1 = x₀ + 2 by ring]
  rw [heq]
  exact hf''' ξ hξ_mem

private lemma sum_inv_Ico_pow2_le (L : ℕ) :
    ∑ h ∈ Finset.Ico (1 : ℕ) (2 ^ L), (1 / (h : ℝ)) ≤ (L : ℝ) := by
  induction L with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico (1 : ℕ) (2 ^ (k + 1)) =
        Finset.Ico (1 : ℕ) (2 ^ k) ∪ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
      ext h
      simp only [Finset.mem_Ico, Finset.mem_union]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hdisj : Disjoint (Finset.Ico (1 : ℕ) (2 ^ k)) (Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro h h1 h2
      simp only [Finset.mem_Ico] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ h ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (1 / (h : ℝ)) ≤ 1 := by
      have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      calc ∑ h ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (1 / (h : ℝ))
          ≤ ∑ _h ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (1 / ((2 ^ k : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun h hh => ?_
            exact one_div_le_one_div_of_le h2k_pos (by exact_mod_cast (Finset.mem_Ico.mp hh).1)
        _ = ((2 ^ (k + 1) - 2 ^ k : ℕ) : ℝ) * (1 / ((2 ^ k : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ = 1 := by
            have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
            rw [hsub]; field_simp [h2k_pos.ne']
    push_cast
    linarith

private lemma exists_pow2_between {T : ℝ} (hT : 2 ≤ T) :
    ∃ L : ℕ, 1 ≤ L ∧ ((2 ^ L : ℕ) : ℝ) ≤ T ∧ T / 2 < ((2 ^ L : ℕ) : ℝ) ∧
      ((L + 1 : ℕ) : ℝ) ≤ 2 * Real.log T + 2 := by
  let m : ℕ := ⌊T⌋₊
  have hm2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast hT)
  let L : ℕ := Nat.log 2 m
  have hL1 : 1 ≤ L := by
    have h1 : Nat.log 2 2 ≤ Nat.log 2 m := Nat.log_mono_right hm2
    have h2 : Nat.log 2 2 = 1 := by decide
    dsimp [L]; omega
  have hpow_le : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle_T : ((2 ^ L : ℕ) : ℝ) ≤ T :=
    (show ((2 ^ L : ℕ) : ℝ) ≤ (m : ℝ) by exact_mod_cast hpow_le).trans (Nat.floor_le (by linarith))
  have hgt_T2 : T / 2 < ((2 ^ L : ℕ) : ℝ) := by
    have h1 : T < (m : ℝ) + 1 := Nat.lt_floor_add_one T
    have h2 : m + 1 ≤ 2 ^ (L + 1) := hlt_pow
    have h3 : (m : ℝ) + 1 ≤ ((2 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    have h4 : ((2 ^ (L + 1) : ℕ) : ℝ) = 2 * ((2 ^ L : ℕ) : ℝ) := by
      rw [pow_succ]; push_cast; ring
    linarith
  have hL_log : ((L + 1 : ℕ) : ℝ) ≤ 2 * Real.log T + 2 := by
    have hlog_le : Real.log ((2 ^ L : ℕ) : ℝ) ≤ Real.log T :=
      Real.log_le_log (by positivity) hle_T
    have hlog_pow : Real.log ((2 ^ L : ℕ) : ℝ) = (L : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hL_bd : (L : ℝ) ≤ 2 * Real.log T := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
    push_cast; linarith
  exact ⟨L, hL1, hle_T, hgt_T2, hL_log⟩

private lemma sum_Icc_dyadic_bound (g : ℕ → ℝ) (U : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (h1 : |g 1| ≤ B)
    (hblk : ∀ J : ℕ, 1 ≤ J → J < U → |∑ k ∈ Finset.Ioc J (min (2 * J) U), g k| ≤ B) :
    |∑ k ∈ Finset.Icc 1 U, g k| ≤ ((Nat.log 2 U + 2 : ℕ) : ℝ) * B := by
  by_cases hU0 : U = 0
  · subst hU0; simp; positivity
  · have hU1 : 1 ≤ U := by omega
    have hdecomp : ∀ r : ℕ,
        ∑ k ∈ Finset.Icc 1 (min (2 ^ r) U), g k =
          g 1 + ∑ t ∈ Finset.range r,
            ∑ k ∈ Finset.Ioc (min (2 ^ t) U) (min (2 ^ (t + 1)) U), g k := by
      intro r
      induction r with
      | zero =>
        simp [Nat.min_eq_left hU1]
      | succ r ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        have hle : min (2 ^ r) U ≤ min (2 ^ (r + 1)) U :=
          min_le_min_right U (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h1_le : 1 ≤ min (2 ^ r) U := le_min (Nat.one_le_pow r 2 (by norm_num)) hU1
        have hunion : Finset.Icc 1 (min (2 ^ (r + 1)) U) =
            Finset.Icc 1 (min (2 ^ r) U) ∪ Finset.Ioc (min (2 ^ r) U) (min (2 ^ (r + 1)) U) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Icc 1 (min (2 ^ r) U))
            (Finset.Ioc (min (2 ^ r) U) (min (2 ^ (r + 1)) U)) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_Icc] at hk1; simp only [Finset.mem_Ioc] at hk2; omega
        rw [hunion, Finset.sum_union hdisj]
    let R : ℕ := Nat.log 2 U
    have hU_lt : U < 2 ^ (R + 1) := Nat.lt_pow_succ_log_self (by norm_num) U
    have hmin_eq : min (2 ^ (R + 1)) U = U := Nat.min_eq_right hU_lt.le
    conv_lhs => rw [← hmin_eq, hdecomp (R + 1)]
    have hterm : ∀ t ∈ Finset.range (R + 1),
        |∑ k ∈ Finset.Ioc (min (2 ^ t) U) (min (2 ^ (t + 1)) U), g k| ≤ B := by
      intro t _
      by_cases ht : 2 ^ t < U
      · rw [Nat.min_eq_left ht.le, show 2 ^ (t + 1) = 2 * 2 ^ t by rw [pow_succ]; ring]
        exact hblk (2 ^ t) (Nat.one_le_pow t 2 (by norm_num)) ht
      · have hle : U ≤ 2 ^ t := by omega
        have hle2 : U ≤ 2 ^ (t + 1) := hle.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [Nat.min_eq_right hle, Nat.min_eq_right hle2]
        simp [hB]
    calc |g 1 + ∑ t ∈ Finset.range (R + 1),
            ∑ k ∈ Finset.Ioc (min (2 ^ t) U) (min (2 ^ (t + 1)) U), g k|
        ≤ |g 1| + |∑ t ∈ Finset.range (R + 1),
            ∑ k ∈ Finset.Ioc (min (2 ^ t) U) (min (2 ^ (t + 1)) U), g k| := abs_add_le _ _
      _ ≤ B + ∑ t ∈ Finset.range (R + 1),
            |∑ k ∈ Finset.Ioc (min (2 ^ t) U) (min (2 ^ (t + 1)) U), g k| := by
            linarith [Finset.abs_sum_le_sum_abs
              (fun t => ∑ k ∈ Finset.Ioc (min (2 ^ t) U) (min (2 ^ (t + 1)) U), g k)
              (Finset.range (R + 1))]
      _ ≤ B + ∑ _t ∈ Finset.range (R + 1), B := by
            linarith [Finset.sum_le_sum hterm]
      _ = ((R + 2 : ℕ) : ℝ) * B := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

private lemma hasDerivAt_const_div_pow (c : ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => c / t ^ k) (-(k : ℝ) * c / x ^ (k + 1)) x := by
  have h1 := (hasDerivAt_const x c).div (hasDerivAt_pow k x) (pow_ne_zero k hx)
  have hsimp : (0 * x ^ k - c * ((k : ℝ) * x ^ (k - 1))) / (x ^ k) ^ 2 =
      -(k : ℝ) * c / x ^ (k + 1) := by
    cases k with
    | zero => simp
    | succ m =>
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub, pow_succ, pow_succ]
      field_simp [hx]
      ring
  rwa [hsimp] at h1

private lemma sum_Ioc_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (J U : ℕ) :
    ∑ k ∈ Finset.Ioc J (min (2 * J) U), f k =
      ∑ j ∈ Finset.range (min (2 * J) U - J), f (J + 1 + j) := by
  refine Finset.sum_bij (fun k _ => k - (J + 1)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ioc] at hk; rw [Finset.mem_range]
    rcases min_choice (2 * J) U with h | h <;> simp only [h] at hk ⊢ <;> omega
  · intro k1 h1 k2 h2 h
    rw [Finset.mem_Ioc] at h1 h2; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨J + 1 + j, Finset.mem_Ioc.mpr ⟨by omega, ?_⟩, by omega⟩
    rcases min_choice (2 * J) U with h | h <;> simp only [h] at hj ⊢ <;> omega
  · intro k hk
    rw [Finset.mem_Ioc] at hk; congr 1; omega

private lemma vdc_sq_third_bound (c : ℝ) (hc : 0 < c) (J N : ℕ) (hJ1 : 1 ≤ J) (hNJ : N ≤ J) :
    let lam3 : ℝ := 24 * c / (243 * (J : ℝ) ^ 5)
    ‖∑ j ∈ Finset.range N, e (c / ((J + 1 + j : ℕ) : ℝ) ^ 2)‖ ≤
      6 * Real.sqrt 243 * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) +
      12 * Real.sqrt (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) := by
  intro lam3
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hlam3_pos : 0 < lam3 := by dsimp [lam3]; positivity
  apply vdc_third_diff_abs (fun k : ℕ => c / (k : ℝ) ^ 2) (J + 1) N hlam3_pos (by norm_num : (1 : ℝ) ≤ 243)
  right
  have hderiv_bd := third_diff_bounds_of_deriv3
    (fun x => c / x ^ 2) (fun x => -2 * c / x ^ 3)
    (fun x => 6 * c / x ^ 4) (fun x => -24 * c / x ^ 5)
    (J + 1) N (-(243 * lam3)) (-lam3)
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < ((J + 1 : ℕ) : ℝ)) hx.1
      have h := hasDerivAt_const_div_pow c 2 hx_pos.ne'
      have hs : -((2 : ℕ) : ℝ) * c / x ^ (2 + 1) = -2 * c / x ^ 3 := by push_cast; ring
      rwa [hs] at h)
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < ((J + 1 : ℕ) : ℝ)) hx.1
      have h := hasDerivAt_const_div_pow (-2 * c) 3 hx_pos.ne'
      have hs : -((3 : ℕ) : ℝ) * (-2 * c) / x ^ (3 + 1) = 6 * c / x ^ 4 := by push_cast; ring
      rwa [hs] at h)
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < ((J + 1 : ℕ) : ℝ)) hx.1
      have h := hasDerivAt_const_div_pow (6 * c) 4 hx_pos.ne'
      have hs : -((4 : ℕ) : ℝ) * (6 * c) / x ^ (4 + 1) = -24 * c / x ^ 5 := by push_cast; ring
      rwa [hs] at h)
    (fun x hx => by
      have hx_ge : (J : ℝ) ≤ x := by
        have : (J : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ J
        linarith [hx.1]
      have hx_le : x ≤ 3 * (J : ℝ) := by
        have : ((J + 1 + N : ℕ) : ℝ) ≤ 3 * (J : ℝ) := by
          have : J + 1 + N ≤ 3 * J := by omega
          exact_mod_cast this
        linarith [hx.2]
      have hx_pos : 0 < x := lt_of_lt_of_le hJ_pos hx_ge
      have hx5_ge : (J : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ hJ_pos.le hx_ge 5
      have hx5_le : x ^ 5 ≤ 243 * (J : ℝ) ^ 5 := by
        have := pow_le_pow_left₀ hx_pos.le hx_le 5
        have h35 : (3 * (J : ℝ)) ^ 5 = 243 * (J : ℝ) ^ 5 := by ring
        linarith
      have hup : 24 * c / x ^ 5 ≤ 24 * c / (J : ℝ) ^ 5 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hx5_ge
      have hlo : 24 * c / (243 * (J : ℝ) ^ 5) ≤ 24 * c / x ^ 5 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hx5_le
      have heq1 : 243 * lam3 = 24 * c / (J : ℝ) ^ 5 := by dsimp [lam3]; field_simp [hJ_pos.ne']
      have heq2 : -24 * c / x ^ 5 = -(24 * c / x ^ 5) := by ring
      rw [heq2]
      constructor <;> linarith)
  intro j hj
  have h := hderiv_bd j hj
  dsimp only at h ⊢
  constructor <;> linarith

private lemma vdc_sq_second_bound (c : ℝ) (hc : 0 < c) (J N : ℕ) (hJ1 : 1 ≤ J) (hNJ : N ≤ J) :
    let lam2 : ℝ := 6 * c / (81 * (J : ℝ) ^ 4)
    ‖∑ j ∈ Finset.range N, e (c / ((J + 1 + j : ℕ) : ℝ) ^ 2)‖ ≤
      6 * 81 * (N : ℝ) * Real.sqrt lam2 + 11 / Real.sqrt lam2 := by
  intro lam2
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hlam2_pos : 0 < lam2 := by dsimp [lam2]; positivity
  apply vdc_second_diff_abs (fun k : ℕ => c / (k : ℝ) ^ 2) (J + 1) N hlam2_pos (by norm_num : (1 : ℝ) ≤ 81)
  left
  exact second_diff_bounds_of_deriv2
    (fun x => c / x ^ 2) (fun x => -2 * c / x ^ 3) (fun x => 6 * c / x ^ 4)
    (J + 1) N lam2 (81 * lam2)
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < ((J + 1 : ℕ) : ℝ)) hx.1
      have h := hasDerivAt_const_div_pow c 2 hx_pos.ne'
      have hs : -((2 : ℕ) : ℝ) * c / x ^ (2 + 1) = -2 * c / x ^ 3 := by push_cast; ring
      rwa [hs] at h)
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < ((J + 1 : ℕ) : ℝ)) hx.1
      have h := hasDerivAt_const_div_pow (-2 * c) 3 hx_pos.ne'
      have hs : -((3 : ℕ) : ℝ) * (-2 * c) / x ^ (3 + 1) = 6 * c / x ^ 4 := by push_cast; ring
      rwa [hs] at h)
    (fun x hx => by
      have hx_ge : (J : ℝ) ≤ x := by
        have : (J : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ J
        linarith [hx.1]
      have hx_le : x ≤ 3 * (J : ℝ) := by
        have : ((J + 1 + N : ℕ) : ℝ) ≤ 3 * (J : ℝ) := by
          have : J + 1 + N ≤ 3 * J := by omega
          exact_mod_cast this
        linarith [hx.2]
      have hx_pos : 0 < x := lt_of_lt_of_le hJ_pos hx_ge
      have hx4_ge : (J : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ hJ_pos.le hx_ge 4
      have hx4_le : x ^ 4 ≤ 81 * (J : ℝ) ^ 4 := by
        have := pow_le_pow_left₀ hx_pos.le hx_le 4
        have h34 : (3 * (J : ℝ)) ^ 4 = 81 * (J : ℝ) ^ 4 := by ring
        linarith
      have hup : 6 * c / x ^ 4 ≤ 6 * c / (J : ℝ) ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hx4_ge
      have hlo : 6 * c / (81 * (J : ℝ) ^ 4) ≤ 6 * c / x ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hx4_le
      have heq1 : 81 * lam2 = 6 * c / (J : ℝ) ^ 4 := by dsimp [lam2]; field_simp [hJ_pos.ne']
      constructor <;> linarith)

private lemma vdc_sqrt_second_bound (c : ℝ) (hc : 0 < c) (J N : ℕ) (hJ1 : 1 ≤ J) (hNJ : N ≤ J) :
    let lam2 : ℝ := c / (24 * (J : ℝ) ^ (5 / 2 : ℝ))
    ‖∑ j ∈ Finset.range N, e (c / Real.sqrt ((J + 1 + j : ℕ) : ℝ))‖ ≤
      6 * 18 * (N : ℝ) * Real.sqrt lam2 + 11 / Real.sqrt lam2 := by
  intro lam2
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hlam2_pos : 0 < lam2 := by dsimp [lam2]; positivity
  have hrewrite : ∑ j ∈ Finset.range N, e (c / Real.sqrt ((J + 1 + j : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range N, e ((fun k : ℕ => c * (k : ℝ) ^ (-(1 / 2 : ℝ))) ((J + 1) + j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk_pos : (0 : ℝ) < ((J + 1 + j : ℕ) : ℝ) := by positivity
    congr 1
    dsimp only
    rw [Real.rpow_neg hk_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  rw [hrewrite]
  apply vdc_second_diff_abs (fun k : ℕ => c * (k : ℝ) ^ (-(1 / 2 : ℝ))) (J + 1) N
    hlam2_pos (by norm_num : (1 : ℝ) ≤ 18)
  left
  exact second_diff_bounds_of_deriv2
    (fun x => c * x ^ (-(1 / 2 : ℝ)))
    (fun x => -(1 / 2 : ℝ) * c * x ^ (-(3 / 2 : ℝ)))
    (fun x => (3 / 4 : ℝ) * c * x ^ (-(5 / 2 : ℝ)))
    (J + 1) N lam2 (18 * lam2)
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < ((J + 1 : ℕ) : ℝ)) hx.1
      have h1 := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hx_pos.ne')).const_mul c
      have hs : c * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) =
          -(1 / 2 : ℝ) * c * x ^ (-(3 / 2 : ℝ)) := by
        rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
      rwa [hs] at h1)
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < ((J + 1 : ℕ) : ℝ)) hx.1
      have h1 := (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hx_pos.ne')).const_mul (-(1 / 2 : ℝ) * c)
      have hs : -(1 / 2 : ℝ) * c * (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1)) =
          (3 / 4 : ℝ) * c * x ^ (-(5 / 2 : ℝ)) := by
        rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring
      rwa [hs] at h1)
    (fun x hx => by
      have hx_ge : (J : ℝ) ≤ x := by
        have : (J : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ J
        linarith [hx.1]
      have hx_le : x ≤ 3 * (J : ℝ) := by
        have : ((J + 1 + N : ℕ) : ℝ) ≤ 3 * (J : ℝ) := by
          have : J + 1 + N ≤ 3 * J := by omega
          exact_mod_cast this
        linarith [hx.2]
      have hx_pos : 0 < x := lt_of_lt_of_le hJ_pos hx_ge
      have h3_52 : (3 : ℝ) ^ (5 / 2 : ℝ) ≤ 18 := by
        have h1 : (3 : ℝ) ^ (5 / 2 : ℝ) = 9 * Real.sqrt 3 := by
          rw [show (5 / 2 : ℝ) = (2 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
            Real.rpow_two, ← Real.sqrt_eq_rpow]; norm_num
        have h2 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith
      have hlo : lam2 ≤ (3 / 4 : ℝ) * c * x ^ (-(5 / 2 : ℝ)) := by
        have hx_p : x ^ (5 / 2 : ℝ) ≤ 18 * (J : ℝ) ^ (5 / 2 : ℝ) := by
          calc x ^ (5 / 2 : ℝ) ≤ (3 * (J : ℝ)) ^ (5 / 2 : ℝ) :=
                Real.rpow_le_rpow hx_pos.le hx_le (by norm_num)
            _ = (3 : ℝ) ^ (5 / 2 : ℝ) * (J : ℝ) ^ (5 / 2 : ℝ) :=
                Real.mul_rpow (by norm_num) hJ_pos.le
            _ ≤ 18 * (J : ℝ) ^ (5 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right h3_52 (by positivity)
        rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv]
        dsimp [lam2]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hc]
      have hhi : (3 / 4 : ℝ) * c * x ^ (-(5 / 2 : ℝ)) ≤ 18 * lam2 := by
        have hx_p : (J : ℝ) ^ (5 / 2 : ℝ) ≤ x ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow hJ_pos.le hx_ge (by norm_num)
        rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv]
        have heq : 18 * lam2 = (3 / 4 : ℝ) * c / (J : ℝ) ^ (5 / 2 : ℝ) := by
          dsimp [lam2]; ring
        rw [heq]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hx_p
      exact ⟨hlo, hhi⟩)

private lemma sawtooth_block_sq_mid_exp (n J N h : ℕ) (hn : 2 ^ 42 ≤ n) (hJ1 : 1 ≤ J) (hNJ : N ≤ J)
    (hJ_hi : (J : ℝ) ≤ (n : ℝ) ^ (4 / 7 : ℝ)) (hh1 : 1 ≤ h)
    (hh_leT : (h : ℝ) ≤ (J : ℝ) ^ (5 / 7 : ℝ) * (n : ℝ) ^ (-(2 / 7 : ℝ))) :
    ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖ ≤
      120 * (n : ℝ) ^ (10 / 21 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hNJ_r : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast hNJ
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
  let T : ℝ := (J : ℝ) ^ (5 / 7 : ℝ) * (n : ℝ) ^ (-(2 / 7 : ℝ))
  let c : ℝ := (h : ℝ) * (n : ℝ) ^ 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let lam3 : ℝ := 24 * c / (243 * (J : ℝ) ^ 5)
  have hlam3_pos : 0 < lam3 := by dsimp [lam3]; positivity
  have hJn_pow : (J : ℝ) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ) ≤ (n : ℝ) ^ (10 / 21 : ℝ) := by
    calc (J : ℝ) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ)
        ≤ ((n : ℝ) ^ (4 / 7 : ℝ)) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hJ_pos.le hJ_hi (by norm_num)) (by positivity)
      _ = (n : ℝ) ^ (22 / 49 : ℝ) := by rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ (10 / 21 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have hrewrite : ∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)) =
      ∑ j ∈ Finset.range N, e (c / ((J + 1 + j : ℕ) : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [c]; congr 1; ring
  rw [hrewrite]
  have hvdc := vdc_sq_third_bound c hc_pos J N hJ1 hNJ
  have hlam3_le : lam3 ≤ T * (n : ℝ) ^ 2 / (J : ℝ) ^ 5 := by
    dsimp [lam3, c]
    have h1 : 24 * ((h : ℝ) * (n : ℝ) ^ 2) / (243 * (J : ℝ) ^ 5) ≤
        ((h : ℝ) * (n : ℝ) ^ 2) / (J : ℝ) ^ 5 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hh_pos (pow_pos hn_pos 2), pow_pos hJ_pos 5]
    exact h1.trans (by gcongr)
  have hlam3_ge : (1 / 16 : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 5) ≤ lam3 := by
    dsimp [lam3, c]
    have h1 : 1 * (n : ℝ) ^ 2 ≤ (h : ℝ) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hh_ge1 (by positivity)
    have h2 : (1 / 16 : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 5) =
        24 * (1 * (n : ℝ) ^ 2) / (384 * (J : ℝ) ^ 5) := by ring
    rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hn_pos 2, pow_pos hJ_pos 5]
  have hsq243 : Real.sqrt 243 ≤ 16 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have ht1 : 6 * Real.sqrt 243 * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) ≤ 96 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have hpow1 : lam3 ^ (1 / 6 : ℝ) ≤ (T * (n : ℝ) ^ 2 / (J : ℝ) ^ 5) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow hlam3_pos.le hlam3_le (by norm_num)
    have hsimp1 : (J : ℝ) * (T * (n : ℝ) ^ 2 / (J : ℝ) ^ 5) ^ (1 / 6 : ℝ) =
        (J : ℝ) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ) := by
      dsimp [T]
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by positivity),
        ← Real.rpow_mul hJ_pos.le, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (J : ℝ) 5, ← Real.rpow_mul hJ_pos.le,
        ← Real.rpow_neg hJ_pos.le]
      push_cast
      have hcomb : (J : ℝ) * ((J : ℝ) ^ ((5 / 7 : ℝ) * (1 / 6 : ℝ)) *
          (n : ℝ) ^ (-(2 / 7 : ℝ) * (1 / 6 : ℝ)) * (n : ℝ) ^ ((2 : ℝ) * (1 / 6 : ℝ)) *
          (J : ℝ) ^ (-((5 : ℝ) * (1 / 6 : ℝ)))) =
          ((J : ℝ) ^ (1 : ℝ) * (J : ℝ) ^ ((5 / 7 : ℝ) * (1 / 6 : ℝ)) * (J : ℝ) ^ (-((5 : ℝ) * (1 / 6 : ℝ)))) *
          ((n : ℝ) ^ (-(2 / 7 : ℝ) * (1 / 6 : ℝ)) * (n : ℝ) ^ ((2 : ℝ) * (1 / 6 : ℝ))) := by
        rw [Real.rpow_one]; ring
      rw [hcomb, ← Real.rpow_add hJ_pos, ← Real.rpow_add hJ_pos, ← Real.rpow_add hn_pos]
      norm_num
    calc 6 * Real.sqrt 243 * (N : ℝ) * lam3 ^ (1 / 6 : ℝ)
        ≤ 6 * 16 * (J : ℝ) * (T * (n : ℝ) ^ 2 / (J : ℝ) ^ 5) ^ (1 / 6 : ℝ) := by
          have : 6 * Real.sqrt 243 * (N : ℝ) ≤ 6 * 16 * (J : ℝ) := by nlinarith
          exact mul_le_mul this hpow1 (by positivity) (by positivity)
      _ = 96 * ((J : ℝ) * (T * (n : ℝ) ^ 2 / (J : ℝ) ^ 5) ^ (1 / 6 : ℝ)) := by ring
      _ = 96 * ((J : ℝ) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ)) := by rw [hsimp1]
      _ ≤ 96 * (n : ℝ) ^ (10 / 21 : ℝ) := by linarith
  have ht2 : 12 * Real.sqrt (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) ≤ 24 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have hpow2 : lam3 ^ (-(1 / 6 : ℝ)) ≤ ((1 / 16 : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 5)) ^ (-(1 / 6 : ℝ)) := by
      rw [Real.rpow_neg hlam3_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hlam3_ge (by norm_num))
    have h16 : (1 / 16 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 2 := by
      rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
      calc (16 : ℝ) ^ (1 / 6 : ℝ) ≤ (64 : ℝ) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by norm_num
        _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hsimp2 : Real.sqrt (J : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 5) ^ (-(1 / 6 : ℝ)) =
        (J : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv ((n : ℝ) ^ 2), Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (J : ℝ) 5, ← Real.rpow_mul hJ_pos.le, ← Real.rpow_neg hJ_pos.le]
      push_cast
      have hcomb : (J : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ ((2 : ℝ) * -(1 / 6 : ℝ)) *
          (J : ℝ) ^ (-((5 : ℝ) * -(1 / 6 : ℝ)))) =
          ((J : ℝ) ^ (1 / 2 : ℝ) * (J : ℝ) ^ (-((5 : ℝ) * -(1 / 6 : ℝ)))) *
          (n : ℝ) ^ ((2 : ℝ) * -(1 / 6 : ℝ)) := by ring
      rw [hcomb, ← Real.rpow_add hJ_pos]; norm_num
    have hpow_le : (J : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (10 / 21 : ℝ) := by
      calc (J : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))
          ≤ ((n : ℝ) ^ (4 / 7 : ℝ)) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hJ_pos.le hJ_hi (by norm_num)) (by positivity)
        _ = (n : ℝ) ^ (3 / 7 : ℝ) := by rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
        _ ≤ (n : ℝ) ^ (10 / 21 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have hsqN : Real.sqrt (N : ℝ) ≤ Real.sqrt (J : ℝ) := Real.sqrt_le_sqrt hNJ_r
    calc 12 * Real.sqrt (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ))
        ≤ 12 * Real.sqrt (J : ℝ) * ((1 / 16 : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 5)) ^ (-(1 / 6 : ℝ)) :=
          mul_le_mul (by linarith) hpow2 (by positivity) (by positivity)
      _ = 12 * (1 / 16 : ℝ) ^ (-(1 / 6 : ℝ)) *
          (Real.sqrt (J : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 5) ^ (-(1 / 6 : ℝ))) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
      _ ≤ 12 * 2 * ((J : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by
          rw [hsimp2]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 24 * (n : ℝ) ^ (10 / 21 : ℝ) := by linarith
  dsimp only at hvdc
  change ‖∑ j ∈ Finset.range N, e (c / ((J + 1 + j : ℕ) : ℝ) ^ 2)‖ ≤
    6 * Real.sqrt 243 * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) +
    12 * Real.sqrt (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) at hvdc
  linarith

private lemma sawtooth_block_sq_mid (n J N : ℕ) (hn : 2 ^ 42 ≤ n) (hJ1 : 1 ≤ J) (hNJ : N ≤ J)
    (hJ_lo : (n : ℝ) ^ (4 / 9 : ℝ) < (J : ℝ)) (hJ_hi : (J : ℝ) ≤ (n : ℝ) ^ (4 / 7 : ℝ)) :
    |∑ j ∈ Finset.range N, psi ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)| ≤
      1000000 * (Real.log (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_ge242 : ((2 : ℝ) ^ (42 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hNJ_r : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast hNJ
  let T : ℝ := (J : ℝ) ^ (5 / 7 : ℝ) * (n : ℝ) ^ (-(2 / 7 : ℝ))
  have hT_ge2 : 2 ≤ T := by
    have h1 : (n : ℝ) ^ (20 / 63 : ℝ) ≤ (J : ℝ) ^ (5 / 7 : ℝ) := by
      calc (n : ℝ) ^ (20 / 63 : ℝ)
          = ((n : ℝ) ^ (4 / 9 : ℝ)) ^ (5 / 7 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (J : ℝ) ^ (5 / 7 : ℝ) := Real.rpow_le_rpow (by positivity) hJ_lo.le (by norm_num)
    have h2 : (n : ℝ) ^ (2 / 63 : ℝ) ≤ T := by
      calc (n : ℝ) ^ (2 / 63 : ℝ)
          = (n : ℝ) ^ (20 / 63 : ℝ) * (n : ℝ) ^ (-(2 / 7 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ (J : ℝ) ^ (5 / 7 : ℝ) * (n : ℝ) ^ (-(2 / 7 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (2 : ℝ) ≤ (n : ℝ) ^ (2 / 63 : ℝ) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (42 : ℕ)) ^ (2 / 63 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ (2 / 63 : ℝ) := Real.rpow_le_rpow (by positivity) hn_ge242 (by norm_num)
    linarith
  have hT_le : T ≤ (n : ℝ) ^ 2 := by
    have h1 : (J : ℝ) ^ (5 / 7 : ℝ) ≤ (n : ℝ) ^ (20 / 49 : ℝ) := by
      calc (J : ℝ) ^ (5 / 7 : ℝ)
          ≤ ((n : ℝ) ^ (4 / 7 : ℝ)) ^ (5 / 7 : ℝ) := Real.rpow_le_rpow hJ_pos.le hJ_hi (by norm_num)
        _ = (n : ℝ) ^ (20 / 49 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
    have h2 : (n : ℝ) ^ (-(2 / 7 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hn_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn_ge1 (by norm_num))
    have h3 : (n : ℝ) ^ (20 / 49 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    rw [Real.rpow_two] at h3
    calc T = (J : ℝ) ^ (5 / 7 : ℝ) * (n : ℝ) ^ (-(2 / 7 : ℝ)) := rfl
      _ ≤ (n : ℝ) ^ (20 / 49 : ℝ) * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ (n : ℝ) ^ 2 := by linarith
  obtain ⟨L, hL1, hH_le, hH_gt, hL_log⟩ := exists_pow2_between hT_ge2
  let H : ℕ := 2 ^ L
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by dsimp [H]; positivity)
  have hL_bd : ((L + 1 : ℕ) : ℝ) ≤ 4 * (Real.log (n : ℝ) + 1) := by
    have h1 : Real.log T ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) hT_le
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have het := erdos_turan_sawtooth (Finset.range N)
    (fun j => (n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2) hL1
  simp only [Finset.card_range] at het
  have hJn_pow : (J : ℝ) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ) ≤ (n : ℝ) ^ (10 / 21 : ℝ) := by
    calc (J : ℝ) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ)
        ≤ ((n : ℝ) ^ (4 / 7 : ℝ)) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hJ_pos.le hJ_hi (by norm_num)) (by positivity)
      _ = (n : ℝ) ^ (22 / 49 : ℝ) := by rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ (10 / 21 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have hexp_bd : ∀ h ∈ Finset.Ico 1 H,
      ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖ ≤
        120 * (n : ℝ) ^ (10 / 21 : ℝ) := fun h hh =>
    sawtooth_block_sq_mid_exp n J N h hn hJ1 hNJ hJ_hi (Finset.mem_Ico.mp hh).1
      ((show (h : ℝ) ≤ (H : ℝ) by exact_mod_cast (Finset.mem_Ico.mp hh).2.le).trans hH_le)
  have hterm0 : (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (N : ℝ) ≤
      48 * (Real.log (n : ℝ) + 1) * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have hJT : (J : ℝ) / T = (J : ℝ) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ) := by
      dsimp [T]
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hJ_pos.le, ← Real.rpow_neg hn_pos.le,
        neg_neg, ← mul_assoc]
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (J : ℝ)]
      rw [← Real.rpow_add hJ_pos]; norm_num
    have hNH : (N : ℝ) / (H : ℝ) ≤ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have h1 : (N : ℝ) / (H : ℝ) ≤ (J : ℝ) / (T / 2) :=
        div_le_div₀ hJ_pos.le hNJ_r (by linarith) hH_gt.le
      have h2 : (J : ℝ) / (T / 2) = 2 * ((J : ℝ) / T) := by ring
      linarith
    calc (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (N : ℝ)
        = 6 * ((L + 1 : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ)) := by ring
      _ ≤ 6 * (4 * (Real.log (n : ℝ) + 1)) * (2 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
          mul_le_mul (by linarith) hNH (by positivity) (by positivity)
      _ = 48 * (Real.log (n : ℝ) + 1) * (n : ℝ) ^ (10 / 21 : ℝ) := by ring
  have hterm_sum : 13 * ((L + 1 : ℕ) : ℝ) *
      ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) *
        ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖ ≤
      24960 * (Real.log (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have h1 : ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) *
          ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖ ≤
        (L : ℝ) * (120 * (n : ℝ) ^ (10 / 21 : ℝ)) := by
      calc ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) *
            ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖
          ≤ ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) * (120 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
            Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hexp_bd h hh) (by positivity)
        _ = (∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ))) * (120 * (n : ℝ) ^ (10 / 21 : ℝ)) := by
            rw [Finset.sum_mul]
        _ ≤ (L : ℝ) * (120 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
            mul_le_mul_of_nonneg_right (sum_inv_Ico_pow2_le L) (by positivity)
    have hL_le : (L : ℝ) ≤ 4 * (Real.log (n : ℝ) + 1) := by
      have : (L : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    calc 13 * ((L + 1 : ℕ) : ℝ) *
          ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) *
            ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖
        ≤ 13 * (4 * (Real.log (n : ℝ) + 1)) * (4 * (Real.log (n : ℝ) + 1) * (120 * (n : ℝ) ^ (10 / 21 : ℝ))) :=
          mul_le_mul (by linarith)
            (h1.trans (mul_le_mul_of_nonneg_right hL_le (by positivity)))
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 24960 * (Real.log (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by ring
  have hlog_sq : Real.log (n : ℝ) + 1 ≤ (Real.log (n : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith [het, hterm0, hterm_sum, show 0 ≤ (n : ℝ) ^ (10 / 21 : ℝ) by positivity]

private lemma sawtooth_block_sq_large (n J N : ℕ) (hn : 2 ^ 42 ≤ n) (hJ1 : 1 ≤ J) (hNJ : N ≤ J)
    (hJ_lo : (n : ℝ) ^ (4 / 7 : ℝ) < (J : ℝ)) (hJ_hi : (J : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ)) :
    |∑ j ∈ Finset.range N, psi ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)| ≤
      1000000 * (Real.log (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_ge242 : ((2 : ℝ) ^ (42 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hNJ_r : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast hNJ
  let T : ℝ := (J : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))
  have hT_ge2 : 2 ≤ T := by
    have h1 : (n : ℝ) ^ (16 / 21 : ℝ) ≤ (J : ℝ) ^ (4 / 3 : ℝ) := by
      calc (n : ℝ) ^ (16 / 21 : ℝ)
          = ((n : ℝ) ^ (4 / 7 : ℝ)) ^ (4 / 3 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (J : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hJ_lo.le (by norm_num)
    have h2 : (n : ℝ) ^ (2 / 21 : ℝ) ≤ T := by
      calc (n : ℝ) ^ (2 / 21 : ℝ)
          = (n : ℝ) ^ (16 / 21 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ (J : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (2 : ℝ) ≤ (n : ℝ) ^ (2 / 21 : ℝ) := by
      calc (2 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
        _ = ((2 : ℝ) ^ (42 : ℕ)) ^ (2 / 21 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ (2 / 21 : ℝ) := Real.rpow_le_rpow (by positivity) hn_ge242 (by norm_num)
    linarith
  have hT_le : T ≤ (n : ℝ) ^ 2 := by
    have h1 : (J : ℝ) ^ (4 / 3 : ℝ) ≤ (n : ℝ) ^ (8 / 9 : ℝ) := by
      calc (J : ℝ) ^ (4 / 3 : ℝ)
          ≤ ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow hJ_pos.le hJ_hi (by norm_num)
        _ = (n : ℝ) ^ (8 / 9 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
    have h2 : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hn_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn_ge1 (by norm_num))
    have h3 : (n : ℝ) ^ (8 / 9 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    rw [Real.rpow_two] at h3
    calc T = (J : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := rfl
      _ ≤ (n : ℝ) ^ (8 / 9 : ℝ) * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ (n : ℝ) ^ 2 := by linarith
  obtain ⟨L, hL1, hH_le, hH_gt, hL_log⟩ := exists_pow2_between hT_ge2
  let H : ℕ := 2 ^ L
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by dsimp [H]; positivity)
  have hL_bd : ((L + 1 : ℕ) : ℝ) ≤ 4 * (Real.log (n : ℝ) + 1) := by
    have h1 : Real.log T ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) hT_le
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have het := erdos_turan_sawtooth (Finset.range N)
    (fun j => (n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2) hL1
  simp only [Finset.card_range] at het
  have hmain_pow : (n : ℝ) ^ (2 / 3 : ℝ) * (J : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (10 / 21 : ℝ) := by
    have h1 : (J : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ((n : ℝ) ^ (4 / 7 : ℝ)) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.rpow_neg hJ_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hJ_lo.le (by norm_num))
    calc (n : ℝ) ^ (2 / 3 : ℝ) * (J : ℝ) ^ (-(1 / 3 : ℝ))
        ≤ (n : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (4 / 7 : ℝ)) ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (n : ℝ) ^ (10 / 21 : ℝ) := by rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
  have hexp_bd : ∀ h ∈ Finset.Ico 1 H,
      ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖ ≤
        530 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
    have hhH : h < H := (Finset.mem_Ico.mp hh).2
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    have hh_leT : (h : ℝ) ≤ T := (show (h : ℝ) ≤ (H : ℝ) by exact_mod_cast hhH.le).trans hH_le
    let c : ℝ := (h : ℝ) * (n : ℝ) ^ 2
    have hc_pos : 0 < c := by dsimp [c]; positivity
    let lam2 : ℝ := 6 * c / (81 * (J : ℝ) ^ 4)
    have hrewrite : ∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)) =
        ∑ j ∈ Finset.range N, e (c / ((J + 1 + j : ℕ) : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [c]; congr 1; ring
    rw [hrewrite]
    have hvdc := vdc_sq_second_bound c hc_pos J N hJ1 hNJ
    have hlam2_le : lam2 ≤ T * (n : ℝ) ^ 2 / (J : ℝ) ^ 4 := by
      dsimp [lam2, c]
      have h1 : 6 * ((h : ℝ) * (n : ℝ) ^ 2) / (81 * (J : ℝ) ^ 4) ≤
          ((h : ℝ) * (n : ℝ) ^ 2) / (J : ℝ) ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hh_pos (pow_pos hn_pos 2), pow_pos hJ_pos 4]
      exact h1.trans (by gcongr)
    have hlam2_ge : (1 / 16 : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 4) ≤ lam2 := by
      dsimp [lam2, c]
      have h1 : 1 * (n : ℝ) ^ 2 ≤ (h : ℝ) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hh_ge1 (by positivity)
      have h2 : (1 / 16 : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 4) =
          6 * (1 * (n : ℝ) ^ 2) / (96 * (J : ℝ) ^ 4) := by ring
      rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hn_pos 2, pow_pos hJ_pos 4]
    have ht1 : 6 * 81 * (N : ℝ) * Real.sqrt lam2 ≤ 486 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have hsq1 : Real.sqrt lam2 ≤ Real.sqrt T * (n : ℝ) / (J : ℝ) ^ 2 := by
        calc Real.sqrt lam2 ≤ Real.sqrt (T * (n : ℝ) ^ 2 / (J : ℝ) ^ 4) := Real.sqrt_le_sqrt hlam2_le
          _ = Real.sqrt T * (n : ℝ) / (J : ℝ) ^ 2 := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by linarith),
                Real.sqrt_sq hn_pos.le, show (J : ℝ) ^ 4 = ((J : ℝ) ^ 2) ^ 2 by ring,
                Real.sqrt_sq (by positivity)]
      have hsimp1 : (J : ℝ) * (Real.sqrt T * (n : ℝ) / (J : ℝ) ^ 2) =
          (n : ℝ) ^ (2 / 3 : ℝ) * (J : ℝ) ^ (-(1 / 3 : ℝ)) := by
        dsimp [T]
        rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hJ_pos.le, ← Real.rpow_mul hn_pos.le]
        have h1 : (J : ℝ) * ((J : ℝ) ^ ((4 / 3 : ℝ) * (1 / 2 : ℝ)) *
            (n : ℝ) ^ (-(2 / 3 : ℝ) * (1 / 2 : ℝ)) * (n : ℝ) / (J : ℝ) ^ 2) =
            ((n : ℝ) ^ (-(2 / 3 : ℝ) * (1 / 2 : ℝ)) * (n : ℝ) ^ (1 : ℝ)) *
            ((J : ℝ) ^ ((4 / 3 : ℝ) * (1 / 2 : ℝ)) * (J : ℝ) ^ (-(1 : ℝ))) := by
          rw [Real.rpow_one, Real.rpow_neg hJ_pos.le, Real.rpow_one]
          field_simp [hJ_pos.ne']
        rw [h1, ← Real.rpow_add hn_pos, ← Real.rpow_add hJ_pos]; norm_num
      calc 6 * 81 * (N : ℝ) * Real.sqrt lam2
          ≤ 486 * (J : ℝ) * (Real.sqrt T * (n : ℝ) / (J : ℝ) ^ 2) :=
            mul_le_mul (by linarith) hsq1 (Real.sqrt_nonneg _) (by positivity)
        _ = 486 * ((J : ℝ) * (Real.sqrt T * (n : ℝ) / (J : ℝ) ^ 2)) := by ring
        _ = 486 * ((n : ℝ) ^ (2 / 3 : ℝ) * (J : ℝ) ^ (-(1 / 3 : ℝ))) := by rw [hsimp1]
        _ ≤ 486 * (n : ℝ) ^ (10 / 21 : ℝ) := by linarith
    have ht2 : 11 / Real.sqrt lam2 ≤ 44 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have hsq2 : (n : ℝ) / (4 * (J : ℝ) ^ 2) ≤ Real.sqrt lam2 := by
        calc (n : ℝ) / (4 * (J : ℝ) ^ 2)
            = Real.sqrt ((1 / 16 : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 4)) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2),
                Real.sqrt_sq hn_pos.le, show (J : ℝ) ^ 4 = ((J : ℝ) ^ 2) ^ 2 by ring,
                Real.sqrt_sq (by positivity),
                show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              ring
          _ ≤ Real.sqrt lam2 := Real.sqrt_le_sqrt hlam2_ge
      have hinv : 11 / Real.sqrt lam2 ≤ 44 * ((J : ℝ) ^ 2 / (n : ℝ)) := by
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 11) (by positivity) hsq2
        have h2 : 11 / ((n : ℝ) / (4 * (J : ℝ) ^ 2)) = 44 * ((J : ℝ) ^ 2 / (n : ℝ)) := by
          field_simp [hn_pos.ne', hJ_pos.ne']; ring
        linarith
      have hJ2n : (J : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (10 / 21 : ℝ) := by
        calc (J : ℝ) ^ 2 / (n : ℝ)
            ≤ ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 / (n : ℝ) := by gcongr
          _ = (n : ℝ) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
                div_eq_mul_inv]
              conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ), ← Real.rpow_neg hn_pos.le]
              rw [← Real.rpow_add hn_pos]; norm_num
          _ ≤ (n : ℝ) ^ (10 / 21 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      linarith
    dsimp only at hvdc
    change ‖∑ j ∈ Finset.range N, e (c / ((J + 1 + j : ℕ) : ℝ) ^ 2)‖ ≤
      6 * 81 * (N : ℝ) * Real.sqrt lam2 + 11 / Real.sqrt lam2 at hvdc
    linarith
  have hterm0 : (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (N : ℝ) ≤
      48 * (Real.log (n : ℝ) + 1) * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have hJT : (J : ℝ) / T = (n : ℝ) ^ (2 / 3 : ℝ) * (J : ℝ) ^ (-(1 / 3 : ℝ)) := by
      dsimp [T]
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hJ_pos.le, ← Real.rpow_neg hn_pos.le,
        neg_neg, ← mul_assoc]
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (J : ℝ)]
      rw [← Real.rpow_add hJ_pos]; norm_num; ring
    have hNH : (N : ℝ) / (H : ℝ) ≤ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have h1 : (N : ℝ) / (H : ℝ) ≤ (J : ℝ) / (T / 2) :=
        div_le_div₀ hJ_pos.le hNJ_r (by linarith) hH_gt.le
      have h2 : (J : ℝ) / (T / 2) = 2 * ((J : ℝ) / T) := by ring
      linarith [hmain_pow]
    calc (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (N : ℝ)
        = 6 * ((L + 1 : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ)) := by ring
      _ ≤ 6 * (4 * (Real.log (n : ℝ) + 1)) * (2 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
          mul_le_mul (by linarith) hNH (by positivity) (by positivity)
      _ = 48 * (Real.log (n : ℝ) + 1) * (n : ℝ) ^ (10 / 21 : ℝ) := by ring
  have hterm_sum : 13 * ((L + 1 : ℕ) : ℝ) *
      ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) *
        ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖ ≤
      110240 * (Real.log (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have h1 : ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) *
          ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖ ≤
        (L : ℝ) * (530 * (n : ℝ) ^ (10 / 21 : ℝ)) := by
      calc ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) *
            ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖
          ≤ ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) * (530 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
            Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hexp_bd h hh) (by positivity)
        _ = (∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ))) * (530 * (n : ℝ) ^ (10 / 21 : ℝ)) := by
            rw [Finset.sum_mul]
        _ ≤ (L : ℝ) * (530 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
            mul_le_mul_of_nonneg_right (sum_inv_Ico_pow2_le L) (by positivity)
    have hL_le : (L : ℝ) ≤ 4 * (Real.log (n : ℝ) + 1) := by
      have : (L : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    calc 13 * ((L + 1 : ℕ) : ℝ) *
          ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) *
            ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖
        ≤ 13 * (4 * (Real.log (n : ℝ) + 1)) * (4 * (Real.log (n : ℝ) + 1) * (530 * (n : ℝ) ^ (10 / 21 : ℝ))) :=
          mul_le_mul (by linarith)
            (h1.trans (mul_le_mul_of_nonneg_right hL_le (by positivity)))
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 110240 * (Real.log (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by ring
  have hlog_sq : Real.log (n : ℝ) + 1 ≤ (Real.log (n : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith [het, hterm0, hterm_sum, show 0 ≤ (n : ℝ) ^ (10 / 21 : ℝ) by positivity]

private lemma sawtooth_block_sq (n K J : ℕ) (hn : 2 ^ 42 ≤ n) (hJ1 : 1 ≤ J) (hJK : J < K)
    (hK_le : (K : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ)) :
    |∑ k ∈ Finset.Ioc J (min (2 * J) K), psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)| ≤
      1000000 * (Real.log (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hJ_leK : (J : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
    (show (J : ℝ) ≤ (K : ℝ) by exact_mod_cast hJK.le).trans hK_le
  let N : ℕ := min (2 * J) K - J
  have hNJ : N ≤ J := by dsimp [N]; omega
  rw [sum_Ioc_eq_sum_range (fun k => psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)) J K]
  by_cases hJ_small : (J : ℝ) ≤ (n : ℝ) ^ (4 / 9 : ℝ)
  · have htriv : |∑ j ∈ Finset.range N, psi ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)| ≤ (N : ℝ) := by
      calc |∑ j ∈ Finset.range N, psi ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)|
          ≤ ∑ j ∈ Finset.range N, |psi ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h0 := Int.fract_nonneg ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)
            have h1 := Int.fract_lt_one ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)
            dsimp [psi]; rw [abs_le]; constructor <;> linarith
        _ = (N : ℝ) := by simp
    have hNJ_r : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast hNJ
    have hpow : (n : ℝ) ^ (4 / 9 : ℝ) ≤ (n : ℝ) ^ (10 / 21 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have hlog1 : (1 : ℝ) ≤ (Real.log (n : ℝ) + 1) ^ 2 := by nlinarith
    have hpow_nn : 0 ≤ (n : ℝ) ^ (10 / 21 : ℝ) := by positivity
    nlinarith
  · push Not at hJ_small
    by_cases hJ_mid : (J : ℝ) ≤ (n : ℝ) ^ (4 / 7 : ℝ)
    · exact sawtooth_block_sq_mid n J N hn hJ1 hNJ hJ_small hJ_mid
    · push Not at hJ_mid
      exact sawtooth_block_sq_large n J N hn hJ1 hNJ hJ_mid hJ_leK

private lemma sawtooth_block_sqrt_large (n J N : ℕ) (hn : 2 ^ 42 ≤ n) (hJ1 : 1 ≤ J) (hNJ : N ≤ J)
    (hJ_lo : (n : ℝ) ^ (3 / 7 : ℝ) < (J : ℝ)) (hJ_hi : (J : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ)) :
    |∑ j ∈ Finset.range N, psi ((n : ℝ) / Real.sqrt ((J + 1 + j : ℕ) : ℝ))| ≤
      1000000 * (Real.log (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_ge242 : ((2 : ℝ) ^ (42 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hNJ_r : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast hNJ
  let T : ℝ := (J : ℝ) ^ (5 / 6 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))
  have hT_ge2 : 2 ≤ T := by
    have h1 : (n : ℝ) ^ (15 / 42 : ℝ) ≤ (J : ℝ) ^ (5 / 6 : ℝ) := by
      calc (n : ℝ) ^ (15 / 42 : ℝ)
          = ((n : ℝ) ^ (3 / 7 : ℝ)) ^ (5 / 6 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (J : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) hJ_lo.le (by norm_num)
    have h2 : (n : ℝ) ^ (1 / 42 : ℝ) ≤ T := by
      calc (n : ℝ) ^ (1 / 42 : ℝ)
          = (n : ℝ) ^ (15 / 42 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ (J : ℝ) ^ (5 / 6 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 42 : ℝ) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (42 : ℕ)) ^ (1 / 42 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 42 : ℝ) := Real.rpow_le_rpow (by positivity) hn_ge242 (by norm_num)
    linarith
  have hT_le : T ≤ (n : ℝ) ^ 2 := by
    have hJ_len : (J : ℝ) ≤ (n : ℝ) := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        calc (4 : ℝ) ≤ (2 : ℝ) ^ (14 : ℝ) := by norm_num
          _ = ((2 : ℝ) ^ (42 : ℕ)) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hn_ge242 (by norm_num)
      calc (J : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := hJ_hi
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by gcongr
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have h1 : (J : ℝ) ^ (5 / 6 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      (Real.rpow_le_rpow hJ_pos.le hJ_len (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
    rw [Real.rpow_two] at h1
    have h2 : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hn_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn_ge1 (by norm_num))
    calc T = (J : ℝ) ^ (5 / 6 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := rfl
      _ ≤ (n : ℝ) ^ 2 * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (n : ℝ) ^ 2 := mul_one _
  obtain ⟨L, hL1, hH_le, hH_gt, hL_log⟩ := exists_pow2_between hT_ge2
  let H : ℕ := 2 ^ L
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by dsimp [H]; positivity)
  have hL_bd : ((L + 1 : ℕ) : ℝ) ≤ 4 * (Real.log (n : ℝ) + 1) := by
    have h1 : Real.log T ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) hT_le
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have het := erdos_turan_sawtooth (Finset.range N)
    (fun j => (n : ℝ) / Real.sqrt ((J + 1 + j : ℕ) : ℝ)) hL1
  simp only [Finset.card_range] at het
  have hmain_pow : (J : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have h4 : (4 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
      calc (4 : ℝ) ^ (1 / 6 : ℝ) ≤ (64 : ℝ) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by norm_num
        _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (J : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)
        ≤ (4 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hJ_pos.le hJ_hi (by norm_num)) (by positivity)
      _ = (4 : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (4 / 9 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos.le,
            mul_assoc, ← Real.rpow_add hn_pos]; norm_num
      _ ≤ 2 * (n : ℝ) ^ (10 / 21 : ℝ) :=
          mul_le_mul h4 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) (by positivity) (by norm_num)
  have hexp_bd : ∀ h ∈ Finset.Ico 1 H,
      ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) / Real.sqrt ((J + 1 + j : ℕ) : ℝ)))‖ ≤
        660 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
    have hhH : h < H := (Finset.mem_Ico.mp hh).2
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    have hh_leT : (h : ℝ) ≤ T := (show (h : ℝ) ≤ (H : ℝ) by exact_mod_cast hhH.le).trans hH_le
    let c : ℝ := (h : ℝ) * (n : ℝ)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    let lam2 : ℝ := c / (24 * (J : ℝ) ^ (5 / 2 : ℝ))
    have hrewrite : ∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) / Real.sqrt ((J + 1 + j : ℕ) : ℝ))) =
        ∑ j ∈ Finset.range N, e (c / Real.sqrt ((J + 1 + j : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [c]; congr 1; ring
    rw [hrewrite]
    have hvdc := vdc_sqrt_second_bound c hc_pos J N hJ1 hNJ
    have hlam2_le : lam2 ≤ T * (n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ) := by
      dsimp [lam2, c]
      have h1 : (h : ℝ) * (n : ℝ) / (24 * (J : ℝ) ^ (5 / 2 : ℝ)) ≤
          (h : ℝ) * (n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hh_pos hn_pos, Real.rpow_pos_of_pos hJ_pos (5 / 2 : ℝ)]
      exact h1.trans (by gcongr)
    have hlam2_ge : (1 / 25 : ℝ) * ((n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ)) ≤ lam2 := by
      dsimp [lam2, c]
      have h1 : 1 * (n : ℝ) ≤ (h : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hh_ge1 hn_pos.le
      have h2 : (1 / 25 : ℝ) * ((n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ)) =
          (1 * (n : ℝ)) / (25 * (J : ℝ) ^ (5 / 2 : ℝ)) := by ring
      rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hn_pos, Real.rpow_pos_of_pos hJ_pos (5 / 2 : ℝ)]
    have ht1 : 6 * 18 * (N : ℝ) * Real.sqrt lam2 ≤ 216 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have hsq1 : Real.sqrt lam2 ≤ Real.sqrt (T * (n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ)) :=
        Real.sqrt_le_sqrt hlam2_le
      have hsimp1 : (J : ℝ) * Real.sqrt (T * (n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ)) =
          (J : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
        dsimp [T]
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (by positivity),
          ← Real.rpow_mul hJ_pos.le, ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_mul hJ_pos.le, ← Real.rpow_neg hJ_pos.le]
        have h1 : (J : ℝ) * ((J : ℝ) ^ ((5 / 6 : ℝ) * (1 / 2 : ℝ)) *
            (n : ℝ) ^ (-(1 / 3 : ℝ) * (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) *
            (J : ℝ) ^ (-((5 / 2 : ℝ) * (1 / 2 : ℝ)))) =
            ((J : ℝ) ^ (1 : ℝ) * (J : ℝ) ^ ((5 / 6 : ℝ) * (1 / 2 : ℝ)) *
              (J : ℝ) ^ (-((5 / 2 : ℝ) * (1 / 2 : ℝ)))) *
            ((n : ℝ) ^ (-(1 / 3 : ℝ) * (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [Real.rpow_one]; ring
        rw [h1, ← Real.rpow_add hJ_pos, ← Real.rpow_add hJ_pos, ← Real.rpow_add hn_pos]; norm_num
      calc 6 * 18 * (N : ℝ) * Real.sqrt lam2
          ≤ 108 * (J : ℝ) * Real.sqrt (T * (n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ)) :=
            mul_le_mul (by linarith) hsq1 (Real.sqrt_nonneg _) (by positivity)
        _ = 108 * ((J : ℝ) * Real.sqrt (T * (n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ))) := by ring
        _ = 108 * ((J : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by rw [hsimp1]
        _ ≤ 216 * (n : ℝ) ^ (10 / 21 : ℝ) := by linarith [hmain_pow]
    have ht2 : 11 / Real.sqrt lam2 ≤ 440 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have hsq2 : (1 / 5 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) / (J : ℝ) ^ (5 / 4 : ℝ)) ≤ Real.sqrt lam2 := by
        calc (1 / 5 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) / (J : ℝ) ^ (5 / 4 : ℝ))
            = Real.sqrt ((1 / 25 : ℝ) * ((n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ))) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_div hn_pos.le,
                show (1 / 25 : ℝ) = (1 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
                Real.sqrt_eq_rpow (n : ℝ), Real.sqrt_eq_rpow ((J : ℝ) ^ (5 / 2 : ℝ)),
                ← Real.rpow_mul hJ_pos.le]
              norm_num
          _ ≤ Real.sqrt lam2 := Real.sqrt_le_sqrt hlam2_ge
      have hinv : 11 / Real.sqrt lam2 ≤ 55 * ((J : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 11) (by positivity) hsq2
        have h2 : 11 / ((1 / 5 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) / (J : ℝ) ^ (5 / 4 : ℝ))) =
            55 * ((J : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
          have hnp : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          have hJp : (J : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hJ_pos _).ne'
          field_simp [hnp, hJp]; ring
        linarith
      have h4_54 : (4 : ℝ) ^ (5 / 4 : ℝ) ≤ 8 := by
        calc (4 : ℝ) ^ (5 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) ^ (5 / 4 : ℝ) := by norm_num
          _ = (2 : ℝ) ^ (5 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 8 := by norm_num
      have hpow : (J : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 8 * (n : ℝ) ^ (10 / 21 : ℝ) := by
        calc (J : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ (4 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hJ_pos.le hJ_hi (by norm_num)) (by positivity)
          _ = (4 : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos.le,
                mul_assoc, ← Real.rpow_add hn_pos]; norm_num
          _ ≤ 8 * (n : ℝ) ^ (10 / 21 : ℝ) :=
              mul_le_mul h4_54 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
                (by positivity) (by norm_num)
      linarith
    dsimp only at hvdc
    change ‖∑ j ∈ Finset.range N, e (c / Real.sqrt ((J + 1 + j : ℕ) : ℝ))‖ ≤
      6 * 18 * (N : ℝ) * Real.sqrt lam2 + 11 / Real.sqrt lam2 at hvdc
    linarith [show 0 ≤ (n : ℝ) ^ (10 / 21 : ℝ) by positivity]
  have hterm0 : (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (N : ℝ) ≤
      96 * (Real.log (n : ℝ) + 1) * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have hJT : (J : ℝ) / T = (J : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      dsimp [T]
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hJ_pos.le, ← Real.rpow_neg hn_pos.le,
        neg_neg, ← mul_assoc]
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (J : ℝ)]
      rw [← Real.rpow_add hJ_pos]; norm_num
    have hNH : (N : ℝ) / (H : ℝ) ≤ 4 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have h1 : (N : ℝ) / (H : ℝ) ≤ (J : ℝ) / (T / 2) :=
        div_le_div₀ hJ_pos.le hNJ_r (by linarith) hH_gt.le
      have h2 : (J : ℝ) / (T / 2) = 2 * ((J : ℝ) / T) := by ring
      linarith [hmain_pow]
    calc (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (N : ℝ)
        = 6 * ((L + 1 : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ)) := by ring
      _ ≤ 6 * (4 * (Real.log (n : ℝ) + 1)) * (4 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
          mul_le_mul (by linarith) hNH (by positivity) (by positivity)
      _ = 96 * (Real.log (n : ℝ) + 1) * (n : ℝ) ^ (10 / 21 : ℝ) := by ring
  have hterm_sum : 13 * ((L + 1 : ℕ) : ℝ) *
      ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) *
        ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) / Real.sqrt ((J + 1 + j : ℕ) : ℝ)))‖ ≤
      137280 * (Real.log (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have h1 : ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) *
          ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) / Real.sqrt ((J + 1 + j : ℕ) : ℝ)))‖ ≤
        (L : ℝ) * (660 * (n : ℝ) ^ (10 / 21 : ℝ)) := by
      calc ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) *
            ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) / Real.sqrt ((J + 1 + j : ℕ) : ℝ)))‖
          ≤ ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) * (660 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
            Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hexp_bd h hh) (by positivity)
        _ = (∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ))) * (660 * (n : ℝ) ^ (10 / 21 : ℝ)) := by
            rw [Finset.sum_mul]
        _ ≤ (L : ℝ) * (660 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
            mul_le_mul_of_nonneg_right (sum_inv_Ico_pow2_le L) (by positivity)
    have hL_le : (L : ℝ) ≤ 4 * (Real.log (n : ℝ) + 1) := by
      have : (L : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    calc 13 * ((L + 1 : ℕ) : ℝ) *
          ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) *
            ‖∑ j ∈ Finset.range N, e ((h : ℝ) * ((n : ℝ) / Real.sqrt ((J + 1 + j : ℕ) : ℝ)))‖
        ≤ 13 * (4 * (Real.log (n : ℝ) + 1)) * (4 * (Real.log (n : ℝ) + 1) * (660 * (n : ℝ) ^ (10 / 21 : ℝ))) :=
          mul_le_mul (by linarith)
            (h1.trans (mul_le_mul_of_nonneg_right hL_le (by positivity)))
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 137280 * (Real.log (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by ring
  have hlog_sq : Real.log (n : ℝ) + 1 ≤ (Real.log (n : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith [het, hterm0, hterm_sum, show 0 ≤ (n : ℝ) ^ (10 / 21 : ℝ) by positivity]

private lemma sawtooth_block_sqrt (n M J : ℕ) (hn : 2 ^ 42 ≤ n) (hJ1 : 1 ≤ J) (hJM : J < M)
    (hM_le : (M : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ)) :
    |∑ m ∈ Finset.Ioc J (min (2 * J) M), psi ((n : ℝ) / Real.sqrt (m : ℝ))| ≤
      1000000 * (Real.log (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hJ_leM : (J : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) :=
    (show (J : ℝ) ≤ (M : ℝ) by exact_mod_cast hJM.le).trans hM_le
  let N : ℕ := min (2 * J) M - J
  have hNJ : N ≤ J := by dsimp [N]; omega
  rw [sum_Ioc_eq_sum_range (fun m => psi ((n : ℝ) / Real.sqrt (m : ℝ))) J M]
  by_cases hJ_small : (J : ℝ) ≤ (n : ℝ) ^ (3 / 7 : ℝ)
  · have htriv : |∑ j ∈ Finset.range N, psi ((n : ℝ) / Real.sqrt ((J + 1 + j : ℕ) : ℝ))| ≤ (N : ℝ) := by
      calc |∑ j ∈ Finset.range N, psi ((n : ℝ) / Real.sqrt ((J + 1 + j : ℕ) : ℝ))|
          ≤ ∑ j ∈ Finset.range N, |psi ((n : ℝ) / Real.sqrt ((J + 1 + j : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h0 := Int.fract_nonneg ((n : ℝ) / Real.sqrt ((J + 1 + j : ℕ) : ℝ))
            have h1 := Int.fract_lt_one ((n : ℝ) / Real.sqrt ((J + 1 + j : ℕ) : ℝ))
            dsimp [psi]; rw [abs_le]; constructor <;> linarith
        _ = (N : ℝ) := by simp
    have hNJ_r : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast hNJ
    have hpow : (n : ℝ) ^ (3 / 7 : ℝ) ≤ (n : ℝ) ^ (10 / 21 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have hlog1 : (1 : ℝ) ≤ (Real.log (n : ℝ) + 1) ^ 2 := by nlinarith
    have hpow_nn : 0 ≤ (n : ℝ) ^ (10 / 21 : ℝ) := by positivity
    nlinarith
  · push Not at hJ_small
    exact sawtooth_block_sqrt_large n J N hn hJ1 hNJ hJ_small hJ_leM

private lemma final_error_bound (n : ℕ) (hn : 2 ^ 42 ≤ n) :
    |(OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
      (riemannZeta (1 / 2)).re * (n : ℝ)| ≤
      (4000100 * (169 : ℝ) ^ 4) * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_ge242 : ((2 : ℝ) ^ (42 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) < (2 : ℝ) ^ (42 : ℕ) := by norm_num
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  let K : ℕ := ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
  have hn23_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc (2 : ℝ) ≤ (2 : ℝ) ^ (28 : ℝ) := by norm_num
      _ = ((2 : ℝ) ^ (42 : ℕ)) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hn_ge242 (by norm_num)
  have hK1 : 1 ≤ K := Nat.le_floor (by norm_cast; linarith)
  have hK_le : (K : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hK_ge : (n : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ (K : ℝ) := by
    have h1 : (n : ℝ) ^ (2 / 3 : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  have hKn : K ≤ n := by
    have h1 : (K : ℝ) ≤ (n : ℝ) := hK_le.trans (by
      calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _)
    exact_mod_cast h1
  let M : ℕ := n ^ 2 / K ^ 2
  have hM_le : (M : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have h1 : (M : ℝ) * (K : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast Nat.div_mul_le_self (n ^ 2) (K ^ 2)
    have h2 : (n : ℝ) ^ (4 / 3 : ℝ) / 4 ≤ (K : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hK_ge 2
      have heq : ((n : ℝ) ^ (2 / 3 : ℝ) / 2) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) / 4 := by
        rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
      linarith
    have h3 : (M : ℝ) * ((n : ℝ) ^ (4 / 3 : ℝ) / 4) ≤ (n : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)).trans h1
    have h4 : 4 * (n : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (4 / 3 : ℝ) / 4) = (n : ℝ) ^ 2 := by
      have : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) = (n : ℝ) ^ 2 := by
        rw [← Real.rpow_add hn_pos]; norm_num
      linarith
    have h5 : (M : ℝ) * ((n : ℝ) ^ (4 / 3 : ℝ) / 4) ≤ (4 * (n : ℝ) ^ (2 / 3 : ℝ)) * ((n : ℝ) ^ (4 / 3 : ℝ) / 4) := by
      linarith
    exact le_of_mul_le_mul_right h5 (by positivity)
  have hM_len : (M : ℝ) ≤ (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc (4 : ℝ) ≤ (2 : ℝ) ^ (14 : ℝ) := by norm_num
        _ = ((2 : ℝ) ^ (42 : ℕ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hn_ge242 (by norm_num)
    calc (M : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := hM_le
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by gcongr
      _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hmain := main_term_reduction n K hK1 hKn hK_ge (by linarith) (by omega)
  let B : ℝ := 1000000 * (Real.log (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hB_ge1 : 1 ≤ B := by
    dsimp [B]
    have h1 : (1 : ℝ) ≤ (Real.log (n : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (10 / 21 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    nlinarith
  have hpsi_le1 : ∀ x : ℝ, |psi x| ≤ 1 := fun x => by
    have h0 := Int.fract_nonneg x; have h1 := Int.fract_lt_one x
    dsimp [psi]; rw [abs_le]; constructor <;> linarith
  have hlog_nat : ∀ U : ℕ, (U : ℝ) ≤ (n : ℝ) → ((Nat.log 2 U + 2 : ℕ) : ℝ) ≤ 2 * (Real.log (n : ℝ) + 1) := by
    intro U hU
    by_cases hU0 : U = 0
    · subst hU0; simp; linarith
    · have hpow : ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ (n : ℝ) :=
        (show ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ (U : ℝ) by
          exact_mod_cast Nat.pow_log_le_self 2 hU0).trans hU
      have hlog_le : Real.log ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) hpow
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_le
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : (Nat.log 2 U : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 U)]
      push_cast; linarith
  have hS1 : |∑ k ∈ Finset.Icc 1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)| ≤
      2 * (Real.log (n : ℝ) + 1) * B := by
    calc |∑ k ∈ Finset.Icc 1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)|
        ≤ ((Nat.log 2 K + 2 : ℕ) : ℝ) * B :=
          sum_Icc_dyadic_bound _ K B hB_nn ((hpsi_le1 _).trans hB_ge1)
            (fun J hJ1 hJK => sawtooth_block_sq n K J hn hJ1 hJK hK_le)
      _ ≤ 2 * (Real.log (n : ℝ) + 1) * B :=
          mul_le_mul_of_nonneg_right (hlog_nat K (by exact_mod_cast hKn)) hB_nn
  have hS2 : |∑ m ∈ Finset.Icc 1 M, psi ((n : ℝ) / Real.sqrt (m : ℝ))| ≤
      2 * (Real.log (n : ℝ) + 1) * B := by
    calc |∑ m ∈ Finset.Icc 1 M, psi ((n : ℝ) / Real.sqrt (m : ℝ))|
        ≤ ((Nat.log 2 M + 2 : ℕ) : ℝ) * B :=
          sum_Icc_dyadic_bound _ M B hB_nn ((hpsi_le1 _).trans hB_ge1)
            (fun J hJ1 hJM => sawtooth_block_sqrt n M J hn hJ1 hJM hM_le)
      _ ≤ 2 * (Real.log (n : ℝ) + 1) * B :=
          mul_le_mul_of_nonneg_right (hlog_nat M hM_len) hB_nn
  have herr_B : |(OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
      (riemannZeta (1 / 2)).re * (n : ℝ)| ≤
      4000100 * (Real.log (n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have htri : |(OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
        (riemannZeta (1 / 2)).re * (n : ℝ)| ≤
        100 + |∑ k ∈ Finset.Icc 1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)| +
          |∑ m ∈ Finset.Icc 1 M, psi ((n : ℝ) / Real.sqrt (m : ℝ))| := by
      have heq : (OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
          (riemannZeta (1 / 2)).re * (n : ℝ) =
          (((OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
            (riemannZeta (1 / 2)).re * (n : ℝ)) +
            ((∑ k ∈ Finset.Icc 1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)) +
              (∑ m ∈ Finset.Icc 1 M, psi ((n : ℝ) / Real.sqrt (m : ℝ))))) -
          ((∑ k ∈ Finset.Icc 1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)) +
            (∑ m ∈ Finset.Icc 1 M, psi ((n : ℝ) / Real.sqrt (m : ℝ)))) := by ring
      rw [heq]
      have h1 := abs_sub
        (((OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
          (riemannZeta (1 / 2)).re * (n : ℝ)) +
          ((∑ k ∈ Finset.Icc 1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)) +
            (∑ m ∈ Finset.Icc 1 M, psi ((n : ℝ) / Real.sqrt (m : ℝ)))))
        ((∑ k ∈ Finset.Icc 1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)) +
          (∑ m ∈ Finset.Icc 1 M, psi ((n : ℝ) / Real.sqrt (m : ℝ))))
      have h2 := abs_add_le
        (∑ k ∈ Finset.Icc 1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2))
        (∑ m ∈ Finset.Icc 1 M, psi ((n : ℝ) / Real.sqrt (m : ℝ)))
      linarith
    have h1_le : (1 : ℝ) ≤ (Real.log (n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have ha : (1 : ℝ) ≤ (Real.log (n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
      have hb : (1 : ℝ) ≤ (n : ℝ) ^ (10 / 21 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
      nlinarith
    have h4B : 4 * (Real.log (n : ℝ) + 1) * B =
        4000000 * (Real.log (n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (10 / 21 : ℝ) := by dsimp [B]; ring
    linarith
  -- Elementary bound: (log n + 1)^4 ≤ 169^4 * n^(1/42)
  have hlog_pow : (Real.log (n : ℝ) + 1) ^ 4 ≤ (169 : ℝ) ^ 4 * (n : ℝ) ^ (1 / 42 : ℝ) := by
    have h1 : Real.log (n : ℝ) ≤ 168 * (n : ℝ) ^ (1 / 168 : ℝ) := by
      have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 168 : ℝ))
      rw [Real.log_rpow hn_pos] at hle
      linarith
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 168 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    have h3 : Real.log (n : ℝ) + 1 ≤ 169 * (n : ℝ) ^ (1 / 168 : ℝ) := by linarith
    calc (Real.log (n : ℝ) + 1) ^ 4
        ≤ (169 * (n : ℝ) ^ (1 / 168 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) h3 4
      _ = (169 : ℝ) ^ 4 * (n : ℝ) ^ (1 / 42 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 168 : ℝ)) 4, ← Real.rpow_mul hn_pos.le]
          norm_num
  have hfinal_step : (Real.log (n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (10 / 21 : ℝ) ≤
      (169 : ℝ) ^ 4 * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hlogn_pos]
    calc (Real.log (n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (10 / 21 : ℝ) * Real.log (n : ℝ)
        ≤ (Real.log (n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (10 / 21 : ℝ) * (Real.log (n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (Real.log (n : ℝ) + 1) ^ 4 * (n : ℝ) ^ (10 / 21 : ℝ) := by ring
      _ ≤ ((169 : ℝ) ^ 4 * (n : ℝ) ^ (1 / 42 : ℝ)) * (n : ℝ) ^ (10 / 21 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_pow (by positivity)
      _ = (169 : ℝ) ^ 4 * Real.sqrt (n : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; norm_num
  calc |(OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
        (riemannZeta (1 / 2)).re * (n : ℝ)|
      ≤ 4000100 * ((Real.log (n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (10 / 21 : ℝ)) := by linarith
    _ ≤ 4000100 * ((169 : ℝ) ^ 4 * (Real.sqrt (n : ℝ) / Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hfinal_step (by norm_num)
    _ = (4000100 * (169 : ℝ) ^ 4) * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) := by ring

end OMA.OeisA153818

theorem OMA.solution : type_of% @OMA.S_oeis_a153818.main := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4000100 * (169 : ℝ) ^ 4, Filter.eventually_atTop.mpr ⟨2 ^ 42, fun n hn => ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) < (2 : ℝ) ^ (42 : ℕ) := by norm_num
    have h2 : ((2 : ℝ) ^ (42 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hlog_pos.le)]
  exact OMA.OeisA153818.final_error_bound n hn

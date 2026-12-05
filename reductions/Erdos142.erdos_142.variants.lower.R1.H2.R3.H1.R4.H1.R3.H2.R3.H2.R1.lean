import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R3
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
An occupied interval of length ceil(N/F) suffices when F ≥ 3|S|.
Above half density (including the odd-length boundary), an adjacent pair
suffices when N ≤ 2F. After proving these two cases, the remaining sparse and
dense cases require different length ranges. The parameter F is the allowed
exponential loss in length in the target.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R3_H2_R1

open Finset

private theorem occupiedWindow {N : ℕ} {S : Finset ℕ} {F c : ℝ}
    (hN : 0 < N) (hS : S ⊆ Icc 1 N) (hpos : 0 < S.card)
    (hF : 1 ≤ F) (hFN : F ≤ N) (_hc : 0 ≤ c) (hcsmall : c ≤ 1 / 3)
    (hlarge : 3 * (S.card : ℝ) ≤ F) :
    ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
      (∀ j ∈ Icc 1 M, a + d * j ∈ Icc 1 N) ∧
      (N : ℝ) / F ≤ (M : ℝ) ∧
      (1 + c) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
        (((Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  let q := (N : ℝ) / F
  have hq : 0 < q := div_pos hN' hF0
  let M := ⌈q⌉₊
  have hMpos : 0 < M := Nat.ceil_pos.mpr hq
  have hMN : M ≤ N := Nat.ceil_le.mpr (div_le_self hN'.le hF)
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  have hxI := mem_Icc.mp (hS hx)
  let a := min (x - 1) (N - M)
  have haN : a + M ≤ N := by
    have hb : a ≤ N - M := min_le_right _ _
    omega
  have hax : a < x := by
    have hb : a ≤ x - 1 := min_le_left _ _
    omega
  have hxa : x ≤ a + M := by
    rcases le_total (x - 1) (N - M) with h | h
    · dsimp [a]
      rw [min_eq_left h]
      omega
    · dsimp [a]
      rw [min_eq_right h]
      omega
  refine ⟨a, 1, M, by decide, hMpos, ?_, Nat.le_ceil q, ?_⟩
  · intro j hj
    obtain ⟨hjl, hjr⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr (by simp only [one_mul]; omega)
  have hhit : 1 ≤ ((Icc 1 M).filter (fun j => a + 1 * j ∈ S)).card := by
    apply card_pos.mpr
    refine ⟨x - a, mem_filter.mpr ⟨mem_Icc.mpr (by omega), ?_⟩⟩
    simpa only [one_mul, Nat.add_sub_of_le hax.le] using hx
  have hρ : (S.card : ℝ) / N ≤ 1 / 3 := by
    apply (div_le_iff₀ hN').2
    linarith
  have hσ : (S.card : ℝ) / F ≤ 1 / 3 := by
    apply (div_le_iff₀ hF0).2
    linarith
  have hρ0 : 0 ≤ (S.card : ℝ) / N := by positivity
  have hbudget : ((S.card : ℝ) / N) * (M : ℝ) ≤ 2 / 3 := by
    calc
      _ ≤ ((S.card : ℝ) / N) * (q + 1) :=
        mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hq.le).le hρ0
      _ = (S.card : ℝ) / F + (S.card : ℝ) / N := by
        dsimp [q]
        field_simp [hN'.ne', hF0.ne']
      _ ≤ 2 / 3 := by linarith
  have hgain : (1 + c) * (((S.card : ℝ) / N) * (M : ℝ)) ≤ 1 := by
    calc
      _ ≤ (4 / 3 : ℝ) * (2 / 3) :=
        mul_le_mul (by linarith) hbudget (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  rw [mul_assoc]
  exact hgain.trans (by exact_mod_cast hhit)

private theorem adjacent_of_count {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hd : N + 1 < 2 * S.card) : ∃ x ∈ S, x + 1 ∈ S := by
  by_contra! h
  let f (x : ℕ) := (x + 1) / 2
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro x hx y hy he
    dsimp [f] at he
    have hs : x = y ∨ x + 1 = y ∨ y + 1 = x := by omega
    rcases hs with rfl | rfl | rfl
    · rfl
    · exact (h x hx hy).elim
    · exact (h y hy hx).elim
  have hsub : S.image f ⊆ Icc 1 ((N + 1) / 2) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨hl, hu⟩ := mem_Icc.mp (hS hy)
    exact mem_Icc.mpr (by dsimp [f]; omega)
  have he := card_image_of_injOn hinj
  have hcard := card_le_card hsub
  rw [he, Nat.card_Icc] at hcard
  omega

private theorem pairWindow {N : ℕ} {S : Finset ℕ} {F c : ℝ}
    (hN : 0 < N) (hS : S ⊆ Icc 1 N) (h10 : 10 * S.card ≤ 9 * N)
    (hd : N + 1 < 2 * S.card) (hF : 0 < F) (_hc : 0 ≤ c) (hcsmall : c ≤ 1 / 9)
    (hlarge : (N : ℝ) ≤ 2 * F) :
    ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
      (∀ j ∈ Icc 1 M, a + d * j ∈ Icc 1 N) ∧
      (N : ℝ) / F ≤ (M : ℝ) ∧
      (1 + c) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
        (((Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ) := by
  obtain ⟨x, hx, hy⟩ := adjacent_of_count hS hd
  have hxI := mem_Icc.mp (hS hx)
  have hyI := mem_Icc.mp (hS hy)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hρ : (S.card : ℝ) / N ≤ 9 / 10 := by
    apply (div_le_iff₀ hN').2
    have h10' : 10 * (S.card : ℝ) ≤ 9 * (N : ℝ) := by exact_mod_cast h10
    linarith
  have hall (j : ℕ) (hj : j ∈ Icc 1 2) : x - 1 + 1 * j ∈ S := by
    have hj' := mem_Icc.mp hj
    have hj12 : j = 1 ∨ j = 2 := by omega
    rcases hj12 with rfl | rfl
    · rwa [show x - 1 + 1 * 1 = x by omega]
    · rwa [show x - 1 + 1 * 2 = x + 1 by omega]
  refine ⟨x - 1, 1, 2, by decide, by decide, fun j hj => hS (hall j hj), ?_, ?_⟩
  · exact (div_le_iff₀ hF).2 hlarge
  have hfull : (Icc 1 2).filter (fun j => x - 1 + 1 * j ∈ S) = Icc 1 2 :=
    filter_eq_self.mpr hall
  rw [hfull]
  norm_num [Nat.card_Icc]
  have hcρ : (1 + c) * ((S.card : ℝ) / N) ≤ 1 := by
    calc
      _ ≤ (10 / 9 : ℝ) * (9 / 10) := mul_le_mul (by linarith) hρ (by positivity) (by norm_num)
      _ = 1 := by norm_num
  linarith

private theorem monotoneBudget {L a b A B : ℝ}
    (hL : 1 ≤ L) (ha : 0 ≤ a) (haA : a ≤ A) (hbB : b ≤ B) :
    Real.exp (a * L ^ b) ≤ Real.exp (A * L ^ B) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul haA (Real.rpow_le_rpow_of_exponent_le hL hbB) (by positivity)
    (ha.trans haA)

def H1 : Prop :=
  ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → 10 * S.card ≤ 9 * N →
      4 * S.card ≤ 3 * (N + 3) →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      2 * S.card ≤ N + 1 →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) < 3 * (S.card : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

def H2 : Prop :=
  ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → 10 * S.card ≤ 9 * N →
      4 * S.card ≤ 3 * (N + 3) →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      N + 1 < 2 * S.card →
      2 * Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) < (N : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R3.H2 := by
  rintro ⟨As, Bs, cs, hAs, hBs, hcs, hs⟩ ⟨Ad, Bd, cd, hAd, hBd, hcd, hd⟩
  let A := max As Ad
  let B := max Bs Bd
  let c := min (1 / 9 : ℝ) (min cs cd)
  have hA : 1 ≤ A := hAs.trans (le_max_left _ _)
  have hB : 1 ≤ B := hBs.trans (le_max_left _ _)
  have hc : 0 < c := lt_min (by norm_num) (lt_min hcs hcd)
  have hc9 : c ≤ 1 / 9 := min_le_left _ _
  refine ⟨A, B, c, hA, hB, hc, ?_⟩
  intro N S hN hS hfree hpos h10 h4 hFN
  let L := Real.log (4 * (N : ℝ) / (S.card : ℝ))
  let F := Real.exp (A * L ^ B)
  have hn : 0 < N := by omega
  have hnR : (0 : ℝ) < N := by exact_mod_cast hn
  have hsR : (0 : ℝ) < S.card := by exact_mod_cast hpos
  have hcard : S.card ≤ N := (card_le_card hS).trans (by simp)
  have hcardR : (S.card : ℝ) ≤ N := by exact_mod_cast hcard
  have hL : 1 ≤ L := by
    have hx : (4 : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) := by
      exact (le_div_iff₀ hsR).2 (by linarith)
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) 
        (Real.exp_one_lt_three.le.trans ((by norm_num : (3 : ℝ) ≤ 4).trans hx))
  have hFpos : 0 < F := Real.exp_pos _
  have hF1 : 1 ≤ F := Real.one_le_exp (by positivity)
  change F ≤ (N : ℝ) at hFN
  by_cases hsingle : 3 * (S.card : ℝ) ≤ F
  · exact occupiedWindow hn hS hpos hF1 hFN hc.le
      (hc9.trans (by norm_num)) hsingle
  by_cases hsparse : 2 * S.card ≤ N + 1
  · let G := Real.exp (As * L ^ Bs)
    have hGF : G ≤ F :=
      monotoneBudget hL (zero_le_one.trans hAs) (le_max_left _ _) (le_max_left _ _)
    have hc' : c ≤ cs := (min_le_right _ _).trans (min_le_left _ _)
    obtain ⟨a, d, M, hdp, hmp, hloc, hlen, hg⟩ :=
      hs N S hN hS hfree hpos h10 h4 (hGF.trans hFN) hsparse
        (hGF.trans_lt (lt_of_not_ge hsingle))
    refine ⟨a, d, M, hdp, hmp, hloc, ?_, ?_⟩
    · exact (div_le_div_of_nonneg_left hnR.le (Real.exp_pos _) hGF).trans hlen
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add (le_refl (1 : ℝ)) hc') (div_nonneg hsR.le hnR.le)) (Nat.cast_nonneg M)).trans hg
  have hdense : N + 1 < 2 * S.card := lt_of_not_ge hsparse
  by_cases hpair : (N : ℝ) ≤ 2 * F
  · exact pairWindow hn hS h10 hdense hFpos hc.le hc9 hpair
  let G := Real.exp (Ad * L ^ Bd)
  have hGF : G ≤ F :=
    monotoneBudget hL (zero_le_one.trans hAd) (le_max_right _ _) (le_max_right _ _)
  have hc' : c ≤ cd := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨a, d, M, hdp, hmp, hloc, hlen, hg⟩ :=
    hd N S hN hS hfree hpos h10 h4 (hGF.trans hFN) hdense
      ((mul_le_mul_of_nonneg_left hGF (by norm_num)).trans_lt (lt_of_not_ge hpair))
  refine ⟨a, d, M, hdp, hmp, hloc, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_left hnR.le (Real.exp_pos _) hGF).trans hlen
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add (le_refl (1 : ℝ)) hc') (div_nonneg hsR.le hnR.le)) (Nat.cast_nonneg M)).trans hg

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R3_H2_R1

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
A finite 90-point bound transfers to all lengths by consecutive blocks.
At N ≥ 9000, the final incomplete block still leaves the density at most 9/20.
Increasing the coefficient in the permitted length loss forces N into this
range. The remaining density-doubling estimate only needs the sparser sets.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1

open Finset

def H1 : Prop :=
  ∀ T : Finset ℕ, T ⊆ Icc 1 90 →
    (T : Set ℕ).IsAPOfLengthFree 4 → T.card ≤ 40

def H2 : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
    ∀ (N : ℕ) (T : Finset ℕ), 9000 ≤ N → T ⊆ Finset.Icc 1 N →
      (T : Set ℕ).IsAPOfLengthFree 4 → 0 < T.card →
      20 * T.card ≤ 9 * N →
      (∀ x ∈ T, N * ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ T ∧ x + 2 * d ∈ T)).card ≤ 16 * T.card ^ 2) →
      let F := Real.exp (A * Real.log (2 * (N : ℝ) / T.card) ^ B)
      F ≤ N → ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧ (N : ℝ) / F ≤ M ∧
        2 * ((T.card : ℝ) / N) * M ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ T)).card : ℝ)

lemma countBlocks (h90 : H1) (q r : ℕ) :
    ∀ T : Finset ℕ, T ⊆ Icc 1 (90 * q + r) →
      (T : Set ℕ).IsAPOfLengthFree 4 → T.card ≤ 40 * q + r := by
  induction q with
  | zero =>
    intro T hT _
    simp only [mul_zero, zero_add] at hT ⊢
    exact (card_le_card hT).trans (by simp)
  | succ q ih =>
    intro T hT hf
    let M := 90 * q + r
    let L := T.filter (fun x => x ≤ M)
    let R := (Icc 1 90).filter (fun j => M + 1 * j ∈ T)
    have hL : L ⊆ Icc 1 M := by
      intro x hx
      obtain ⟨hxT, hxM⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hT hxT)).1, hxM⟩
    have hfL : (L : Set ℕ).IsAPOfLengthFree 4 := by
      intro X hX
      exact hf X (fun _ hx => (mem_filter.mp (hX hx)).1)
    have hLc := ih L hL hfL
    have hR : R ⊆ Icc 1 90 := filter_subset _ _
    obtain ⟨hfR, hRc⟩ :=
      OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4.isAPFree_pullback
        (M := 90) (a := M) (d := 1) hf (by decide)
    have hR40 : R.card ≤ 40 := h90 R hR hfR
    have htail : ((Icc 1 90).image (fun j => M + 1 * j)) ∩ T =
        T.filter (fun x => ¬ x ≤ M) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxI, hxT⟩ := mem_inter.mp hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hxI
        have hj' := mem_Icc.mp hj
        exact mem_filter.mpr ⟨hxT, by omega⟩
      · intro hx
        obtain ⟨hxT, hxM⟩ := mem_filter.mp hx
        have hxu := (mem_Icc.mp (hT hxT)).2
        have hxu' : x ≤ M + 90 := by dsimp [M]; omega
        apply mem_inter.mpr
        refine ⟨mem_image.mpr ⟨x - M, mem_Icc.mpr (by omega), by omega⟩, hxT⟩
    have hpart := card_filter_add_card_filter_not (s := T) (fun x => x ≤ M)
    rw [← htail, ← hRc] at hpart
    change L.card + R.card = T.card at hpart
    omega

lemma densityBound (h90 : H1) {N : ℕ} {T : Finset ℕ}
    (hN : 9000 ≤ N) (hT : T ⊆ Icc 1 N) (hf : (T : Set ℕ).IsAPOfLengthFree 4) :
    20 * T.card ≤ 9 * N := by
  have hdiv : 90 * (N / 90) + N % 90 = N := Nat.div_add_mod _ _
  have hT' : T ⊆ Icc 1 (90 * (N / 90) + N % 90) := by rwa [hdiv]
  have hcount := countBlocks h90 (N / 90) (N % 90) T hT' hf
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3.H2 := by
  intro h90
  rintro ⟨A₀, B, hA₀, hB, hcore⟩
  let L₂ : ℝ := Real.log 2
  have hL₂ : 0 < L₂ := Real.log_pos (by norm_num)
  have hL₂B : 0 < L₂ ^ B := Real.rpow_pos_of_pos hL₂ _
  let D := Real.log (9000 : ℝ) / L₂ ^ B
  have hD : 0 ≤ D := div_nonneg (Real.log_nonneg (by norm_num)) hL₂B.le
  let A := A₀ + D
  have hA₀A : A₀ ≤ A := by dsimp [A]; linarith
  have hDA : D ≤ A := by dsimp [A]; linarith
  refine ⟨A, B, hA₀.trans hA₀A, hB, ?_⟩
  intro N T hN hT hf hpos _ hlocal
  dsimp only
  intro hFN
  let L := Real.log (2 * (N : ℝ) / (T.card : ℝ))
  let F₀ := Real.exp (A₀ * L ^ B)
  let F := Real.exp (A * L ^ B)
  change F ≤ (N : ℝ) at hFN
  have hNR : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hpos
  have hcard : T.card ≤ N := (card_le_card hT).trans (by simp)
  have hcR : (T.card : ℝ) ≤ N := by exact_mod_cast hcard
  have hL : L₂ ≤ L := Real.log_le_log (by norm_num)
    ((le_div_iff₀ hT0).mpr (by linarith))
  have hdom : L₂ ^ B ≤ L ^ B :=
    Real.rpow_le_rpow hL₂.le hL (zero_le_one.trans hB)
  have hFlarge : (9000 : ℝ) ≤ F := by
    have heq : Real.log (9000 : ℝ) = D * L₂ ^ B :=
      (div_mul_cancel₀ _ hL₂B.ne').symm
    have hexp : Real.log (9000 : ℝ) ≤ A * L ^ B := by
      rw [heq]
      exact mul_le_mul hDA hdom hL₂B.le (hD.trans hDA)
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 9000)] using Real.exp_le_exp.mpr hexp
  have hNbig : 9000 ≤ N := by exact_mod_cast hFlarge.trans hFN
  have hF₀F : F₀ ≤ F := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hA₀A (Real.rpow_nonneg (hL₂.le.trans hL) _))
  obtain ⟨a, d, M, hdp, hmp, hloc, hlen, hgain⟩ :=
    hcore N T hNbig hT hf hpos (densityBound h90 hNbig hT hf) hlocal (hF₀F.trans hFN)
  exact ⟨a, d, M, hdp, hmp, hloc,
    (div_le_div_of_nonneg_left hNR (Real.exp_pos _) hF₀F).trans hlen, hgain⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1

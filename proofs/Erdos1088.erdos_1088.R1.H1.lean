import OMAReductions.R_Erdos1088_erdos_1088_R1
import Mathlib

-- Step Erdos1088.erdos_1088.R1.H1: hypothesis H1 of reduction Erdos1088.erdos_1088.R1
-- Credit: @shenxicao

open Filter Asymptotics

theorem OMA.pairs_distinct {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d)))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A,
      a ≠ b → c ≠ e → dist a b = dist c e → s(a, b) = s(c, e)) :
    Erdos1088.PairwiseDistancesDistinct A := by
  classical
  unfold Erdos1088.PairwiseDistancesDistinct distinctDistances distanceSet
  let L : Sym2 (EuclideanSpace ℝ (Fin d)) → ℝ := Sym2.lift ⟨fun a b => dist a b, fun a b => dist_comm a b⟩
  have himg : A.offDiag.image (fun p => dist p.1 p.2) =
      (A.offDiag.image Sym2.mk.uncurry).image L := by
    rw [Finset.image_image]
    rfl
  rw [himg, Finset.card_image_of_injOn, Sym2.card_image_offDiag]
  intro x hx y hy hxy
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_offDiag] at hx hy
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩ := hx
  obtain ⟨⟨c, e⟩, ⟨hc, he, hce⟩, rfl⟩ := hy
  exact hA a ha b hb c hc e he hab hce hxy

theorem OMA.solution : OMA.R_Erdos1088_erdos_1088_R1.H1 := by
  intro H n hn
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  have hk1 : 1 ≤ k + 1 := by omega
  obtain ⟨D, hD⟩ := H n hn (k + 1) hk1
  filter_upwards [eventually_ge_atTop D] with d hd
  obtain ⟨m, hnm, hmk, hS⟩ := hD d hd
  have hmem : m ∈ Erdos1088.cardSet d n := by
    refine ⟨hnm, fun S hS' => ?_⟩
    obtain ⟨A, hAS, hAc, hA⟩ := hS S hS'
    exact ⟨A, hAS, hAc, OMA.pairs_distinct A hA⟩
  have hfm : Erdos1088.f d n ≤ m := Nat.sInf_le hmem
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hck : 1 ≤ c * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hc] at hk
    nlinarith
  rw [Real.norm_natCast]
  rcases Nat.eq_zero_or_pos (Erdos1088.f d n) with h0 | hpos
  · rw [h0]; simp; positivity
  have hf1 : (1 : ℝ) ≤ (Erdos1088.f d n : ℝ) := by exact_mod_cast hpos
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := le_trans hf1 (by exact_mod_cast hfm)
  have hlog0 : 0 ≤ Real.logb 2 (Erdos1088.f d n : ℝ) :=
    Real.logb_nonneg (by norm_num) hf1
  rw [Real.norm_of_nonneg hlog0]
  have h1 : Real.logb 2 (Erdos1088.f d n : ℝ) ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by exact_mod_cast hfm)
  have h2 : ((k : ℝ) + 1) * Real.logb 2 (m : ℝ) ≤ (d : ℝ) := by
    have hpow : ((m : ℝ)) ^ (k + 1) ≤ (2 : ℝ) ^ d := by exact_mod_cast hmk
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    push_cast at this
    linarith
  have hlm0 : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) hm1
  have hd0 : (0 : ℝ) ≤ d := by positivity
  nlinarith

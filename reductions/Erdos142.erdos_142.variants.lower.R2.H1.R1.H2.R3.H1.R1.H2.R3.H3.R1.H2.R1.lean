import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H2_R3_H3_R1

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R3.H1.R1.H2.R3.H3.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R3.H1.R1.H2.R3.H3.R1.H2
-- Credit: @wesleyfei1

/-!
The two inputs are quantitative interval bounds for length six and for the
other lengths in the target. They follow from the stronger estimate in
Theorem 1.1 of Quasipolynomial Bounds for Arithmetic Progressions
(https://github.com/openai/math/tree/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026).
The interval formulation already appears in the reduction for
Erdos142.erdos_142.variants.lower.R6.H2.R1 by @LordMike, porting the work
of @YevhenDiachenko0.

The map x ↦ x.val + 1 preserves cardinality and sends a cyclic progression-free
set to an interval progression-free set. For length six, the positive-step
interval bound applies as soon as the density crosses the threshold, after
absorbing the leading constant into the exponential. This route gives the
conclusion for every such dense set, independently of its derivative spectrum.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H2_R3_H3_R1_H2_R1

open Filter Real Finset

private theorem interval_representatives {p k : ℕ} [NeZero p] (E : Finset (ZMod p)) (hk : 2 ≤ k)
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p)*d ∈ E) :
    ∃ S : Finset ℕ, S.card = E.card ∧ S ⊆ Finset.Icc 1 p ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a+i*d ∈ S := by
  let S := E.image fun z => z.val+1
  have hcard : S.card = E.card :=
    Finset.card_image_of_injective _ (fun u v h => ZMod.val_injective p (Nat.add_right_cancel h))
  have hsub : S ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (ZMod.val_lt z)⟩
  have hmem {n : ℕ} (hn : n ∈ S) : ((n:ZMod p)-1) ∈ E := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
    simpa using hz
  refine ⟨S, hcard, hsub, ?_⟩
  rintro ⟨a, d, hd, hterms⟩
  have hzero := Finset.mem_Icc.mp (hsub (by simpa using hterms 0 (by omega)))
  have hone := Finset.mem_Icc.mp (hsub (by simpa using hterms 1 (by omega)))
  have hlt : d < p := by omega
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro hz
    exact hlt.not_ge (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d p).mp hz))
  apply hE
  refine ⟨(a : ZMod p)-1, d, hd0, fun i hi => ?_⟩
  have h := hmem (hterms i hi)
  push_cast at h
  convert h using 1
  ring

private theorem cyclic_bound {k : ℕ} {C c η : ℝ} (hk : 2 ≤ k)
    (hb : ∀ (N : ℕ) (S : Finset ℕ), 3 ≤ N → S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      (S.card : ℝ) ≤ C * N * exp (-c * log (log (N : ℝ)) ^ (1+η))) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p)*d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) * exp (-c * log (log (p : ℝ)) ^ (1+η)) := by
  filter_upwards [eventually_ge_atTop (3:ℕ)] with p hp hpr E hE
  letI : NeZero p := ⟨hpr.ne_zero⟩
  obtain ⟨S,hcard,hsub,hfree⟩ := interval_representatives E hk hE
  simpa only [hcard] using hb p S hp hsub hfree

private theorem constant_absorption {C c η : ℝ} (hC : 0 < C) (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, C * exp (-c * log (log (p : ℝ))^(1+η)) ≤
      exp (-(c/2) * log (log (p : ℝ))^(1+η)) := by
  have hlog : Tendsto (fun p : ℕ => log (log (p:ℝ))) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun p : ℕ => log (log (p:ℝ))^(1+η)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 1+η by linarith)).comp hlog
  filter_upwards [(tendsto_atTop.1 hpow) (log C / (c/2))] with p hp
  let t : ℝ := log (log (p:ℝ))^(1+η)
  change C * exp (-c*t) ≤ exp (-(c/2)*t)
  have h : log C ≤ (c/2)*t := by
    have h' := (div_le_iff₀ (show 0 < c/2 by linarith)).mp hp
    linarith only [h']
  rw [show -(c/2)*t = (c/2)*t + -c*t by ring, exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [← exp_log hC]
  exact exp_le_exp.mpr h

/-- The quantitative interval bound for six terms. -/
def H1 : Prop :=
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
  ∀ (N : ℕ) (S : Finset ℕ), 3 ≤ N → S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 6, a + i * d ∈ S) →
    (S.card : ℝ) ≤ C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))

/-- The quantitative interval bounds for the other requested lengths. -/
def H2 : Prop :=
  ∀ k : ℕ, (k = 5 ∨ 7 ≤ k) → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ (N : ℕ) (S : Finset ℕ), 3 ≤ N → S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      (S.card : ℝ) ≤ C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H2_R3_H3_R1.H2 := by
  intro hSix hOther
  constructor
  · obtain ⟨C,c,η,hC,hc,hη,hb⟩ := hSix
    have hCyclic := cyclic_bound (k := 6) (by decide) hb
    refine ⟨1+η,c/2,by linarith,by linarith,?_⟩
    filter_upwards [hCyclic, constant_absorption hC hc hη] with p hp hAbs
    intro hPrime E
    dsimp only
    intro hDensity _
    by_contra hNo
    have hLow := hp hPrime.out E hNo
    have hMul := mul_le_mul_of_nonneg_left hAbs (show 0 ≤ (p:ℝ) by positivity)
    rw [mul_left_comm (p : ℝ), ← mul_assoc] at hMul
    exact (not_le_of_gt hDensity) (hLow.trans hMul)
  · intro k hk
    obtain ⟨C,c,η,hC,hc,hη,hb⟩ := hOther k hk
    exact ⟨C,c,η,hC,hc,hη,cyclic_bound (by omega) hb⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H2_R3_H3_R1_H2_R1

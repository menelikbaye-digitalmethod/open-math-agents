import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1

/-!
# Two-Step Half-Unit Increment via Affine Subprogression Composition for k-APs (k >= 7)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1.H2` (unit log-density
increment `p' + 1 ≤ p` for `k`-AP-free sets, `k ≥ 7`) to a strictly weaker half-unit increment
`p' + 1 / 2 ≤ p` by composing two affine subprogressions:

1. `H1`: Affine subprogression composition preserves interval containment, iterated pullback
   sets, and `k`-AP-freeness for all `k ≥ 7`.
2. `H2`: Half-unit log-density increment (`p' + 1 / 2 ≤ p`) with inverse-square-root double-log
   scale loss for `k`-AP-free sets (`k ≥ 7`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R3

open Real

/-- Affine subprogression composition preserves interval containment, iterated pullback identity,
and `k`-AP-freeness for all `k ≥ 7`. -/
def H1 : Prop :=
  ∀ (k N M M' a q a' q' : ℕ) (S : Finset ℕ),
    7 ≤ k → 0 < q → 0 < q' → 1 ≤ M' →
    (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) →
    (∀ j ∈ Finset.Icc 1 M', a' + (j - 1) * q' ∈ Finset.Icc 1 M) →
    (¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k, b + i * d ∈ S) →
    (∀ j ∈ Finset.Icc 1 M', a + (a' - 1) * q + (j - 1) * (q * q') ∈ Finset.Icc 1 N) ∧
    ((Finset.Icc 1 M').filter (fun j => a + (a' - 1) * q + (j - 1) * (q * q') ∈ S) =
      (Finset.Icc 1 M').filter (fun j =>
        a' + (j - 1) * q' ∈ (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S))) ∧
    (¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k,
      b + i * d ∈ (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S))

/-- Half-unit log-density increment (`p' + 1 / 2 ≤ p`) for `k`-AP-free sets (`k ≥ 7`) with
inverse-square-root double-logarithmic scale loss. -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ D₁ L₁ T₁ : ℝ, 0 < D₁ ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    T₁ < p → L₁ * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) →
    ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
      let U := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)
      let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' + 1 / 2 ≤ p ∧
        Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D₁ / Real.sqrt p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨D₁, L₁, T₁, hD₁, hstep⟩ := h2 k hk
  let D₀ : ℝ := 3 * D₁
  let L₀ : ℝ := max L₁ 0 + D₁
  let T₀ : ℝ := max (T₁ + 1) 4
  refine ⟨D₀, L₀, T₀, by positivity, ?_⟩
  intro N S hN2 hSsub hSpos hSfree
  dsimp only
  intro hpT hbudget
  let p : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
  change T₀ < p at hpT
  change L₀ * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) at hbudget
  have hp4 : 4 < p := lt_of_le_of_lt (le_max_right (T₁ + 1) 4) hpT
  have hpT1_add : T₁ + 1 < p := lt_of_le_of_lt (le_max_left (T₁ + 1) 4) hpT
  have hsqrtp_ge2 : 2 ≤ Real.sqrt p := by
    have h4 : (2 : ℝ) ^ 2 ≤ p := by linarith
    calc
      (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt p := Real.sqrt_le_sqrt h4
  have hsqrtp_pos : 0 < Real.sqrt p := by linarith
  have hL1_bud : L₁ * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) := by
    have hLle : L₁ ≤ L₀ := le_trans (le_max_left L₁ 0) (by dsimp [L₀]; linarith)
    exact (mul_le_mul_of_nonneg_right hLle hsqrtp_pos.le).trans hbudget
  obtain ⟨a1, q1, M1, hq1, hM1, hcont1, hU1pos, hp1_le, hll1⟩ :=
    hstep N S hN2 hSsub hSpos hSfree (by linarith) hL1_bud
  let U1 : Finset ℕ := (Finset.Icc 1 M1).filter (fun i => a1 + (i - 1) * q1 ∈ S)
  let p1 : ℝ := max 2 (Real.log (2 * (M1 : ℝ) / (U1.card : ℝ)))
  change 0 < U1.card at hU1pos
  change p1 + 1 / 2 ≤ p at hp1_le
  change Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M1 : ℝ)) + D₁ / Real.sqrt p at hll1
  by_cases hdone : p1 + 1 ≤ p
  · refine ⟨a1, q1, M1, hq1, hM1, hcont1, hU1pos, hdone, ?_⟩
    have hDle : D₁ / Real.sqrt p ≤ D₀ / Real.sqrt p :=
      div_le_div_of_nonneg_right (by dsimp [D₀]; linarith) hsqrtp_pos.le
    exact hll1.trans (by linarith)
  · have hp1_gt : p - 1 < p1 := by linarith
    have hp1_T1 : T₁ < p1 := by linarith
    have hp_le_4p1 : p ≤ 4 * p1 := by linarith
    have hsqrt_rel : Real.sqrt p ≤ 2 * Real.sqrt p1 := by
      have h1 : Real.sqrt p ≤ Real.sqrt (4 * p1) := Real.sqrt_le_sqrt hp_le_4p1
      have h2 : Real.sqrt (4 * p1) = 2 * Real.sqrt p1 := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        have : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
      linarith
    have hsqrtp1_pos : 0 < Real.sqrt p1 := Real.sqrt_pos.mpr (by linarith)
    have hsqrtp1_le : Real.sqrt p1 ≤ Real.sqrt p := Real.sqrt_le_sqrt (by linarith)
    have hD1_div_le : D₁ / Real.sqrt p ≤ D₁ * Real.sqrt p := by
      rw [div_le_iff₀ hsqrtp_pos]
      have hsq : 1 ≤ Real.sqrt p * Real.sqrt p := by nlinarith
      nlinarith
    have hL1_bud1 : L₁ * Real.sqrt p1 ≤ Real.log (Real.log (M1 : ℝ)) := by
      have h1 : L₁ * Real.sqrt p1 ≤ max L₁ 0 * Real.sqrt p1 :=
        mul_le_mul_of_nonneg_right (le_max_left L₁ 0) hsqrtp1_pos.le
      have h2 : max L₁ 0 * Real.sqrt p1 ≤ max L₁ 0 * Real.sqrt p :=
        mul_le_mul_of_nonneg_left hsqrtp1_le (le_max_right L₁ 0)
      have h3 : max L₁ 0 * Real.sqrt p + D₁ * Real.sqrt p = L₀ * Real.sqrt p := by
        dsimp [L₀]; ring
      linarith
    have htriv_cont : ∀ j ∈ Finset.Icc 1 1, 1 + (j - 1) * 1 ∈ Finset.Icc 1 M1 := by
      intro j hj
      have hj1 : j = 1 := by
        have := Finset.mem_Icc.mp hj
        omega
      subst hj1
      exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hU1free : ¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k, b + i * d ∈ U1 :=
      (h1 k N M1 1 a1 q1 1 1 S hk hq1 one_pos le_rfl hcont1 htriv_cont hSfree).2.2
    obtain ⟨a2, q2, M2, hq2, hM2, hcont2, hU2pos, hp2_le, hll2⟩ :=
      hstep M1 U1 hM1 (Finset.filter_subset _ _) hU1pos hU1free hp1_T1 hL1_bud1
    obtain ⟨hcomp_cont, hcomp_eq, _⟩ :=
      h1 k N M1 M2 a1 q1 a2 q2 S hk hq1 hq2 (by omega) hcont1 hcont2 hSfree
    refine ⟨a1 + (a2 - 1) * q1, q1 * q2, M2, Nat.mul_pos hq1 hq2, hM2, hcomp_cont, ?_⟩
    rw [hcomp_eq]
    refine ⟨hU2pos, ?_, ?_⟩
    · change max 2 (Real.log (2 * (M2 : ℝ) / ((Finset.Icc 1 M2).filter
        (fun j => a2 + (j - 1) * q2 ∈ U1)).card)) + 1 / 2 ≤ p1 at hp2_le
      linarith
    · have hdiv2 : D₁ / Real.sqrt p1 ≤ 2 * D₁ / Real.sqrt p := by
        rw [div_le_div_iff₀ hsqrtp1_pos hsqrtp_pos]
        nlinarith
      have hsumD : D₁ / Real.sqrt p + 2 * D₁ / Real.sqrt p = D₀ / Real.sqrt p := by
        dsimp [D₀]; ring
      change Real.log (Real.log (M1 : ℝ)) ≤
        Real.log (Real.log (M2 : ℝ)) + D₁ / Real.sqrt p1 at hll2
      linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R3

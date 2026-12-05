import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R1

open Real Filter

/-- Quantitative supersaturation, counting pairs of start and common difference,
including the diagonal. The bound is uniform in the interval length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ᶠ t : ℝ in atTop,
    ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → (N : ℝ) ≤ t * A.card →
      (N : ℝ) ^ 2 ≤ exp (t ^ b) *
        (((A ×ˢ Finset.range (N+1)).filter
          (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card : ℝ)

/-- An extremizer has only diagonal progressions, one per element. -/
def H2 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    A.card = (Finset.Icc 1 N).maxAPFreeCard k ∧
    ((A ×ˢ Finset.range (N+1)).filter
      (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card = A.card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1.H2 := by
  intro count extremal k hk
  obtain ⟨b, hb, hb1, hc⟩ := count k hk
  let a := (1+b)/2
  have hgap : 0 < a-b := by dsimp [a]; linarith
  refine ⟨a, by dsimp [a]; linarith, by dsimp [a]; linarith, ?_⟩
  filter_upwards [hc, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hgap).eventually_ge_atTop 2] with t ht ht1 hfac
  have hp : 0 < t := by linarith
  have hy : 1 ≤ t ^ b := one_le_rpow ht1 hb.le
  have hscale : t ^ b + 1 ≤ t ^ a := by
    have he : t ^ b * t ^ (a-b) = t ^ a := by
      rw [← rpow_add hp]; congr 1; ring
    nlinarith [mul_nonneg (by linarith : 0 ≤ t ^ b) (sub_nonneg.mpr hfac)]
  let N := ⌊exp (t ^ b)⌋₊ + 1
  have hN : exp (t ^ b) < (N : ℝ) := by
    dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
  have hfit : (N : ℝ) ≤ exp (t ^ a) := calc
    _ ≤ exp (t ^ b) + 1 := by
      dsimp [N]; push_cast; linarith [Nat.floor_le (exp_pos (t ^ b)).le]
    _ ≤ exp (t ^ b) * exp 1 := by
      have he := Real.add_one_le_exp (1 : ℝ)
      have hx : 1 ≤ exp (t ^ b) := Real.one_le_exp (by linarith)
      nlinarith [mul_nonneg (by linarith : 0 ≤ exp (t ^ b)) (by linarith : 0 ≤ exp 1 - 2)]
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr hscale
  refine ⟨Finset.Icc 1 N, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by dsimp [N]; omega⟩⟩,
    fun x hx => ⟨(Finset.mem_Icc.mp hx).1, (Nat.cast_le.mpr (Finset.mem_Icc.mp hx).2).trans hfit⟩, ?_⟩
  obtain ⟨A, hsub, hcard, hdiag⟩ := extremal k N hk
  have hlen : (Finset.Icc 1 N).card = N := by simp
  rw [hlen, ← hcard]
  by_contra! hdense
  have hc' := ht N A hsub hdense.le
  rw [hdiag] at hc'
  have hsmall : A.card ≤ N := hlen ▸ Finset.card_le_card hsub
  have hbound := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsmall : (A.card : ℝ) ≤ N)
    (exp_pos (t ^ b)).le
  have hpos : 0 < (N : ℝ) := (exp_pos _).trans hN
  nlinarith [mul_pos (sub_pos.mpr hN) hpos]

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R1

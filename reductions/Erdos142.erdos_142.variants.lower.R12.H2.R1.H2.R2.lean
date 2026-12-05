import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2

open Filter Real

/-- Density estimate on the whole cyclic group at dyadic scales.
The modulus is odd and leaves room to lift midpoint relations. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 4 ≤ k → ¬ Nat.Prime k → ∀ᶠ m : ℕ in atTop,
    ((Finset.univ : Finset (ZMod (4 * 2 ^ m + 1))).maxAPFreeCard k : ℝ) *
      (m : ℝ) ^ (1 + δ) ≤ (4 * (2 ^ m : ℕ) + 1 : ℕ)

/-- Reduction modulo a modulus larger than twice the interval diameter
preserves progression-freeness. Consecutive differences of a modular
progression in the image have unique signed lifts in that diameter. -/
def H2 : Prop :=
  ∀ k N q : ℕ, 3 ≤ k → 2 * N < q + 1 →
    (Finset.Icc 1 N).maxAPFreeCard k ≤
      (Finset.univ : Finset (ZMod (q + 1))).maxAPFreeCard k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1.H2 := by
  rintro ⟨δ, hδ, hcyc⟩ hlift
  have hhalf : 0 < δ / 2 := half_pos hδ
  refine ⟨δ / 2, hhalf, ?_⟩
  intro k hk hc
  have hgrow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop hhalf).comp tendsto_natCast_atTop_atTop
  filter_upwards [hcyc k hk hc, hgrow.eventually_ge_atTop 5,
    eventually_ge_atTop (1 : ℕ)] with m hb hfive hm
  let N : ℕ := 2 ^ m
  have hN : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
  refine ⟨Finset.Icc 1 N, le_rfl, Finset.nonempty_Icc.mpr hN, ?_⟩
  have hl : ((Finset.Icc 1 N).maxAPFreeCard k : ℝ) ≤
      (Finset.univ : Finset (ZMod (4 * N + 1))).maxAPFreeCard k := by
    exact_mod_cast hlift k N (4 * N) (by omega) (by omega)
  have hpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hpow : (m : ℝ) ^ (1 + δ / 2) * 5 ≤ (m : ℝ) ^ (1 + δ) := by
    calc
      _ ≤ (m : ℝ) ^ (1 + δ / 2) * (m : ℝ) ^ (δ / 2) := by gcongr
      _ = _ := by rw [← rpow_add hpos]; congr 1; ring
  rw [Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  apply le_of_mul_le_mul_right (a := (5 : ℝ)) _ (by norm_num)
  calc
    _ = ((Finset.Icc 1 N).maxAPFreeCard k : ℝ) * ((m : ℝ) ^ (1 + δ / 2) * 5) := by ring
    _ ≤ ((Finset.univ : Finset (ZMod (4 * N + 1))).maxAPFreeCard k : ℝ) *
        (m : ℝ) ^ (1 + δ) := by gcongr
    _ ≤ ((4 * N + 1 : ℕ) : ℝ) := hb
    _ ≤ _ := by exact_mod_cast (show 4 * N + 1 ≤ N * 5 by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2

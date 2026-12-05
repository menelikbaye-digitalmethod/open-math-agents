import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H2_R2

def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.range N →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ≤
      2 * (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.range N).card ∨
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ≤
      2 * (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.Icc N (2 * N - 2)).card

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) → 2 * k < N →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → A.Nonempty → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        r * A.card ^ 2 < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
        ((A ×ˢ A).image (fun p => p.1 + p.2)).card < 2 * N →
        (((A ×ˢ A).image (fun p => p.1 + p.2)).card ≤
            2 * (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.range N).card ∨
          ((A ×ˢ A).image (fun p => p.1 + p.2)).card ≤
            2 * (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.Icc N (2 * N - 2)).card) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A

theorem prove_H1 : H1 := by
  intro N A hsub
  classical
  let S : Finset ℕ := (A ×ˢ A).image (fun p => p.1 + p.2)
  have hcov : S ⊆ (S ∩ Finset.range N) ∪ (S ∩ Finset.Icc N (2 * N - 2)) := by
    intro s hs
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have ha' := Finset.mem_range.mp (hsub ha)
    have hb' := Finset.mem_range.mp (hsub hb)
    rw [Finset.mem_union]
    by_cases hlt : a + b < N
    · exact Or.inl (Finset.mem_inter.mpr ⟨hs, Finset.mem_range.mpr hlt⟩)
    · exact Or.inr (Finset.mem_inter.mpr ⟨hs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hc := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  dsimp only [S] at hc
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1.H2 := by
  intro hH1 hH2 k hk
  rcases hH2 k hk with ⟨K, D, hK, hD, hstep⟩
  refine ⟨K, D, hK, hD, fun N r hr hlog h2k A hsub hne hcard hunif hsum hlt => ?_⟩
  exact hstep N r hr hlog h2k A hsub hne hcard hunif hsum hlt (hH1 N A hsub)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H2_R2

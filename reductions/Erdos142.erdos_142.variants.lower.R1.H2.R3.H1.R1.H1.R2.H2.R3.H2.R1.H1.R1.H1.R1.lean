import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1_H1_R1

open Finset Real

def H1 : Prop :=
  ∀ (n : ℕ) (B : Finset ℕ), B ⊆ Finset.range n →
    ((B ×ˢ B).image (fun q => q.1 + q.2)).card ≤
      2 * (((B ×ˢ B).image (fun q => q.1 + q.2)) ∩ Finset.range n).card ∨
    ((B ×ˢ B).image (fun q => q.1 + q.2)).card ≤
      2 * (((B ×ˢ B).image (fun q => q.1 + q.2)) ∩ Finset.Icc n (2 * n - 2)).card

def H2 : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧
    ∀ i n p : ℕ, 1 ≤ i → 8 < n → p.Prime → 4 * n < p → p ≤ 8 * n →
      ((i : ℝ) + 2) ^ D ≤ Real.log (n : ℝ) →
      ∀ B : Finset ℕ, B ⊆ Finset.range n → n ≤ 2 ^ i * B.card →
        (∀ t M : ℕ, n ≤ 2 * 2 ^ i * M → 2 ^ i * (B ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        (((B ×ˢ B).image (fun q => q.1 + q.2)).card ≤
            2 * (((B ×ˢ B).image (fun q => q.1 + q.2)) ∩ Finset.range n).card ∨
          ((B ×ˢ B).image (fun q => q.1 + q.2)).card ≤
            2 * (((B ×ˢ B).image (fun q => q.1 + q.2)) ∩ Finset.Icc n (2 * n - 2)).card) →
        ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin 4, a + j.val * d ∈ B

theorem prove_H1 : H1 := by
  intro n B hsub
  classical
  let S : Finset ℕ := (B ×ˢ B).image (fun q => q.1 + q.2)
  have hcov : S ⊆ (S ∩ Finset.range n) ∪ (S ∩ Finset.Icc n (2 * n - 2)) := by
    intro s hs
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have ha' := Finset.mem_range.mp (hsub ha)
    have hb' := Finset.mem_range.mp (hsub hb)
    rw [Finset.mem_union]
    by_cases hlt : a + b < n
    · exact Or.inl (Finset.mem_inter.mpr ⟨hs, Finset.mem_range.mpr hlt⟩)
    · exact Or.inr (Finset.mem_inter.mpr ⟨hs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hc := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  dsimp only [S] at hc
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1.H1 := by
  intro hH1 hH2
  rcases hH2 with ⟨D, hD, hstep⟩
  refine ⟨D, hD, fun i n p hi hn hp h4n hp8 hlog B hsub hdens hunif => ?_⟩
  exact hstep i n p hi hn hp h4n hp8 hlog B hsub hdens hunif (hH1 n B hsub)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1_H1_R1

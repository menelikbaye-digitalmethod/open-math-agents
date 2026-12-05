import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R2
import Mathlib

/-!
# The one-sided ratio criterion for triangle-free chromatic thresholds

The graph lemmas below reuse the proofs of
`Erdos1013.erdos_1013.variants.lower.R1.H2`,
`Erdos1013.erdos_1013.variants.lower.R1.H3`, and
`Erdos1013.erdos_1013.variants.upper.R1.H2` from this repository.
Together they give positivity and weak monotonicity of `h3` on positive
indices. These facts supply the lower bound in the limit argument.
-/

namespace Erdos1013Ratio

open SimpleGraph

private theorem exists_witness : ∀ k : ℕ, 1 ≤ k →
  ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k := by
  intro k hk
  rcases Nat.lt_or_ge k 2 with h | h
  · have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨1, ⊥, SimpleGraph.cliqueFree_bot (by norm_num), ?_⟩
    exact_mod_cast (SimpleGraph.chromaticNumber_bot (V := Fin 1))
  · obtain ⟨n, G, hω, hχ⟩ := SimpleGraph.exists_cliqueNum_eq_two_chromaticNumber_eq k h
    refine ⟨n, G, ?_, hχ⟩
    intro s hs
    have h3 := hs.isClique.card_le_cliqueNum
    rw [hs.card_eq, hω] at h3
    omega

private theorem attainment_bounds : ∀ k : ℕ, 1 ≤ k →
  (∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k) →
  k ≤ Erdos1013.h3 k ∧
    k ≤ sSup {χ : ℕ | ∃ G : SimpleGraph (Fin (Erdos1013.h3 k)),
      G.CliqueFree 3 ∧ G.chromaticNumber = χ} := by
  intro k _ hex
  have hne := hex
  obtain ⟨G, hG3, hGχ⟩ := Nat.sInf_mem hne
  have hle : k ≤ Erdos1013.h3 k := by
    have h := G.chromaticNumber_le_card
    rw [hGχ, Fintype.card_fin] at h
    exact_mod_cast h
  refine ⟨hle, ?_⟩
  have hbdd : BddAbove {χ : ℕ | ∃ G : SimpleGraph (Fin (Erdos1013.h3 k)),
      G.CliqueFree 3 ∧ G.chromaticNumber = χ} := by
    refine ⟨Erdos1013.h3 k, ?_⟩
    rintro χ ⟨H, _, hH⟩
    have h := H.chromaticNumber_le_card
    rw [hH, Fintype.card_fin] at h
    exact_mod_cast h
  exact le_csSup hbdd ⟨G, hG3, hGχ⟩

/-- The edges of `G` among the vertices of index below `j`. -/
def trunc {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ u.val < j ∧ v.val < j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

lemma trunc_adj {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) (u v : Fin n) :
    (trunc G j).Adj u v ↔ G.Adj u v ∧ u.val < j ∧ v.val < j := Iff.rfl

lemma trunc_le {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) : trunc G j ≤ G :=
  fun u v h => ((trunc_adj G j u v).mp h).1

lemma trunc_n {n : ℕ} (G : SimpleGraph (Fin n)) : trunc G n = G := by
  ext u v
  rw [trunc_adj]
  exact ⟨fun h => h.1, fun h => ⟨h, u.isLt, v.isLt⟩⟩

lemma colorable_zero {n : ℕ} (G : SimpleGraph (Fin n)) : (trunc G 0).Colorable 1 :=
  ⟨Coloring.mk (fun _ => 0) (fun {u v} h => absurd ((trunc_adj G 0 u v).mp h).2.1 (Nat.not_lt_zero _))⟩

lemma colorable_succ {n c : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ)
    (h : (trunc G j).Colorable c) : (trunc G (j + 1)).Colorable (c + 1) := by
  obtain ⟨C⟩ := h
  refine ⟨Coloring.mk (fun u => if u.val = j then Fin.last c else (C u).castSucc) ?_⟩
  intro u v huv
  obtain ⟨hG, hu, hv⟩ := (trunc_adj G (j + 1) u v).mp huv
  by_cases hu' : u.val = j
  · by_cases hv' : v.val = j
    · exact absurd (Fin.ext (hu'.trans hv'.symm)) (G.ne_of_adj hG)
    · rw [if_pos hu', if_neg hv']
      exact (Fin.castSucc_lt_last _).ne'
  · by_cases hv' : v.val = j
    · rw [if_neg hu', if_pos hv']
      exact (Fin.castSucc_lt_last _).ne
    · rw [if_neg hu', if_neg hv']
      intro heq
      exact C.valid ((trunc_adj G j u v).mpr ⟨hG, by omega, by omega⟩)
        (Fin.castSucc_injective _ heq)

private theorem h3_le_of_sup : ∀ n k : ℕ, 1 ≤ k →
  k ≤ sSup {χ : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = χ} →
    Erdos1013.h3 k ≤ n := by
  intro n k hk hkS
  set S := {χ : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = χ} with hS
  have hbdd : BddAbove S := by
    refine ⟨n, ?_⟩
    rintro χ ⟨G, _, hG⟩
    have := G.chromaticNumber_le_card
    rw [hG, Fintype.card_fin] at this
    exact_mod_cast this
  have hne : S.Nonempty := by
    have h := (⊥ : SimpleGraph (Fin n)).colorable_of_fintype
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (chromaticNumber_ne_top_iff_exists.mpr ⟨_, h⟩)
    exact ⟨m, ⊥, cliqueFree_bot (by norm_num), hm.symm⟩
  obtain ⟨G, hG3, hGχ⟩ := Nat.sSup_mem hne hbdd
  have hfin : ∀ j, (trunc G j).chromaticNumber = ((trunc G j).chromaticNumber.toNat : ℕ∞) := by
    intro j
    exact (ENat.natCast_toNat (chromaticNumber_ne_top_iff_exists.mpr
      ⟨_, (trunc G j).colorable_of_fintype⟩)).symm
  have hc0 : (trunc G 0).chromaticNumber.toNat ≤ 1 := by
    have h := (colorable_zero G).chromaticNumber_le
    rw [hfin 0] at h
    exact_mod_cast h
  have hcn : k ≤ (trunc G n).chromaticNumber.toNat := by
    rw [trunc_n, hGχ, ENat.toNat_natCast]
    exact hkS
  have hstep : ∀ j, (trunc G (j + 1)).chromaticNumber.toNat ≤
      (trunc G j).chromaticNumber.toNat + 1 := by
    intro j
    have h := (colorable_succ G j
      ((trunc G j).colorable_chromaticNumber_of_fintype)).chromaticNumber_le
    rw [hfin (j + 1)] at h
    exact_mod_cast h
  have hex : ∃ j, k ≤ (trunc G j).chromaticNumber.toNat := ⟨n, hcn⟩
  classical
  have hj0 := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → ¬ k ≤ (trunc G m).chromaticNumber.toNat :=
    fun m hm => Nat.find_min hex hm
  set j0 := Nat.find hex with hj0def
  have hj0eq : (trunc G j0).chromaticNumber.toNat = k := by
    rcases Nat.eq_zero_or_pos j0 with h | h
    · rw [h] at hj0 ⊢
      omega
    · have hprev := hmin (j0 - 1) (by omega)
      have := hstep (j0 - 1)
      rw [Nat.sub_add_cancel h] at this
      omega
  have hχ : (trunc G j0).chromaticNumber = (k : ℕ∞) := by
    rw [hfin j0, hj0eq]
  exact Erdos1013.h3_le (trunc G j0) (hG3.anti (trunc_le G j0)) hχ

private theorem bounds (k : ℕ) (hk : 1 ≤ k) :
    k ≤ Erdos1013.h3 k ∧ Erdos1013.h3 k ≤ Erdos1013.h3 (k + 1) := by
  have hk' : 1 ≤ k + 1 := by omega
  have h_at_k := attainment_bounds k hk (exists_witness k hk)
  have h_at_succ := attainment_bounds (k + 1) hk' (exists_witness (k + 1) hk')
  exact ⟨h_at_k.1, h3_le_of_sup _ k hk ((Nat.le_succ k).trans h_at_succ.2)⟩

end Erdos1013Ratio

open Filter Erdos1013Ratio

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R2.H1 := by
  intro hbound
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (ε⁻¹)
  have hm_pos : (0 : ℝ) < m := lt_trans (inv_pos.mpr hε) hm
  have hm_nat_pos : 0 < m := by exact_mod_cast hm_pos
  have hεm : (1 : ℝ) < (m : ℝ) * ε := (div_lt_iff₀ hε).mp (by
    simpa only [one_div] using hm)
  obtain ⟨K, hK⟩ := hbound m (by omega)
  refine ⟨max K 1, ?_⟩
  intro k hk
  have hk₁ : 1 ≤ k := (le_max_right K 1).trans hk
  obtain ⟨hsize, hmono⟩ := bounds k hk₁
  have hden_nat : 0 < Erdos1013.h3 k := lt_of_lt_of_le Nat.zero_lt_one (hk₁.trans hsize)
  have hden : (0 : ℝ) < Erdos1013.h3 k := by exact_mod_cast hden_nat
  have hlower : (1 : ℝ) ≤ (Erdos1013.h3 (k + 1) : ℝ) / Erdos1013.h3 k := by
    apply (le_div_iff₀ hden).mpr
    rw [one_mul]
    exact_mod_cast hmono
  have hint := hK k ((le_max_left K 1).trans hk)
  have hreal : (m : ℝ) * Erdos1013.h3 (k + 1) ≤ ((m : ℝ) + 1) * Erdos1013.h3 k := by
    exact_mod_cast hint
  have hscaled : (m : ℝ) * ((Erdos1013.h3 (k + 1) : ℝ) / Erdos1013.h3 k) ≤ (m : ℝ) + 1 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hden).mpr hreal
  change dist ((Erdos1013.h3 (k + 1) : ℝ) / Erdos1013.h3 k) 1 < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlower)]
  by_contra! hlarge
  have hmul := mul_le_mul_of_nonneg_left hlarge hm_pos.le
  nlinarith only [hmul, hscaled, hεm]

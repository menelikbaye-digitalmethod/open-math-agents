import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R3.H2.R1.H1`
3-coloring rainbow averaging followed by potential-maximization minimum-degree core peeling.
Credit: @DPS0340
-/

namespace ScratchR2H1R3H2R1H1

open EuclideanGeometry
open scoped Classical Finset

private lemma peel_core {ρ : ℝ} (hρ : 0 < ρ) (S : Finset ℝ²) (T : Finset (S × S × S))
    (hT : ρ * (S.card : ℝ) ^ 2 ≤ T.card) :
    ∃ T₁ ⊆ T, (ρ / 2) * (S.card : ℝ) ^ 2 ≤ T₁.card ∧
      (∀ e ∈ T₁,
        (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) := by
  let A0 (U : Finset (S × S × S)) : Finset S := U.image (fun e => e.1)
  let A1 (U : Finset (S × S × S)) : Finset S := U.image (fun e => e.2.1)
  let A2 (U : Finset (S × S × S)) : Finset S := U.image (fun e => e.2.2)
  let Φ (U : Finset (S × S × S)) : ℝ :=
    (U.card : ℝ) - (ρ / 6) * (S.card : ℝ) * (((A0 U).card : ℝ) + ((A1 U).card : ℝ) + ((A2 U).card : ℝ))
  have hne : T.powerset.Nonempty := ⟨T, Finset.mem_powerset_self T⟩
  obtain ⟨T₁, hT₁_mem, hT₁_max⟩ := Finset.exists_max_image T.powerset Φ hne
  have hT₁_sub : T₁ ⊆ T := Finset.mem_powerset.mp hT₁_mem
  have hcard_le : ∀ U : Finset (S × S × S),
      (A0 U).card ≤ S.card ∧ (A1 U).card ≤ S.card ∧ (A2 U).card ≤ S.card := by
    intro U
    have hfin : Fintype.card S = S.card := Fintype.card_coe S
    exact ⟨(Finset.card_le_univ (A0 U)).trans hfin.le,
      (Finset.card_le_univ (A1 U)).trans hfin.le,
      (Finset.card_le_univ (A2 U)).trans hfin.le⟩
  have hΦT : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ Φ T := by
    obtain ⟨h0, h1, h2⟩ := hcard_le T
    have h0' : ((A0 T).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h0
    have h1' : ((A1 T).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h1
    have h2' : ((A2 T).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2
    have hfac_nn : 0 ≤ (ρ / 6) * (S.card : ℝ) := by positivity
    have hsum : ((A0 T).card : ℝ) + ((A1 T).card : ℝ) + ((A2 T).card : ℝ) ≤ 3 * (S.card : ℝ) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hfac_nn
    dsimp only [Φ]
    nlinarith
  have hΦ_le_card : Φ T₁ ≤ (T₁.card : ℝ) := by
    have hnn : 0 ≤ (ρ / 6) * (S.card : ℝ) *
        (((A0 T₁).card : ℝ) + ((A1 T₁).card : ℝ) + ((A2 T₁).card : ℝ)) := by positivity
    dsimp only [Φ]
    linarith
  have hT₁_card : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (T₁.card : ℝ) :=
    hΦT.trans ((hT₁_max T (Finset.mem_powerset_self T)).trans hΦ_le_card)
  refine ⟨T₁, hT₁_sub, hT₁_card, ?_⟩
  intro e he
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    let T₂ := T₁.filter (fun f => f.1 ≠ e.1)
    have hT₂_sub : T₂ ⊆ T₁ := Finset.filter_subset _ T₁
    have hT₂_mem : T₂ ∈ T.powerset := Finset.mem_powerset.mpr (hT₂_sub.trans hT₁_sub)
    have hcard_split : T₂.card + (T₁.filter (fun f => f.1 = e.1)).card = T₁.card := by
      have hsd : T₂ = T₁ \ (T₁.filter (fun f => f.1 = e.1)) := by
        ext f; simp only [T₂, Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hsd]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ T₁)
    have hA0_sub : A0 T₂ ⊆ (A0 T₁).erase e.1 := by
      intro x hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hf1, hfne⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_erase.mpr ⟨hfne, Finset.mem_image_of_mem _ hf1⟩
    have heA0 : e.1 ∈ A0 T₁ := Finset.mem_image_of_mem _ he
    have hA0_lt : (A0 T₂).card + 1 ≤ (A0 T₁).card := by
      have h1 := Finset.card_le_card hA0_sub
      have h2 := Finset.card_erase_add_one heA0
      omega
    have hA1_le : (A1 T₂).card ≤ (A1 T₁).card := Finset.card_le_card (Finset.image_subset_image hT₂_sub)
    have hA2_le : (A2 T₂).card ≤ (A2 T₁).card := Finset.card_le_card (Finset.image_subset_image hT₂_sub)
    have hsum_cast : ((A0 T₂).card : ℝ) + ((A1 T₂).card : ℝ) + ((A2 T₂).card : ℝ) + 1 ≤
        ((A0 T₁).card : ℝ) + ((A1 T₁).card : ℝ) + ((A2 T₁).card : ℝ) := by
      have : (A0 T₂).card + (A1 T₂).card + (A2 T₂).card + 1 ≤
          (A0 T₁).card + (A1 T₁).card + (A2 T₁).card := by omega
      exact_mod_cast this
    have hcard_cast : (T₂.card : ℝ) + ((T₁.filter (fun f => f.1 = e.1)).card : ℝ) = (T₁.card : ℝ) := by
      exact_mod_cast hcard_split
    have hmul := mul_le_mul_of_nonneg_left hsum_cast (show 0 ≤ (ρ / 6) * (S.card : ℝ) by positivity)
    have hmax := hT₁_max T₂ hT₂_mem
    dsimp only [Φ] at hmax
    linarith
  · by_contra hlt
    push Not at hlt
    let T₂ := T₁.filter (fun f => f.2.1 ≠ e.2.1)
    have hT₂_sub : T₂ ⊆ T₁ := Finset.filter_subset _ T₁
    have hT₂_mem : T₂ ∈ T.powerset := Finset.mem_powerset.mpr (hT₂_sub.trans hT₁_sub)
    have hcard_split : T₂.card + (T₁.filter (fun f => f.2.1 = e.2.1)).card = T₁.card := by
      have hsd : T₂ = T₁ \ (T₁.filter (fun f => f.2.1 = e.2.1)) := by
        ext f; simp only [T₂, Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hsd]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ T₁)
    have hA1_sub : A1 T₂ ⊆ (A1 T₁).erase e.2.1 := by
      intro x hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hf1, hfne⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_erase.mpr ⟨hfne, Finset.mem_image_of_mem _ hf1⟩
    have heA1 : e.2.1 ∈ A1 T₁ := Finset.mem_image_of_mem _ he
    have hA1_lt : (A1 T₂).card + 1 ≤ (A1 T₁).card := by
      have h1 := Finset.card_le_card hA1_sub
      have h2 := Finset.card_erase_add_one heA1
      omega
    have hA0_le : (A0 T₂).card ≤ (A0 T₁).card := Finset.card_le_card (Finset.image_subset_image hT₂_sub)
    have hA2_le : (A2 T₂).card ≤ (A2 T₁).card := Finset.card_le_card (Finset.image_subset_image hT₂_sub)
    have hsum_cast : ((A0 T₂).card : ℝ) + ((A1 T₂).card : ℝ) + ((A2 T₂).card : ℝ) + 1 ≤
        ((A0 T₁).card : ℝ) + ((A1 T₁).card : ℝ) + ((A2 T₁).card : ℝ) := by
      have : (A0 T₂).card + (A1 T₂).card + (A2 T₂).card + 1 ≤
          (A0 T₁).card + (A1 T₁).card + (A2 T₁).card := by omega
      exact_mod_cast this
    have hcard_cast : (T₂.card : ℝ) + ((T₁.filter (fun f => f.2.1 = e.2.1)).card : ℝ) = (T₁.card : ℝ) := by
      exact_mod_cast hcard_split
    have hmul := mul_le_mul_of_nonneg_left hsum_cast (show 0 ≤ (ρ / 6) * (S.card : ℝ) by positivity)
    have hmax := hT₁_max T₂ hT₂_mem
    dsimp only [Φ] at hmax
    linarith
  · by_contra hlt
    push Not at hlt
    let T₂ := T₁.filter (fun f => f.2.2 ≠ e.2.2)
    have hT₂_sub : T₂ ⊆ T₁ := Finset.filter_subset _ T₁
    have hT₂_mem : T₂ ∈ T.powerset := Finset.mem_powerset.mpr (hT₂_sub.trans hT₁_sub)
    have hcard_split : T₂.card + (T₁.filter (fun f => f.2.2 = e.2.2)).card = T₁.card := by
      have hsd : T₂ = T₁ \ (T₁.filter (fun f => f.2.2 = e.2.2)) := by
        ext f; simp only [T₂, Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hsd]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ T₁)
    have hA2_sub : A2 T₂ ⊆ (A2 T₁).erase e.2.2 := by
      intro x hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hf1, hfne⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_erase.mpr ⟨hfne, Finset.mem_image_of_mem _ hf1⟩
    have heA2 : e.2.2 ∈ A2 T₁ := Finset.mem_image_of_mem _ he
    have hA2_lt : (A2 T₂).card + 1 ≤ (A2 T₁).card := by
      have h1 := Finset.card_le_card hA2_sub
      have h2 := Finset.card_erase_add_one heA2
      omega
    have hA0_le : (A0 T₂).card ≤ (A0 T₁).card := Finset.card_le_card (Finset.image_subset_image hT₂_sub)
    have hA1_le : (A1 T₂).card ≤ (A1 T₁).card := Finset.card_le_card (Finset.image_subset_image hT₂_sub)
    have hsum_cast : ((A0 T₂).card : ℝ) + ((A1 T₂).card : ℝ) + ((A2 T₂).card : ℝ) + 1 ≤
        ((A0 T₁).card : ℝ) + ((A1 T₁).card : ℝ) + ((A2 T₁).card : ℝ) := by
      have : (A0 T₂).card + (A1 T₂).card + (A2 T₂).card + 1 ≤
          (A0 T₁).card + (A1 T₁).card + (A2 T₁).card := by omega
      exact_mod_cast this
    have hcard_cast : (T₂.card : ℝ) + ((T₁.filter (fun f => f.2.2 = e.2.2)).card : ℝ) = (T₁.card : ℝ) := by
      exact_mod_cast hcard_split
    have hmul := mul_le_mul_of_nonneg_left hsum_cast (show 0 ≤ (ρ / 6) * (S.card : ℝ) by positivity)
    have hmax := hT₁_max T₂ hT₂_mem
    dsimp only [Φ] at hmax
    linarith

theorem h1 :
    ∀ η₀ : ℝ, 0 < η₀ → ∀ S : Finset ℝ², ∀ T₀ : Finset (S × S × S),
      η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) →
      ∃ T₁ ⊆ T₀, (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card ∧
        (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₁,
          (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
          (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
          (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) := by
  intro η₀ hη₀ S T₀ hT₀ hdist
  let good (f : ↥S → Fin 3) (e : ↥S × ↥S × ↥S) : Prop :=
    f e.1 = 0 ∧ f e.2.1 = 1 ∧ f e.2.2 = 2
  have he_cnt : ∀ e ∈ T₀,
      Fintype.card (↥S → Fin 3) ≤
        27 * (Finset.univ.filter (fun f : ↥S → Fin 3 => good f e)).card := by
    intro e he
    obtain ⟨h01, h02, h12⟩ := hdist e he
    let P : Finset ℝ² := {(e.1 : ℝ²), (e.2.1 : ℝ²), (e.2.2 : ℝ²)}
    have hPW : P ⊆ S := by
      intro p hp
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact e.1.2
      · exact e.2.1.2
      · exact e.2.2.2
    have hPcard : P.card = 3 := by
      have h12' : (e.2.1 : ℝ²) ≠ (e.2.2 : ℝ²) := fun h => h12 (Subtype.ext h)
      have h01' : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := fun h => h01 (Subtype.ext h)
      have h02' : (e.1 : ℝ²) ≠ (e.2.2 : ℝ²) := fun h => h02 (Subtype.ext h)
      rw [Finset.card_insert_of_notMem (by simp [h01', h02']),
        Finset.card_insert_of_notMem (by simp [h12']), Finset.card_singleton]
    let ι : (↥(S \ P) → Fin 3) → (↥S → Fin 3) := fun g x =>
      if hx0 : x = e.1 then 0
      else if hx1 : x = e.2.1 then 1
      else if hx2 : x = e.2.2 then 2
      else g ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by
        simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hx0 (Subtype.ext h), fun h => hx1 (Subtype.ext h), fun h => hx2 (Subtype.ext h)⟩⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hnot : (y.1 : ℝ²) ∉ P := hy.2
      simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hx := congr_fun h ⟨y.1, hy.1⟩
      have hne0 : (⟨y.1, hy.1⟩ : ↥S) ≠ e.1 := fun heq => hnot.1 (congrArg Subtype.val heq)
      have hne1 : (⟨y.1, hy.1⟩ : ↥S) ≠ e.2.1 := fun heq => hnot.2.1 (congrArg Subtype.val heq)
      have hne2 : (⟨y.1, hy.1⟩ : ↥S) ≠ e.2.2 := fun heq => hnot.2.2 (congrArg Subtype.val heq)
      simp only [ι, dif_neg hne0, dif_neg hne1, dif_neg hne2] at hx
      exact hx
    have hgood : ∀ g : ↥(S \ P) → Fin 3, good (ι g) e := fun g =>
      ⟨by simp [ι], by simp [ι, h01.symm], by simp [ι, h02.symm, h12.symm]⟩
    have hsub : Finset.univ.image ι ⊆ Finset.univ.filter (fun f : ↥S → Fin 3 => good f e) := by
      intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood g⟩
    have hle : Fintype.card (↥(S \ P) → Fin 3) ≤
        (Finset.univ.filter (fun f : ↥S → Fin 3 => good f e)).card := by
      calc Fintype.card (↥(S \ P) → Fin 3)
          = (Finset.univ : Finset (↥(S \ P) → Fin 3)).card := Finset.card_univ.symm
        _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter (fun f : ↥S → Fin 3 => good f e)).card := Finset.card_le_card hsub
    have hadd : (S \ P).card + 3 = S.card := by
      rw [← hPcard]; exact Finset.card_sdiff_add_card_eq_card hPW
    have hcards : Fintype.card (↥S → Fin 3) = 27 * Fintype.card (↥(S \ P) → Fin 3) := by
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← hadd, pow_add]; norm_num; ring
    omega
  have hsum :
      T₀.card * Fintype.card (↥S → Fin 3) ≤
        ∑ f : ↥S → Fin 3, 27 * (T₀.filter (fun e => good f e)).card := by
    calc T₀.card * Fintype.card (↥S → Fin 3)
        = ∑ _e ∈ T₀, Fintype.card (↥S → Fin 3) := by simp
      _ ≤ ∑ e ∈ T₀, 27 * (Finset.univ.filter (fun f : ↥S → Fin 3 => good f e)).card :=
          Finset.sum_le_sum he_cnt
      _ = 27 * ∑ e ∈ T₀, (Finset.univ.filter (fun f : ↥S → Fin 3 => good f e)).card := by
          rw [Finset.mul_sum]
      _ = 27 * ∑ f ∈ (Finset.univ : Finset (↥S → Fin 3)), (T₀.filter (fun e => good f e)).card := by
          congr 1
          exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun e f => good f e)
      _ = ∑ f : ↥S → Fin 3, 27 * (T₀.filter (fun e => good f e)).card := by
          rw [Finset.mul_sum]
  have hex : ∃ f : ↥S → Fin 3, T₀.card ≤ 27 * (T₀.filter (fun e => good f e)).card := by
    by_contra h
    push Not at h
    have hlt : ∑ f : ↥S → Fin 3, 27 * (T₀.filter (fun e => good f e)).card <
        ∑ _f : ↥S → Fin 3, T₀.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => h f)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [mul_comm (Fintype.card _)] at hlt
    omega
  obtain ⟨c, hc⟩ := hex
  let T_rb := T₀.filter (fun e => good c e)
  have hT_rb_card : (η₀ / 27) * (S.card : ℝ) ^ 2 ≤ (T_rb.card : ℝ) := by
    have hcR : (T₀.card : ℝ) ≤ 27 * (T_rb.card : ℝ) := by exact_mod_cast hc
    linarith
  obtain ⟨T₁, hsub₁, hcard₁, hdeg₁⟩ := peel_core (by positivity : 0 < η₀ / 27) S T_rb hT_rb_card
  have hsubT : T₁ ⊆ T₀ := hsub₁.trans (Finset.filter_subset _ T₀)
  refine ⟨T₁, hsubT, by linarith, ⟨c, fun e he => (Finset.mem_filter.mp (hsub₁ he)).2⟩, ?_⟩
  intro e he
  obtain ⟨d1, d2, d3⟩ := hdeg₁ e he
  exact ⟨by linarith, by linarith, by linarith⟩

end ScratchR2H1R3H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2.H1 := ScratchR2H1R3H2R1H1.h1

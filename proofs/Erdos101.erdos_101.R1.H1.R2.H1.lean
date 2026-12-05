import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2
import Mathlib

/-!
# Pre-verified proof of PR #40105 H1 (`Erdos101.erdos_101.R1.H1.R2.H1`)
Credit: @DPS0340
-/

namespace Scratch40105H1

open EuclideanGeometry
open scoped Classical Finset

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma exists_rainbow_4_target {S T : Finset ℝ²} (hTS : T ⊆ S)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L) :
    ∃ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ T ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      ∃ B ⊆ A, A.card ≤ 256 * B.card ∧
        ∀ L ∈ B,
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1 := by
  let part (f : ↥S → Fin 4) (i : Fin 4) : Finset ℝ² :=
    S.filter (fun p => ∃ h : p ∈ S, f ⟨p, h⟩ = i)
  let part0 (f : ↥S → Fin 4) : Finset ℝ² :=
    T.filter (fun p => ∃ h : p ∈ S, f ⟨p, h⟩ = 0)
  let good (f : ↥S → Fin 4) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ((part0 f).filter (fun p => p ∈ L)).card = 1 ∧
    ((part f 1).filter (fun p => p ∈ L)).card = 1 ∧
    ((part f 2).filter (fun p => p ∈ L)).card = 1 ∧
    ((part f 3).filter (fun p => p ∈ L)).card = 1
  have hL_cnt : ∀ L ∈ A,
      Fintype.card (↥S → Fin 4) ≤
        256 * (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card := by
    intro L hL
    obtain ⟨hL4, p0, hp0T, hp0L⟩ := hA L hL
    let P := S.filter (fun p => p ∈ L)
    have hPsub : P ⊆ S := Finset.filter_subset _ S
    have hPcard : P.card = 4 := four_points hL4
    have hp0P : p0 ∈ P := Finset.mem_filter.mpr ⟨hTS hp0T, hp0L⟩
    have hPcard' : Fintype.card ↥P = Fintype.card (Fin 4) := by
      rw [Fintype.card_coe, hPcard, Fintype.card_fin]
    let e0 : Fin 4 ≃ ↥P := (Fintype.equivOfCardEq hPcard').symm
    let e : Fin 4 ≃ ↥P := (Equiv.swap (0 : Fin 4) (e0.symm ⟨p0, hp0P⟩)).trans e0
    have he0 : e 0 = ⟨p0, hp0P⟩ := by
      simp [e]
    let ι : (↥(S \ P) → Fin 4) → (↥S → Fin 4) := fun g x =>
      if hx : (x : ℝ²) ∈ P then e.symm ⟨x, hx⟩
      else g ⟨x, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hx := congr_fun h ⟨y.1, hy.1⟩
      simp only [ι, dif_neg hy.2] at hx
      exact hx
    have hgood : ∀ g : ↥(S \ P) → Fin 4, good (ι g) L := by
      intro g
      have hcard0 : ((part0 (ι g)).filter (fun p => p ∈ L)).card = 1 := by
        have heq : (part0 (ι g)).filter (fun p => p ∈ L) = {p0} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_singleton, part0]
          constructor
          · rintro ⟨⟨hqT, hqS, hfq⟩, hqL⟩
            have hqP : q ∈ P := Finset.mem_filter.mpr ⟨hqS, hqL⟩
            simp only [ι, dif_pos hqP] at hfq
            have hqe : (⟨q, hqP⟩ : ↥P) = ⟨p0, hp0P⟩ := by
              rw [← he0, ← hfq, Equiv.apply_symm_apply]
            exact congrArg Subtype.val hqe
          · rintro rfl
            refine ⟨⟨hp0T, hTS hp0T, ?_⟩, hp0L⟩
            simp only [ι, dif_pos hp0P]
            rw [← he0]
            exact e.symm_apply_apply 0
        rw [heq, Finset.card_singleton]
      have hcard_i : ∀ i : Fin 4, ((part (ι g) i).filter (fun p => p ∈ L)).card = 1 := by
        intro i
        have heq : (part (ι g) i).filter (fun p => p ∈ L) = {(e i : ℝ²)} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_singleton, part]
          constructor
          · rintro ⟨⟨hqS, _, hfq⟩, hqL⟩
            have hqP : q ∈ P := Finset.mem_filter.mpr ⟨hqS, hqL⟩
            simp only [ι, dif_pos hqP] at hfq
            have hqe : (⟨q, hqP⟩ : ↥P) = e i := by
              rw [← hfq, Equiv.apply_symm_apply]
            exact congrArg Subtype.val hqe
          · rintro rfl
            have hmemP : (e i : ℝ²) ∈ P := (e i).2
            obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hmemP
            refine ⟨⟨hqS, hqS, ?_⟩, hqL⟩
            simp only [ι, dif_pos hmemP]
            exact e.symm_apply_apply i
        rw [heq, Finset.card_singleton]
      exact ⟨hcard0, hcard_i 1, hcard_i 2, hcard_i 3⟩
    have hsub : Finset.univ.image ι ⊆ Finset.univ.filter (fun f : ↥S → Fin 4 => good f L) := by
      intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood g⟩
    have hle : Fintype.card (↥(S \ P) → Fin 4) ≤
        (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card := by
      calc Fintype.card (↥(S \ P) → Fin 4)
          = (Finset.univ : Finset (↥(S \ P) → Fin 4)).card := (Finset.card_univ).symm
        _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card := Finset.card_le_card hsub
    have hadd : (S \ P).card + 4 = S.card := by
      rw [← hPcard]
      exact Finset.card_sdiff_add_card_eq_card hPsub
    have hcards : Fintype.card (↥S → Fin 4) = 256 * Fintype.card (↥(S \ P) → Fin 4) := by
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← hadd, pow_add]
      norm_num
      ring
    omega
  have hsum :
      A.card * Fintype.card (↥S → Fin 4) ≤
        ∑ f : ↥S → Fin 4, 256 * (A.filter (fun L => good f L)).card := by
    calc A.card * Fintype.card (↥S → Fin 4)
        = ∑ _L ∈ A, Fintype.card (↥S → Fin 4) := by simp
      _ ≤ ∑ L ∈ A, 256 * (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card :=
          Finset.sum_le_sum fun L hL => hL_cnt L hL
      _ = 256 * ∑ L ∈ A, (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card := by
          rw [Finset.mul_sum]
      _ = 256 * ∑ f ∈ (Finset.univ : Finset (↥S → Fin 4)), (A.filter (fun L => good f L)).card := by
          congr 1
          exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L f => good f L)
      _ = ∑ f : ↥S → Fin 4, 256 * (A.filter (fun L => good f L)).card := by
          rw [Finset.mul_sum]
  have hex : ∃ f : ↥S → Fin 4, A.card ≤ 256 * (A.filter (fun L => good f L)).card := by
    by_contra h
    push Not at h
    have hlt : ∑ f : ↥S → Fin 4, 256 * (A.filter (fun L => good f L)).card <
        ∑ _f : ↥S → Fin 4, A.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => h f)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [mul_comm (Fintype.card _)] at hlt
    omega
  obtain ⟨f, hf⟩ := hex
  have hpart0_sub : part0 f ⊆ part f 0 := by
    intro p hp
    obtain ⟨hpT, h⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hTS hpT, h⟩
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (part f i) (part f j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hp2
    exact hij (h1.symm.trans h2)
  refine ⟨part0 f, part f 1, part f 2, part f 3,
    Finset.filter_subset _ T, Finset.filter_subset _ S,
    Finset.filter_subset _ S, Finset.filter_subset _ S,
    (hdisj 0 1 (by decide)).mono_left hpart0_sub,
    (hdisj 0 2 (by decide)).mono_left hpart0_sub,
    (hdisj 0 3 (by decide)).mono_left hpart0_sub,
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide),
    A.filter (fun L => good f L), Finset.filter_subset _ A, hf, ?_⟩
  intro L hL
  exact (Finset.mem_filter.mp hL).2

theorem h1 :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L) →
        ∃ V0 V1 V2 V3 : Finset ℝ², V0 ⊆ T ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
          Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
          Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
          ∃ B ⊆ A, η * (S.card : ℝ) ^ 2 ≤ B.card ∧
            ∀ L ∈ B, (V0.filter (fun p => p ∈ L)).card = 1 ∧
              (V1.filter (fun p => p ∈ L)).card = 1 ∧
              (V2.filter (fun p => p ∈ L)).card = 1 ∧
              (V3.filter (fun p => p ∈ L)).card = 1 := by
  intro δ hδ
  refine ⟨δ / 256, by positivity, 0, ?_⟩
  intro S T _ hTS _ A hAcard hA
  obtain ⟨V0, V1, V2, V3, h0, h1, h2, h3, hd01, hd02, hd03, hd12, hd13, hd23,
    B, hBA, hBcard, hBrainbow⟩ := exists_rainbow_4_target hTS hA
  refine ⟨V0, V1, V2, V3, h0, h1, h2, h3, hd01, hd02, hd03, hd12, hd13, hd23, B, hBA, ?_, hBrainbow⟩
  have hBcardR : (A.card : ℝ) ≤ 256 * (B.card : ℝ) := by exact_mod_cast hBcard
  linarith

end Scratch40105H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2.H1 := Scratch40105H1.h1

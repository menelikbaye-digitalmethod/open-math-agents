import OMAReductions.R_Erdos101_erdos_101_R4
import Mathlib

/-!
# Pre-verified proof of PR #40595 H1 (`Erdos101.erdos_101.R4.H1`)
Credit: @DPS0340
-/

namespace Scratch40595H1

open EuclideanGeometry
open scoped Classical Finset

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma exists_rainbow_4 {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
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
  let good (f : ↥S → Fin 4) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ((part f 0).filter (fun p => p ∈ L)).card = 1 ∧
    ((part f 1).filter (fun p => p ∈ L)).card = 1 ∧
    ((part f 2).filter (fun p => p ∈ L)).card = 1 ∧
    ((part f 3).filter (fun p => p ∈ L)).card = 1
  have hL_cnt : ∀ L ∈ A,
      Fintype.card (↥S → Fin 4) ≤
        256 * (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card := by
    intro L hL
    let P := S.filter (fun p => p ∈ L)
    have hPsub : P ⊆ S := Finset.filter_subset _ S
    have hPcard : P.card = 4 := four_points (hA L hL)
    have hPcard' : Fintype.card ↥P = Fintype.card (Fin 4) := by
      rw [Fintype.card_coe, hPcard, Fintype.card_fin]
    let e : Fin 4 ≃ ↥P := (Fintype.equivOfCardEq hPcard').symm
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
      exact ⟨hcard_i 0, hcard_i 1, hcard_i 2, hcard_i 3⟩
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
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (part f i) (part f j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hp2
    exact hij (h1.symm.trans h2)
  refine ⟨part f 0, part f 1, part f 2, part f 3,
    Finset.filter_subset _ S, Finset.filter_subset _ S,
    Finset.filter_subset _ S, Finset.filter_subset _ S,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide),
    A.filter (fun L => good f L), Finset.filter_subset _ A, hf, ?_⟩
  intro L hL
  exact (Finset.mem_filter.mp hL).2

theorem h1 :
    ∀ τ : ℝ, 0 < τ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
        (∀ p ∈ V, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * (V.card : ℝ) ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        ∃ V0 V1 V2 V3 : Finset ℝ²,
          V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V ∧
          Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
          Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
          ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ^ 2 ≤ A.card ∧
            (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
              (V0.filter (fun p => p ∈ L)).card = 1 ∧
              (V1.filter (fun p => p ∈ L)).card = 1 ∧
              (V2.filter (fun p => p ∈ L)).card = 1 ∧
              (V3.filter (fun p => p ∈ L)).card = 1) ∧
            ∀ p ∈ V0 ∪ V1 ∪ V2 ∪ V3, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card := by
  intro τ hτ
  let η : ℝ := τ / 2048
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, 0, ?_⟩
  intro V _ _ hdeg
  let hfin := four_lines_finite V
  let Aall := hfin.toFinset
  have hAall_mem : ∀ L ∈ Aall, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL =>
    hfin.mem_toFinset.mp hL
  -- Step 1: Double count incidences to get |Aall| ≥ (τ / 4) |V|^2
  have hAall_card : τ * (V.card : ℝ) ^ 2 ≤ 4 * (Aall.card : ℝ) := by
    have hdeg_all : ∀ p ∈ V, τ * (V.card : ℝ) ≤ ((Aall.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hp
      obtain ⟨Ap, hAp_card, hAp⟩ := hdeg p hp
      have hsub : Ap ⊆ Aall.filter (fun L => p ∈ L) := by
        intro L hL
        exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (hAp L hL).2, (hAp L hL).1⟩
      have hle : (Ap.card : ℝ) ≤ ((Aall.filter (fun L => p ∈ L)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      linarith
    have hsum_lb : τ * (V.card : ℝ) ^ 2 ≤
        ∑ p ∈ V, ((Aall.filter (fun L => p ∈ L)).card : ℝ) := by
      calc τ * (V.card : ℝ) ^ 2
          = ∑ _p ∈ V, τ * (V.card : ℝ) := by simp [sq]; ring
        _ ≤ ∑ p ∈ V, ((Aall.filter (fun L => p ∈ L)).card : ℝ) :=
            Finset.sum_le_sum fun p hp => hdeg_all p hp
    have hcount_nat :
        (∑ L ∈ Aall, (V.filter (fun p => p ∈ L)).card) =
          ∑ p ∈ V, (Aall.filter (fun L => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
    have hfour_nat : (∑ L ∈ Aall, (V.filter (fun p => p ∈ L)).card) = 4 * Aall.card := by
      have hc : ∀ L ∈ Aall, (V.filter (fun p => p ∈ L)).card = 4 := fun L hL =>
        four_points (hAall_mem L hL)
      rw [Finset.sum_congr rfl hc]
      simp [mul_comm]
    have hcount_real :
        (∑ p ∈ V, ((Aall.filter (fun L => p ∈ L)).card : ℝ)) = 4 * (Aall.card : ℝ) := by
      have hnat : (∑ p ∈ V, (Aall.filter (fun L => p ∈ L)).card) = 4 * Aall.card :=
        hcount_nat.symm.trans hfour_nat
      exact_mod_cast hnat
    linarith
  -- Step 2: Extract 4-partite rainbow subconfiguration with |B| ≥ 2 η |V|^2
  obtain ⟨U0, U1, U2, U3, hU0, hU1, hU2, hU3, hd01, hd02, hd03, hd12, hd13, hd23,
    B, hBA, hBcard, hBrainbow⟩ := exists_rainbow_4 hAall_mem
  have hBcard_real : 2 * η * (V.card : ℝ) ^ 2 ≤ (B.card : ℝ) := by
    have hBnat : (Aall.card : ℝ) ≤ 256 * (B.card : ℝ) := by exact_mod_cast hBcard
    dsimp [η]
    linarith
  -- Step 3: Minimum-degree core pruning inside U = U0 ∪ U1 ∪ U2 ∪ U3
  let U := U0 ∪ U1 ∪ U2 ∪ U3
  have hUV : U ⊆ V := by
    intro p hp
    simp only [U, Finset.mem_union] at hp
    rcases hp with ((hp | hp) | hp) | hp
    · exact hU0 hp
    · exact hU1 hp
    · exact hU2 hp
    · exact hU3 hp
  have hL_in_U : ∀ L ∈ B, V.filter (fun p => p ∈ L) ⊆ U := by
    intro L hL
    have hUVflt : U.filter (fun p => p ∈ L) ⊆ V.filter (fun p => p ∈ L) := by
      intro p hp
      obtain ⟨hpU, hpL⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hUV hpU, hpL⟩
    have hfilt_union : U.filter (fun p => p ∈ L) =
        ((U0.filter (fun p => p ∈ L) ∪ U1.filter (fun p => p ∈ L)) ∪
          U2.filter (fun p => p ∈ L)) ∪ U3.filter (fun p => p ∈ L) := by
      ext p
      simp only [U, Finset.mem_filter, Finset.mem_union]
      tauto
    have hdf : ∀ {X Y : Finset ℝ²}, Disjoint X Y →
        Disjoint (X.filter (fun p => p ∈ L)) (Y.filter (fun p => p ∈ L)) := fun h =>
      h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcardU : (U.filter (fun p => p ∈ L)).card = 4 := by
      rw [hfilt_union]
      have hd_01 : Disjoint (U0.filter (fun p => p ∈ L)) (U1.filter (fun p => p ∈ L)) := hdf hd01
      have hd_01_2 : Disjoint (U0.filter (fun p => p ∈ L) ∪ U1.filter (fun p => p ∈ L))
          (U2.filter (fun p => p ∈ L)) := Finset.disjoint_union_left.mpr ⟨hdf hd02, hdf hd12⟩
      have hd_012_3 : Disjoint ((U0.filter (fun p => p ∈ L) ∪ U1.filter (fun p => p ∈ L)) ∪
          U2.filter (fun p => p ∈ L)) (U3.filter (fun p => p ∈ L)) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdf hd03, hdf hd13⟩, hdf hd23⟩
      rw [Finset.card_union_of_disjoint hd_012_3, Finset.card_union_of_disjoint hd_01_2,
        Finset.card_union_of_disjoint hd_01]
      obtain ⟨c0, c1, c2, c3⟩ := hBrainbow L hL
      omega
    have hcardV : (V.filter (fun p => p ∈ L)).card = 4 := four_points (hAall_mem L (hBA hL))
    have heq : U.filter (fun p => p ∈ L) = V.filter (fun p => p ∈ L) :=
      Finset.eq_of_subset_of_card_le hUVflt (by omega)
    rw [← heq]
    exact Finset.filter_subset _ U
  let Aind (S : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
    B.filter (fun L => V.filter (fun p => p ∈ L) ⊆ S)
  let valid (S : Finset ℝ²) : Prop :=
    η * (V.card : ℝ) ^ 2 ≤ (Aind S).card - η * (V.card : ℝ) * (S.card : ℝ)
  have hAindU : Aind U = B := by
    ext L
    simp only [Aind, Finset.mem_filter, and_iff_left_iff_imp]
    exact hL_in_U L
  have hvalidU : valid U := by
    dsimp [valid]
    rw [hAindU]
    have hUleV : (U.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast Finset.card_le_card hUV
    have hmul : η * (V.card : ℝ) * (U.card : ℝ) ≤ η * (V.card : ℝ) ^ 2 := by
      have h0 : 0 ≤ η * (V.card : ℝ) := by positivity
      calc η * (V.card : ℝ) * (U.card : ℝ)
          ≤ η * (V.card : ℝ) * (V.card : ℝ) := mul_le_mul_of_nonneg_left hUleV h0
        _ = η * (V.card : ℝ) ^ 2 := by ring
    linarith
  let C := U.powerset.filter valid
  have hCne : C.Nonempty := ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self U, hvalidU⟩⟩
  obtain ⟨S, hSC, hSmin⟩ := Finset.exists_min_image C Finset.card hCne
  obtain ⟨hSU_pow, hSvalid⟩ := Finset.mem_filter.mp hSC
  have hSU : S ⊆ U := Finset.mem_powerset.mp hSU_pow
  let V0 := U0 ∩ S
  let V1 := U1 ∩ S
  let V2 := U2 ∩ S
  let V3 := U3 ∩ S
  let A := Aind S
  have hV_union : V0 ∪ V1 ∪ V2 ∪ V3 = S := by
    ext p
    simp only [V0, V1, V2, V3, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
    · intro hpS
      have hpU : p ∈ U := hSU hpS
      simp only [U, Finset.mem_union] at hpU
      rcases hpU with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl ⟨h, hpS⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h, hpS⟩))
      · exact Or.inl (Or.inr ⟨h, hpS⟩)
      · exact Or.inr ⟨h, hpS⟩
  have hfilt_eq : ∀ {Xi : Finset ℝ²} {L : AffineSubspace ℝ ℝ²},
      Xi ⊆ V → L ∈ A → (Xi ∩ S).filter (fun p => p ∈ L) = Xi.filter (fun p => p ∈ L) := by
    intro Xi L hXiV hLA
    have hLsub : V.filter (fun p => p ∈ L) ⊆ S := (Finset.mem_filter.mp hLA).2
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hpX, _⟩, hpL⟩
      exact ⟨hpX, hpL⟩
    · rintro ⟨hpX, hpL⟩
      exact ⟨⟨hpX, hLsub (Finset.mem_filter.mpr ⟨hXiV hpX, hpL⟩)⟩, hpL⟩
  refine ⟨V0, V1, V2, V3,
    Finset.inter_subset_left.trans hU0, Finset.inter_subset_left.trans hU1,
    Finset.inter_subset_left.trans hU2, Finset.inter_subset_left.trans hU3,
    hd01.mono Finset.inter_subset_left Finset.inter_subset_left,
    hd02.mono Finset.inter_subset_left Finset.inter_subset_left,
    hd03.mono Finset.inter_subset_left Finset.inter_subset_left,
    hd12.mono Finset.inter_subset_left Finset.inter_subset_left,
    hd13.mono Finset.inter_subset_left Finset.inter_subset_left,
    hd23.mono Finset.inter_subset_left Finset.inter_subset_left,
    A, ?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ η * (V.card : ℝ) * (S.card : ℝ) := by positivity
    dsimp [valid, A] at hSvalid ⊢
    linarith
  · intro L hLA
    have hLB : L ∈ B := (Finset.mem_filter.mp hLA).1
    obtain ⟨c0, c1, c2, c3⟩ := hBrainbow L hLB
    refine ⟨hAall_mem L (hBA hLB), ?_, ?_, ?_, ?_⟩
    · rw [hfilt_eq hU0 hLA]; exact c0
    · rw [hfilt_eq hU1 hLA]; exact c1
    · rw [hfilt_eq hU2 hLA]; exact c2
    · rw [hfilt_eq hU3 hLA]; exact c3
  · rw [hV_union]
    intro p hpS
    by_contra hlt
    push Not at hlt
    let S' := S.erase p
    have hS'U : S' ⊆ U := (Finset.erase_subset p S).trans hSU
    have hS'card_nat : S'.card + 1 = S.card := by
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨p, hpS⟩
      rw [Finset.card_erase_of_mem hpS]
      omega
    have hS'card_real : (S'.card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hS'card_nat
    have hAsub : A ⊆ Aind S' ∪ A.filter (fun L => p ∈ L) := by
      intro L hLA
      by_cases hpL : p ∈ L
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLA, hpL⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hLA).1, ?_⟩)
        intro q hq
        have hqS : q ∈ S := (Finset.mem_filter.mp hLA).2 hq
        have hqL : q ∈ L := (Finset.mem_filter.mp hq).2
        have hqp : q ≠ p := fun heq => hpL (heq ▸ hqL)
        exact Finset.mem_erase.mpr ⟨hqp, hqS⟩
    have hAcard_le : A.card ≤ (Aind S').card + (A.filter (fun L => p ∈ L)).card :=
      (Finset.card_le_card hAsub).trans (Finset.card_union_le _ _)
    have hAcard_real : (A.card : ℝ) ≤ (Aind S').card + (A.filter (fun L => p ∈ L)).card := by
      exact_mod_cast hAcard_le
    have hvalidS' : valid S' := by
      dsimp [valid] at hSvalid ⊢
      dsimp [A] at hAcard_real hlt
      nlinarith
    have hS'C : S' ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'U, hvalidS'⟩
    have hmin_le : S.card ≤ S'.card := hSmin S' hS'C
    omega

end Scratch40595H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4.H1 := Scratch40595H1.h1

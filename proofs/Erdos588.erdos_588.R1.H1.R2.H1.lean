import OMAReductions.R_Erdos588_erdos_588_R1_H1_R2
import Mathlib

-- Step Erdos588.erdos_588.R1.H1.R2.H1: hypothesis H1 of reduction Erdos588.erdos_588.R1.H1.R2
-- Credit: @MykhailoDmytriakha
-- Adapted from proofs/Erdos101.erdos_101.R2.H1.R2.H1.lean (Apache-2.0; added in commit 6513ce9066); about 45% of its
-- long lines are shared with that file.
-- Changes: lines have k points (k >= 4) instead of 4; the random colouring uses 5 colours (the four
-- parts and a discard colour), a fixed colouring of the k points of a line (one point per part, the
-- other k - 4 discarded) is extended freely, so the rainbow share is at least 5^(-k).

/-!
# Rainbow extraction for k-point lines by a random five-colouring
-/

namespace Scratch588R1H1R2H1

open EuclideanGeometry
open scoped Classical Finset

private lemma k_lines_finite (k : ℕ) (S : Finset ℝ²) :
    (linesWithPointsFor k (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma k_points {k : ℕ} {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = k := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

/-- Colour of the `j`-th point of a line: the first four get the four part colours,
the rest get the discard colour `4`. -/
private def col (k : ℕ) (j : Fin k) : Fin 5 :=
  if h : j.val < 4 then ⟨j.val, by omega⟩ else 4

private lemma exists_rainbow_k {k : ℕ} (hk : 4 ≤ k) {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor k (S : Set ℝ²)) :
    ∃ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      ∃ B ⊆ A, A.card ≤ 5 ^ k * B.card ∧
        ∀ L ∈ B,
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1 := by
  let part (f : ↥S → Fin 5) (i : Fin 5) : Finset ℝ² :=
    S.filter (fun p => ∃ h : p ∈ S, f ⟨p, h⟩ = i)
  let good (f : ↥S → Fin 5) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ((part f 0).filter (fun p => p ∈ L)).card = 1 ∧
    ((part f 1).filter (fun p => p ∈ L)).card = 1 ∧
    ((part f 2).filter (fun p => p ∈ L)).card = 1 ∧
    ((part f 3).filter (fun p => p ∈ L)).card = 1
  have hL_cnt : ∀ L ∈ A,
      Fintype.card (↥S → Fin 5) ≤
        5 ^ k * (Finset.univ.filter (fun f : ↥S → Fin 5 => good f L)).card := by
    intro L hL
    let P := S.filter (fun p => p ∈ L)
    have hPsub : P ⊆ S := Finset.filter_subset _ S
    have hPcard : P.card = k := k_points (hA L hL)
    have hPcard' : Fintype.card ↥P = Fintype.card (Fin k) := by
      rw [Fintype.card_coe, hPcard, Fintype.card_fin]
    let e : Fin k ≃ ↥P := (Fintype.equivOfCardEq hPcard').symm
    let ι : (↥(S \ P) → Fin 5) → (↥S → Fin 5) := fun g x =>
      if hx : (x : ℝ²) ∈ P then col k (e.symm ⟨x, hx⟩)
      else g ⟨x, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hx := congr_fun h ⟨y.1, hy.1⟩
      simp only [ι, dif_neg hy.2] at hx
      exact hx
    have hgood : ∀ g : ↥(S \ P) → Fin 5, good (ι g) L := by
      intro g
      have hcard_i : ∀ (i : Fin 5) (hi : i.val < 4),
          ((part (ι g) i).filter (fun p => p ∈ L)).card = 1 := by
        intro i hi
        let j : Fin k := ⟨i.val, by omega⟩
        have hcj : col k j = i := by
          simp only [col, j, dif_pos hi]
        have heq : (part (ι g) i).filter (fun p => p ∈ L) = {(e j : ℝ²)} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_singleton, part]
          constructor
          · rintro ⟨⟨hqS, _, hfq⟩, hqL⟩
            have hqP : q ∈ P := Finset.mem_filter.mpr ⟨hqS, hqL⟩
            simp only [ι, dif_pos hqP] at hfq
            have hjj : e.symm ⟨q, hqP⟩ = j := by
              apply Fin.ext
              by_cases h4 : (e.symm ⟨q, hqP⟩).val < 4
              · have : col k (e.symm ⟨q, hqP⟩) = ⟨(e.symm ⟨q, hqP⟩).val, by omega⟩ := by
                  simp only [col, dif_pos h4]
                rw [this] at hfq
                have := congrArg Fin.val hfq
                simpa [j] using this
              · have : col k (e.symm ⟨q, hqP⟩) = 4 := by
                  simp only [col, dif_neg h4]
                rw [this] at hfq
                have := congrArg Fin.val hfq
                simp at this
                omega
            have hqe : (⟨q, hqP⟩ : ↥P) = e j := by
              rw [← hjj, Equiv.apply_symm_apply]
            exact congrArg Subtype.val hqe
          · rintro rfl
            have hmemP : (e j : ℝ²) ∈ P := (e j).2
            obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hmemP
            refine ⟨⟨hqS, hqS, ?_⟩, hqL⟩
            simp only [ι, dif_pos hmemP]
            have : (⟨(e j : ℝ²), hmemP⟩ : ↥P) = e j := rfl
            rw [this, e.symm_apply_apply]
            exact hcj
        rw [heq, Finset.card_singleton]
      exact ⟨hcard_i 0 (by decide), hcard_i 1 (by decide), hcard_i 2 (by decide),
        hcard_i 3 (by decide)⟩
    have hsub : Finset.univ.image ι ⊆ Finset.univ.filter (fun f : ↥S → Fin 5 => good f L) := by
      intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood g⟩
    have hle : Fintype.card (↥(S \ P) → Fin 5) ≤
        (Finset.univ.filter (fun f : ↥S → Fin 5 => good f L)).card := by
      calc Fintype.card (↥(S \ P) → Fin 5)
          = (Finset.univ : Finset (↥(S \ P) → Fin 5)).card := (Finset.card_univ).symm
        _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter (fun f : ↥S → Fin 5 => good f L)).card := Finset.card_le_card hsub
    have hadd : (S \ P).card + k = S.card := by
      rw [← hPcard]
      exact Finset.card_sdiff_add_card_eq_card hPsub
    have hcards : Fintype.card (↥S → Fin 5) = 5 ^ k * Fintype.card (↥(S \ P) → Fin 5) := by
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← hadd, pow_add]
      ring
    rw [hcards]
    exact Nat.mul_le_mul_left _ hle
  have hsum :
      A.card * Fintype.card (↥S → Fin 5) ≤
        ∑ f : ↥S → Fin 5, 5 ^ k * (A.filter (fun L => good f L)).card := by
    calc A.card * Fintype.card (↥S → Fin 5)
        = ∑ _L ∈ A, Fintype.card (↥S → Fin 5) := by simp
      _ ≤ ∑ L ∈ A, 5 ^ k * (Finset.univ.filter (fun f : ↥S → Fin 5 => good f L)).card :=
          Finset.sum_le_sum fun L hL => hL_cnt L hL
      _ = 5 ^ k * ∑ L ∈ A, (Finset.univ.filter (fun f : ↥S → Fin 5 => good f L)).card := by
          rw [Finset.mul_sum]
      _ = 5 ^ k * ∑ f ∈ (Finset.univ : Finset (↥S → Fin 5)), (A.filter (fun L => good f L)).card := by
          congr 1
          exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L f => good f L)
      _ = ∑ f : ↥S → Fin 5, 5 ^ k * (A.filter (fun L => good f L)).card := by
          rw [Finset.mul_sum]
  have hex : ∃ f : ↥S → Fin 5, A.card ≤ 5 ^ k * (A.filter (fun L => good f L)).card := by
    by_contra h
    push Not at h
    have hlt : ∑ f : ↥S → Fin 5, 5 ^ k * (A.filter (fun L => good f L)).card <
        ∑ _f : ↥S → Fin 5, A.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => h f)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [mul_comm (Fintype.card _)] at hlt
    omega
  obtain ⟨f, hf⟩ := hex
  have hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (part f i) (part f j) := by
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
    ∀ k : ℕ, 4 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
      ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor (k + 1) (S : Set ℝ²) →
      δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor k (S : Set ℝ²)).ncard →
      ∃ V0 V1 V2 V3 : Finset ℝ²,
        V0 ⊆ S ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
        Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
        Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
        ∃ A : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A.card ∧
          ∀ L ∈ A, L ∈ linesWithPointsFor k (S : Set ℝ²) ∧
            (V0.filter (fun p => p ∈ L)).card = 1 ∧
            (V1.filter (fun p => p ∈ L)).card = 1 ∧
            (V2.filter (fun p => p ∈ L)).card = 1 ∧
            (V3.filter (fun p => p ∈ L)).card = 1 := by
  intro k hk δ hδ
  refine ⟨δ / 5 ^ k, by positivity, 0, ?_⟩
  intro S _ _ hnc
  let hfin := k_lines_finite k S
  let Aall := hfin.toFinset
  have hnc_eq : (linesWithPointsFor k (S : Set ℝ²)).ncard = Aall.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have hAall_mem : ∀ L ∈ Aall, L ∈ linesWithPointsFor k (S : Set ℝ²) := fun L hL =>
    hfin.mem_toFinset.mp hL
  obtain ⟨V0, V1, V2, V3, h0, h1, h2, h3, hd01, hd02, hd03, hd12, hd13, hd23,
    B, hBA, hBcard, hBrainbow⟩ := exists_rainbow_k hk hAall_mem
  refine ⟨V0, V1, V2, V3, h0, h1, h2, h3, hd01, hd02, hd03, hd12, hd13, hd23, B, ?_, ?_⟩
  · rw [hnc_eq] at hnc
    have hBcardR : (Aall.card : ℝ) ≤ 5 ^ k * (B.card : ℝ) := by exact_mod_cast hBcard
    have hpos : (0 : ℝ) < 5 ^ k := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith
  · intro L hL
    exact ⟨hAall_mem L (hBA hL), hBrainbow L hL⟩

end Scratch588R1H1R2H1

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R1_H1_R2.H1 := Scratch588R1H1R2H1.h1

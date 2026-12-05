import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3
import Mathlib

/-!
# Rainbow Incidence Linear-Part-Size & Cauchy-Schwarz Cherry Energy Bounds
-/

-- Credit: @DPS0340

namespace Scratch101RainbowCS

open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma card_le_mul_of_rainbow
    {V0 V1 : Finset ℝ²} (hdisj : Disjoint V0 V1)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hrainbow : ∀ L ∈ A, (V0.filter (fun p => p ∈ L)).card = 1 ∧
      (V1.filter (fun p => p ∈ L)).card = 1)
    (huniq : ∀ L1 ∈ A, ∀ L2 ∈ A, ∀ p q : ℝ², p ≠ q →
      p ∈ L1 → q ∈ L1 → p ∈ L2 → q ∈ L2 → L1 = L2) :
    A.card ≤ V0.card * V1.card := by
  have hex0 : ∀ L ∈ A, ∃ p ∈ V0, p ∈ L := fun L hL => by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [(hrainbow L hL).1]; norm_num)
    exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hex1 : ∀ L ∈ A, ∃ q ∈ V1, q ∈ L := fun L hL => by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [(hrainbow L hL).2]; norm_num)
    exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  let f : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
    if hL : L ∈ A then ((hex0 L hL).choose, (hex1 L hL).choose) else (0, 0)
  have hmaps : (A : Set (AffineSubspace ℝ ℝ²)).MapsTo f ((V0 ×ˢ V1 : Finset (ℝ² × ℝ²)) : Set (ℝ² × ℝ²)) := by
    intro L hL
    have hLA : L ∈ A := Finset.mem_coe.mp hL
    simp only [f, dif_pos hLA, Finset.mem_coe, Finset.mem_product]
    exact ⟨(hex0 L hLA).choose_spec.1, (hex1 L hLA).choose_spec.1⟩
  have hinj : (A : Set (AffineSubspace ℝ ℝ²)).InjOn f := by
    intro L1 hL1 L2 hL2 heq
    have h1 : L1 ∈ A := Finset.mem_coe.mp hL1
    have h2 : L2 ∈ A := Finset.mem_coe.mp hL2
    simp only [f, dif_pos h1, dif_pos h2, Prod.mk.injEq] at heq
    set p := (hex0 L1 h1).choose
    set q := (hex1 L1 h1).choose
    have hp0 : p ∈ V0 ∧ p ∈ L1 := (hex0 L1 h1).choose_spec
    have hq1 : q ∈ V1 ∧ q ∈ L1 := (hex1 L1 h1).choose_spec
    have hpL2 : p ∈ L2 := heq.1 ▸ (hex0 L2 h2).choose_spec.2
    have hqL2 : q ∈ L2 := heq.2 ▸ (hex1 L2 h2).choose_spec.2
    have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hdisj hp0.1 (h ▸ hq1.1)
    exact huniq L1 h1 L2 h2 p q hpq hp0.2 hq1.2 hpL2 hqL2
  calc
    A.card ≤ (V0 ×ˢ V1).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = V0.card * V1.card := Finset.card_product V0 V1

private lemma sum_deg_eq_card
    {W : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hone : ∀ L ∈ A, (W.filter (fun p => p ∈ L)).card = 1) :
    ∑ p ∈ W, (A.filter (fun L => p ∈ L)).card = A.card := by
  have h1 : ∀ p ∈ W, (A.filter (fun L => p ∈ L)).card =
      ∑ L ∈ A, if p ∈ L then 1 else 0 := fun p _ => by
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ L ∈ A, (∑ p ∈ W, if p ∈ L then 1 else 0) = 1 := fun L hL => by
    rw [← Finset.card_filter]
    exact hone L hL
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]

theorem h1_rainbow_cs :
    ∀ η : ℝ, 0 < η → ∀ V V0 V1 : Finset ℝ²,
      V0 ⊆ V → V1 ⊆ V → Disjoint V0 V1 →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        η * (V.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1) →
        (∀ L1 ∈ A, ∀ L2 ∈ A, ∀ p q : ℝ², p ≠ q →
          p ∈ L1 → q ∈ L1 → p ∈ L2 → q ∈ L2 → L1 = L2) →
        η * (V.card : ℝ) ≤ V0.card ∧
        η * (V.card : ℝ) ≤ V1.card ∧
        η ^ 2 * (V.card : ℝ) ^ 3 ≤
          ∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := by
  intro η hη V V0 V1 hV0 hV1 hdisj A hA hrainbow huniq
  rcases Nat.eq_zero_or_pos V.card with hVzero | hVpos
  · have hV0z : V0.card = 0 := Nat.eq_zero_of_le_zero ((Finset.card_le_card hV0).trans hVzero.le)
    have hV1z : V1.card = 0 := Nat.eq_zero_of_le_zero ((Finset.card_le_card hV1).trans hVzero.le)
    refine ⟨by simp [hVzero, hV0z], by simp [hVzero, hV1z], ?_⟩
    simp only [hVzero, Nat.cast_zero]
    have : η ^ 2 * (0 : ℝ) ^ 3 = 0 := by ring
    rw [this]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hVR_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hVpos
  have hprod_nat : A.card ≤ V0.card * V1.card := card_le_mul_of_rainbow hdisj hrainbow huniq
  have hprod : (A.card : ℝ) ≤ (V0.card : ℝ) * (V1.card : ℝ) := by exact_mod_cast hprod_nat
  have hV0_le : (V0.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast Finset.card_le_card hV0
  have hV1_le : (V1.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast Finset.card_le_card hV1
  have h0 : η * (V.card : ℝ) ≤ (V0.card : ℝ) := by
    have hmul : (V.card : ℝ) * (η * (V.card : ℝ)) ≤ (V.card : ℝ) * (V0.card : ℝ) := by
      calc
        (V.card : ℝ) * (η * (V.card : ℝ)) = η * (V.card : ℝ) ^ 2 := by ring
        _ ≤ (A.card : ℝ) := hA
        _ ≤ (V0.card : ℝ) * (V1.card : ℝ) := hprod
        _ ≤ (V0.card : ℝ) * (V.card : ℝ) :=
          mul_le_mul_of_nonneg_left hV1_le (Nat.cast_nonneg _)
        _ = (V.card : ℝ) * (V0.card : ℝ) := by ring
    exact le_of_mul_le_mul_left hmul hVR_pos
  have h1 : η * (V.card : ℝ) ≤ (V1.card : ℝ) := by
    have hmul : (V.card : ℝ) * (η * (V.card : ℝ)) ≤ (V.card : ℝ) * (V1.card : ℝ) := by
      calc
        (V.card : ℝ) * (η * (V.card : ℝ)) = η * (V.card : ℝ) ^ 2 := by ring
        _ ≤ (A.card : ℝ) := hA
        _ ≤ (V0.card : ℝ) * (V1.card : ℝ) := hprod
        _ ≤ (V.card : ℝ) * (V1.card : ℝ) :=
          mul_le_mul_of_nonneg_right hV0_le (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_left hmul hVR_pos
  have hsum_nat : ∑ p ∈ V1, (A.filter (fun L => p ∈ L)).card = A.card :=
    sum_deg_eq_card (fun L hL => (hrainbow L hL).2)
  have hsum : ∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq V1 (fun _ => (1 : ℝ))
    (fun p => ((A.filter (fun L => p ∈ L)).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum] at hcs
  have hcherry : η ^ 2 * (V.card : ℝ) ^ 3 ≤
      ∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := by
    have hAsq : (η * (V.card : ℝ) ^ 2) ^ 2 ≤ (A.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA 2
    have hmul : (V.card : ℝ) * (η ^ 2 * (V.card : ℝ) ^ 3) ≤
        (V.card : ℝ) * ∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := by
      calc
        (V.card : ℝ) * (η ^ 2 * (V.card : ℝ) ^ 3)
            = (η * (V.card : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (A.card : ℝ) ^ 2 := hAsq
        _ ≤ (V1.card : ℝ) * ∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := hcs
        _ ≤ (V.card : ℝ) * ∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hV1_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact le_of_mul_le_mul_left hmul hVR_pos
  exact ⟨h0, h1, hcherry⟩

end Scratch101RainbowCS

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3.H1 := Scratch101RainbowCS.h1_rainbow_cs

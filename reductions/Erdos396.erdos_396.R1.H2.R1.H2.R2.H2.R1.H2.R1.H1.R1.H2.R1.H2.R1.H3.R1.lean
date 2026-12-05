import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1 of step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3
-- Credit: @q1003107576-commits

/-!
Decomposes the mixed t^3-block overlap sum between AL(t) and AR(t) into the diagonal
overlap |AL(t) ∩ AR(t)| and the two directional within-block shift sums h in [1, t^3):
  sum_{k < t^3} |AL(t) ∩ block(t, k)| * |AR(t) ∩ block(t, k)|
    = |AL(t) ∩ AR(t)| + sum_h #{m in AL(t) : m % t^3 + h < t^3, m + h in AR(t)}
                      + sum_h #{m in AR(t) : m % t^3 + h < t^3, m + h in AL(t)}.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

open Finset

/-- Forward within-block shift bound from AL(t) to AR(t) at infinitely many scales t. -/
def H1 : Prop :=
  let P (t i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
  let AL (t : ℕ) := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P t i.val 0, p ∣ m - 8 + i.val) ∧ (∃ q ∈ P t i.val 1, q ∣ m - 8 + i.val))
  let AR (t : ℕ) := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P t (i.val + 9) 0, p ∣ m + 1 + i.val) ∧ (∃ q ∈ P t (i.val + 9) 1, q ∣ m + 1 + i.val))
  ∃ B1 T : ℕ, ∀ t ≥ T,
    (∑ h ∈ Finset.Ico 1 (t ^ 3),
      ((AL t).filter (fun m => m % t ^ 3 + h < t ^ 3 ∧ m + h ∈ AR t)).card) ≤
      B1 * t ^ 3 * (AL t ∩ AR t).card

/-- Backward within-block shift bound from AR(t) to AL(t) at infinitely many scales t. -/
def H2 : Prop :=
  let P (t i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
  let AL (t : ℕ) := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P t i.val 0, p ∣ m - 8 + i.val) ∧ (∃ q ∈ P t i.val 1, q ∣ m - 8 + i.val))
  let AR (t : ℕ) := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P t (i.val + 9) 0, p ∣ m + 1 + i.val) ∧ (∃ q ∈ P t (i.val + 9) 1, q ∣ m + 1 + i.val))
  ∃ B2 T : ℕ, ∀ t ≥ T,
    (∑ h ∈ Finset.Ico 1 (t ^ 3),
      ((AR t).filter (fun m => m % t ^ 3 + h < t ^ 3 ∧ m + h ∈ AL t)).card) ≤
      B2 * t ^ 3 * (AL t ∩ AR t).card

lemma mem_block_iff {N k m : ℕ} (hN : 0 < N) :
    m ∈ Finset.Ico (N ^ 2 + k * N) (N ^ 2 + (k + 1) * N) ↔ m / N = N + k := by
  rw [Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have hlo : (N + k) * N ≤ m := by nlinarith
    have hhi : m < (N + k + 1) * N := by nlinarith
    exact le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hN).mpr hhi))
      ((Nat.le_div_iff_mul_le hN).mpr hlo)
  · intro hdiv
    have h1 : (N + k) * N ≤ m := (Nat.le_div_iff_mul_le hN).mp hdiv.symm.le
    have h2 : m < (N + k + 1) * N :=
      (Nat.div_lt_iff_lt_mul hN).mp (by omega)
    constructor <;> nlinarith

lemma block_mul_sum_eq (N : ℕ) (hN : 0 < N) (A B : Finset ℕ)
    (hA : A ⊆ Finset.Ico (N ^ 2) (2 * N ^ 2)) :
    ∑ k ∈ Finset.range N,
      (A ∩ Finset.Ico (N ^ 2 + k * N) (N ^ 2 + (k + 1) * N)).card *
      (B ∩ Finset.Ico (N ^ 2 + k * N) (N ^ 2 + (k + 1) * N)).card =
    (A ∩ B).card +
      (∑ h ∈ Finset.Ico 1 N, (A.filter (fun m => m % N + h < N ∧ m + h ∈ B)).card) +
      (∑ h ∈ Finset.Ico 1 N, (B.filter (fun m => m % N + h < N ∧ m + h ∈ A)).card) := by
  let S : Finset (ℕ × ℕ) := (A ×ˢ B).filter (fun p => p.1 / N = p.2 / N)
  have hS_eq : S = (Finset.range N).biUnion (fun k =>
      (A ∩ Finset.Ico (N ^ 2 + k * N) (N ^ 2 + (k + 1) * N)) ×ˢ
      (B ∩ Finset.Ico (N ^ 2 + k * N) (N ^ 2 + (k + 1) * N))) := by
    ext ⟨a, b⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_inter, mem_block_iff hN]
    constructor
    · rintro ⟨⟨ha, hb⟩, hdiv⟩
      obtain ⟨ha1, ha2⟩ := Finset.mem_Ico.mp (hA ha)
      have haN : N ≤ a / N := (Nat.le_div_iff_mul_le hN).mpr (by nlinarith)
      have ha2N : a / N < 2 * N := (Nat.div_lt_iff_lt_mul hN).mpr (by nlinarith)
      refine ⟨a / N - N, by omega, ⟨ha, by omega⟩, ⟨hb, by omega⟩⟩
    · rintro ⟨k, _, ⟨ha, hak⟩, ⟨hb, hbk⟩⟩
      exact ⟨⟨ha, hb⟩, by omega⟩
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint (fun k =>
      (A ∩ Finset.Ico (N ^ 2 + k * N) (N ^ 2 + (k + 1) * N)) ×ˢ
      (B ∩ Finset.Ico (N ^ 2 + k * N) (N ^ 2 + (k + 1) * N))) := by
    intro k1 _ k2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_inter, mem_block_iff hN] at h1 h2
    exact hne (by omega)
  have hsum_mul :
      ∑ k ∈ Finset.range N,
        (A ∩ Finset.Ico (N ^ 2 + k * N) (N ^ 2 + (k + 1) * N)).card *
        (B ∩ Finset.Ico (N ^ 2 + k * N) (N ^ 2 + (k + 1) * N)).card = S.card := by
    rw [hS_eq, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (Finset.card_product _ _).symm
  let S_eq := S.filter (fun p => p.1 = p.2)
  let S_lt := S.filter (fun p => p.1 < p.2)
  let S_gt := S.filter (fun p => p.2 < p.1)
  have hpart : S = S_eq ∪ (S_lt ∪ S_gt) := by
    ext ⟨a, b⟩
    simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases lt_trichotomy a b with h1 | h1 | h1
      · exact Or.inr (Or.inl ⟨h, h1⟩)
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr (Or.inr ⟨h, h1⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint S_eq (S_lt ∪ S_gt) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h2 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  have hd2 : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2
    omega
  have hS_split : S.card = S_eq.card + S_lt.card + S_gt.card := by
    rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
  have hS_eq_card : S_eq.card = (A ∩ B).card := by
    have himg : S_eq = (A ∩ B).image (fun m => (m, m)) := by
      ext ⟨a, b⟩
      simp only [S_eq, S, Finset.mem_filter, Finset.mem_product, Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, _⟩, rfl⟩
        exact ⟨a, ⟨ha, hb⟩, rfl⟩
      · rintro ⟨m, ⟨ha, hb⟩, hmk⟩
        rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        exact ⟨⟨⟨ha, hb⟩, rfl⟩, rfl⟩
    rw [himg, Finset.card_image_of_injective (A ∩ B) fun x y h => (Prod.mk.inj h).1]
  have hS_lt_eq : S_lt = (Finset.Ico 1 N).biUnion (fun h =>
      (A.filter (fun m => m % N + h < N ∧ m + h ∈ B)).image (fun m => (m, m + h))) := by
    ext ⟨a, b⟩
    simp only [S_lt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hdiv⟩, hlt⟩
      have ha_eq : N * (a / N) + a % N = a := Nat.div_add_mod a N
      have hb_eq : N * (b / N) + b % N = b := Nat.div_add_mod b N
      rw [hdiv] at ha_eq
      have ha_mod : a % N < N := Nat.mod_lt a hN
      have hb_mod : b % N < N := Nat.mod_lt b hN
      refine ⟨b - a, ⟨by omega, by omega⟩, a,
        ⟨ha, by omega, by rwa [Nat.add_sub_cancel' hlt.le]⟩, ?_⟩
      exact Prod.ext rfl (Nat.add_sub_cancel' hlt.le)
    · rintro ⟨h, ⟨_, _⟩, m, ⟨hm, hmod, hmh⟩, hmk⟩
      rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      have hdiv_mh : (m + h) / N = m / N := by
        calc (m + h) / N = (N * (m / N) + (m % N + h)) / N := by
              rw [show N * (m / N) + (m % N + h) = N * (m / N) + m % N + h by ring, Nat.div_add_mod]
          _ = m / N + (m % N + h) / N := Nat.mul_add_div hN _ _
          _ = m / N := by rw [Nat.div_eq_of_lt hmod, add_zero]
      exact ⟨⟨⟨hm, hmh⟩, hdiv_mh.symm⟩, by omega⟩
  have hdisj_lt : (Finset.Ico 1 N : Set ℕ).PairwiseDisjoint (fun h =>
      (A.filter (fun m => m % N + h < N ∧ m + h ∈ B)).image (fun m => (m, m + h))) := by
    intro h1 _ h2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ hm1 hm2
    simp only [Finset.mem_image, Finset.mem_filter] at hm1 hm2
    obtain ⟨m1, _, hm1eq⟩ := hm1
    obtain ⟨m2, _, hm2eq⟩ := hm2
    rcases Prod.mk.inj hm1eq with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hm2eq with ⟨rfl, h2eq⟩
    exact hne (by omega)
  have hS_lt_card : S_lt.card = ∑ h ∈ Finset.Ico 1 N,
      (A.filter (fun m => m % N + h < N ∧ m + h ∈ B)).card := by
    rw [hS_lt_eq, Finset.card_biUnion hdisj_lt]
    refine Finset.sum_congr rfl fun h _ => Finset.card_image_of_injective _ fun x y hxy => ?_
    exact (Prod.mk.inj hxy).1
  have hS_gt_eq : S_gt = (Finset.Ico 1 N).biUnion (fun h =>
      (B.filter (fun m => m % N + h < N ∧ m + h ∈ A)).image (fun m => (m + h, m))) := by
    ext ⟨a, b⟩
    simp only [S_gt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hdiv⟩, hgt⟩
      have ha_eq : N * (a / N) + a % N = a := Nat.div_add_mod a N
      have hb_eq : N * (b / N) + b % N = b := Nat.div_add_mod b N
      rw [hdiv] at ha_eq
      have ha_mod : a % N < N := Nat.mod_lt a hN
      have hb_mod : b % N < N := Nat.mod_lt b hN
      refine ⟨a - b, ⟨by omega, by omega⟩, b,
        ⟨hb, by omega, by rwa [Nat.add_sub_cancel' hgt.le]⟩, ?_⟩
      exact Prod.ext (Nat.add_sub_cancel' hgt.le) rfl
    · rintro ⟨h, ⟨_, _⟩, m, ⟨hm, hmod, hmh⟩, hmk⟩
      rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      have hdiv_mh : (m + h) / N = m / N := by
        calc (m + h) / N = (N * (m / N) + (m % N + h)) / N := by
              rw [show N * (m / N) + (m % N + h) = N * (m / N) + m % N + h by ring, Nat.div_add_mod]
          _ = m / N + (m % N + h) / N := Nat.mul_add_div hN _ _
          _ = m / N := by rw [Nat.div_eq_of_lt hmod, add_zero]
      exact ⟨⟨⟨hmh, hm⟩, hdiv_mh⟩, by omega⟩
  have hdisj_gt : (Finset.Ico 1 N : Set ℕ).PairwiseDisjoint (fun h =>
      (B.filter (fun m => m % N + h < N ∧ m + h ∈ A)).image (fun m => (m + h, m))) := by
    intro h1 _ h2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ hm1 hm2
    simp only [Finset.mem_image, Finset.mem_filter] at hm1 hm2
    obtain ⟨m1, _, hm1eq⟩ := hm1
    obtain ⟨m2, _, hm2eq⟩ := hm2
    rcases Prod.mk.inj hm1eq with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hm2eq with ⟨h2eq, hm_eq⟩
    exact hne (by omega)
  have hS_gt_card : S_gt.card = ∑ h ∈ Finset.Ico 1 N,
      (B.filter (fun m => m % N + h < N ∧ m + h ∈ A)).card := by
    rw [hS_gt_eq, Finset.card_biUnion hdisj_gt]
    refine Finset.sum_congr rfl fun h _ => Finset.card_image_of_injective _ fun x y hxy => ?_
    exact (Prod.mk.inj hxy).2
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  rintro ⟨B1, T1, h1⟩ ⟨B2, T2, h2⟩
  refine ⟨1 + B1 + B2, fun L => ?_⟩
  let t := max 1 (max L (max T1 T2))
  refine ⟨t, le_trans (le_max_left L (max T1 T2)) (le_max_right 1 (max L (max T1 T2))), ?_⟩
  let P (i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
  let AL := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P i.val 0, p ∣ m - 8 + i.val) ∧ (∃ q ∈ P i.val 1, q ∣ m - 8 + i.val))
  let AR := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P (i.val + 9) 0, p ∣ m + 1 + i.val) ∧ (∃ q ∈ P (i.val + 9) 1, q ∣ m + 1 + i.val))
  let block (k : ℕ) := Finset.Ico (t ^ 6 + k * t ^ 3) (t ^ 6 + (k + 1) * t ^ 3)
  have ht1 : 1 ≤ t := le_max_left 1 (max L (max T1 T2))
  have hN : 0 < t ^ 3 := pow_pos (by omega) 3
  have ht3 : 1 ≤ t ^ 3 := hN
  have hsub : AL ⊆ Finset.Ico ((t ^ 3) ^ 2) (2 * (t ^ 3) ^ 2) := by
    rw [show (t ^ 3) ^ 2 = t ^ 6 by ring]
    exact Finset.filter_subset _ _
  have hsum :
      ∑ k ∈ Finset.range (t ^ 3), (AL ∩ block k).card * (AR ∩ block k).card =
      (AL ∩ AR).card +
        (∑ h ∈ Finset.Ico 1 (t ^ 3), (AL.filter (fun m => m % t ^ 3 + h < t ^ 3 ∧ m + h ∈ AR)).card) +
        (∑ h ∈ Finset.Ico 1 (t ^ 3), (AR.filter (fun m => m % t ^ 3 + h < t ^ 3 ∧ m + h ∈ AL)).card) := by
    simpa only [block, show (t ^ 3) ^ 2 = t ^ 6 by ring] using
      block_mul_sum_eq (t ^ 3) hN AL AR hsub
  have h1t : (∑ h ∈ Finset.Ico 1 (t ^ 3),
      (AL.filter (fun m => m % t ^ 3 + h < t ^ 3 ∧ m + h ∈ AR)).card) ≤
      B1 * t ^ 3 * (AL ∩ AR).card :=
    h1 t (le_trans (le_trans (le_max_left T1 T2) (le_max_right L (max T1 T2))) (le_max_right 1 (max L (max T1 T2))))
  have h2t : (∑ h ∈ Finset.Ico 1 (t ^ 3),
      (AR.filter (fun m => m % t ^ 3 + h < t ^ 3 ∧ m + h ∈ AL)).card) ≤
      B2 * t ^ 3 * (AL ∩ AR).card :=
    h2 t (le_trans (le_trans (le_max_right T1 T2) (le_max_right L (max T1 T2))) (le_max_right 1 (max L (max T1 T2))))
  have hdiag : (AL ∩ AR).card ≤ 1 * t ^ 3 * (AL ∩ AR).card := by
    calc (AL ∩ AR).card = 1 * (AL ∩ AR).card := (one_mul _).symm
      _ ≤ t ^ 3 * (AL ∩ AR).card := Nat.mul_le_mul_right _ ht3
      _ = 1 * t ^ 3 * (AL ∩ AR).card := by rw [one_mul]
  show ∑ k ∈ Finset.range (t ^ 3), (AL ∩ block k).card * (AR ∩ block k).card ≤
    (1 + B1 + B2) * t ^ 3 * (AL ∩ AR).card
  rw [hsum]
  calc (AL ∩ AR).card +
      (∑ h ∈ Finset.Ico 1 (t ^ 3), (AL.filter (fun m => m % t ^ 3 + h < t ^ 3 ∧ m + h ∈ AR)).card) +
      (∑ h ∈ Finset.Ico 1 (t ^ 3), (AR.filter (fun m => m % t ^ 3 + h < t ^ 3 ∧ m + h ∈ AL)).card)
      ≤ 1 * t ^ 3 * (AL ∩ AR).card + B1 * t ^ 3 * (AL ∩ AR).card + B2 * t ^ 3 * (AL ∩ AR).card := by omega
    _ = (1 + B1 + B2) * t ^ 3 * (AL ∩ AR).card := by ring

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

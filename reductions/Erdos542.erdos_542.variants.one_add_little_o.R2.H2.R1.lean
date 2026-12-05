import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R2
import Mathlib

-- Reduction Erdos542.erdos_542.variants.one_add_little_o.R2.H2.R1 of step Erdos542.erdos_542.variants.one_add_little_o.R2.H2
-- Credit: @trnrhx

/-!
# Bounded-multiplier lcm-free packings: cutoffs `K ≤ 6` proved, split at `K = 7` and `K ≥ 8`
-/

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ A : Finset ℕ, Erdos542.IsLcmFree n A → (∀ a ∈ A, n < 7 * a) →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + η

def H2 : Prop :=
  ∀ K : ℕ, 8 ≤ K → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ A : Finset ℕ, Erdos542.IsLcmFree n A → (∀ a ∈ A, n < K * a) →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + η

lemma inv_le_log_sub {c : ℕ} (hc : 2 ≤ c) :
    (1 : ℝ) / c ≤ Real.log c - Real.log ((c : ℝ) - 1) := by
  have hc1 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hpos : (0 : ℝ) < (c : ℝ) - 1 := by linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((c : ℝ) - 1) / c by positivity)
  rw [Real.log_div hpos.ne' hcpos.ne'] at h
  have e : ((c : ℝ) - 1) / c - 1 = -(1 / c) := by field_simp; ring
  linarith

lemma tail_le_log (m : ℕ) (_hm : 1 ≤ m) (n : ℕ) (hmn : m ≤ n) :
    ∑ c ∈ Ioc m n, (1 : ℝ) / c ≤ Real.log n - Real.log m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn]
    have h := inv_le_log_sub (c := n + 1) (by omega)
    push_cast at h ⊢
    have e : ((n : ℝ) + 1 - 1) = n := by ring
    rw [e] at h
    linarith

lemma log_succ_sub_le_inv {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k : ℝ) + 1) - Real.log k ≤ 1 / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / k by positivity)
  rw [Real.log_div (by linarith) hkpos.ne'] at h
  have e : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
  linarith

lemma log_three_halves_lt : Real.log (3 / 2 : ℝ) < 41 / 100 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 41 / 100 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_five_thirds_lt : Real.log (5 / 3 : ℝ) < 52 / 100 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 52 / 100 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_div_bound (x y : ℕ) (c : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 0 < c)
    (hxy : (x : ℝ) ≤ c * ((y : ℝ) + 1)) :
    Real.log x - Real.log y ≤ Real.log c + 1 / y := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have hypos : (0 : ℝ) < y := by exact_mod_cast hy
  have h1 : Real.log x ≤ Real.log c + Real.log ((y : ℝ) + 1) := by
    rw [← Real.log_mul hc.ne' (by linarith)]
    exact Real.log_le_log hxpos hxy
  have h2 := log_succ_sub_le_inv hy
  linarith

lemma cutoff_six_le_one (n : ℕ) (hn : 1000 ≤ n) (A : Finset ℕ) (hA : Erdos542.IsLcmFree n A)
    (h6 : ∀ a ∈ A, n < 6 * a) : ∑ a ∈ A, (1 : ℝ) / a ≤ 1 := by
  obtain ⟨hAsub, hpair⟩ := hA
  have hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n := fun a ha => mem_Icc.mp (hAsub ha)
  let w : ℕ → ℝ := fun m =>
    if n < 2 * m then (1 : ℝ) / m
    else if n < 3 * m then (1 : ℝ) / (2 * m)
    else if n < 5 * m then (1 : ℝ) / (6 * m)
    else 0
  have hw_nonneg : ∀ m : ℕ, 0 ≤ w m := by
    intro m
    dsimp [w]
    split_ifs <;> positivity
  let M : ℕ → Finset ℕ := fun a => ((Icc 1 5).image (fun j => j * a)).filter (· ≤ n)
  have hM_sub : ∀ a ∈ A, M a ⊆ Icc 1 n := by
    intro a ha m hm
    have ha1 := (hmem a ha).1
    simp only [M, mem_filter, mem_image, mem_Icc] at hm
    obtain ⟨⟨j, ⟨hj1, _⟩, rfl⟩, hmn⟩ := hm
    exact mem_Icc.mpr ⟨by nlinarith, hmn⟩
  have hM_disj : (A : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    change Disjoint (M a) (M b)
    rw [Finset.disjoint_left]
    intro m hma hmb
    simp only [M, mem_filter, mem_image, mem_Icc] at hma hmb
    obtain ⟨⟨ja, ⟨hja1, _⟩, rfl⟩, hmn⟩ := hma
    obtain ⟨⟨jb, ⟨hjb1, _⟩, hjb⟩, _⟩ := hmb
    have hpos : 0 < ja * a := by
      have := (hmem a ha).1
      nlinarith
    have hd : Nat.lcm a b ∣ ja * a :=
      Nat.lcm_dvd (dvd_mul_left a ja) (hjb ▸ dvd_mul_left b jb)
    have hle := Nat.le_of_dvd hpos hd
    have hlcm := hpair ha hb hab
    omega
  have hM_cover : ∀ a ∈ A, (1 : ℝ) / a ≤ ∑ m ∈ M a, w m := by
    intro a ha
    obtain ⟨ha1, haN⟩ := hmem a ha
    have ha6n := h6 a ha
    have haR : (a : ℝ) ≠ 0 := by positivity
    have hw1 : n < 2 * a → w a = 1 / a := fun h => by
      dsimp [w]; rw [if_pos h]
    have hw2_1 : ¬ n < 2 * a → n < 3 * a → w a = 1 / (2 * a) := fun h1 h2 => by
      dsimp [w]; rw [if_neg h1, if_pos h2]
    have hw2_2 : 2 * a ≤ n → n < 3 * a → w (2 * a) = 1 / (2 * a) := fun h1 h2 => by
      have hgt : n < 2 * (2 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hw3_1 : ¬ n < 3 * a → n < 4 * a → w a = 1 / (6 * a) := fun h1 h2 => by
      have h0 : ¬ n < 2 * a := by omega
      have h5' : n < 5 * a := by omega
      dsimp [w]; rw [if_neg h0, if_neg h1, if_pos h5']
    have hw3_2 : 3 * a ≤ n → n < 4 * a → w (2 * a) = 1 / (2 * a) := fun h1 h2 => by
      have hgt : n < 2 * (2 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hw3_3 : 3 * a ≤ n → n < 4 * a → w (3 * a) = 1 / (3 * a) := fun h1 h2 => by
      have hgt : n < 2 * (3 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hw4_1 : 4 * a ≤ n → n < 5 * a → w a = 1 / (6 * a) := fun h1 h2 => by
      have h0 : ¬ n < 2 * a := by omega
      have h1' : ¬ n < 3 * a := by omega
      dsimp [w]; rw [if_neg h0, if_neg h1', if_pos h2]
    have hw4_2 : 4 * a ≤ n → n < 5 * a → w (2 * a) = 1 / (4 * a) := fun h1 h2 => by
      have h0 : ¬ n < 2 * (2 * a) := by omega
      have h3' : n < 3 * (2 * a) := by omega
      dsimp [w]; rw [if_neg h0, if_pos h3']; push_cast; ring
    have hw4_3 : 4 * a ≤ n → n < 5 * a → w (3 * a) = 1 / (3 * a) := fun h1 h2 => by
      have hgt : n < 2 * (3 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hw4_4 : 4 * a ≤ n → n < 5 * a → w (4 * a) = 1 / (4 * a) := fun h1 h2 => by
      have hgt : n < 2 * (4 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hw5_2 : 5 * a ≤ n → n < 6 * a → w (2 * a) = 1 / (4 * a) := fun h1 h2 => by
      have h0 : ¬ n < 2 * (2 * a) := by omega
      have h3' : n < 3 * (2 * a) := by omega
      dsimp [w]; rw [if_neg h0, if_pos h3']; push_cast; ring
    have hw5_3 : 5 * a ≤ n → n < 6 * a → w (3 * a) = 1 / (3 * a) := fun h1 h2 => by
      have hgt : n < 2 * (3 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hw5_4 : 5 * a ≤ n → n < 6 * a → w (4 * a) = 1 / (4 * a) := fun h1 h2 => by
      have hgt : n < 2 * (4 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    have hw5_5 : 5 * a ≤ n → n < 6 * a → w (5 * a) = 1 / (5 * a) := fun h1 h2 => by
      have hgt : n < 2 * (5 * a) := by omega
      dsimp [w]; rw [if_pos hgt]; push_cast; ring
    by_cases h2 : n < 2 * a
    · have haM : a ∈ M a := by
        simp only [M, mem_filter, mem_image, mem_Icc]
        exact ⟨⟨1, ⟨by omega, by omega⟩, by ring⟩, haN⟩
      calc (1 : ℝ) / a = w a := (hw1 h2).symm
        _ ≤ ∑ m ∈ M a, w m := Finset.single_le_sum (fun m _ => hw_nonneg m) haM
    · by_cases h3 : n < 3 * a
      · have hsub : {a, 2 * a} ⊆ M a := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          simp only [M, mem_filter, mem_image, mem_Icc]
          rcases hx with rfl | rfl
          · exact ⟨⟨1, ⟨by omega, by omega⟩, by ring⟩, haN⟩
          · exact ⟨⟨2, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
        have hsum : ∑ m ∈ ({a, 2 * a} : Finset ℕ), w m = w a + w (2 * a) := by
          rw [Finset.sum_pair (by omega)]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nonneg m)
        rw [hsum, hw2_1 h2 h3, hw2_2 (by omega) h3] at hle
        linarith [show (1 : ℝ) / a = 1 / (2 * a) + 1 / (2 * a) by field_simp; ring]
      · by_cases h4 : n < 4 * a
        · have hsub : {a, 2 * a, 3 * a} ⊆ M a := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            simp only [M, mem_filter, mem_image, mem_Icc]
            rcases hx with rfl | rfl | rfl
            · exact ⟨⟨1, ⟨by omega, by omega⟩, by ring⟩, haN⟩
            · exact ⟨⟨2, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
            · exact ⟨⟨3, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
          have hsum : ∑ m ∈ ({a, 2 * a, 3 * a} : Finset ℕ), w m = w a + (w (2 * a) + w (3 * a)) := by
            rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nonneg m)
          rw [hsum, hw3_1 h3 h4, hw3_2 (by omega) h4, hw3_3 (by omega) h4] at hle
          have hgoal : (1 : ℝ) / a = 1 / (6 * a) + (1 / (2 * a) + 1 / (3 * a)) := by
            field_simp; ring
          linarith
        · by_cases h5 : n < 5 * a
          · have hsub : {a, 2 * a, 3 * a, 4 * a} ⊆ M a := by
              intro x hx
              simp only [mem_insert, mem_singleton] at hx
              simp only [M, mem_filter, mem_image, mem_Icc]
              rcases hx with rfl | rfl | rfl | rfl
              · exact ⟨⟨1, ⟨by omega, by omega⟩, by ring⟩, haN⟩
              · exact ⟨⟨2, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
              · exact ⟨⟨3, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
              · exact ⟨⟨4, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
            have hsum : ∑ m ∈ ({a, 2 * a, 3 * a, 4 * a} : Finset ℕ), w m =
                w a + (w (2 * a) + (w (3 * a) + w (4 * a))) := by
              rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
                Finset.sum_pair (by omega)]
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nonneg m)
            rw [hsum, hw4_1 (by omega) h5, hw4_2 (by omega) h5,
              hw4_3 (by omega) h5, hw4_4 (by omega) h5] at hle
            have hgoal : (1 : ℝ) / a = 1 / (6 * a) + (1 / (4 * a) + (1 / (3 * a) + 1 / (4 * a))) := by
              field_simp; ring
            linarith
          · have hsub : {2 * a, 3 * a, 4 * a, 5 * a} ⊆ M a := by
              intro x hx
              simp only [mem_insert, mem_singleton] at hx
              simp only [M, mem_filter, mem_image, mem_Icc]
              rcases hx with rfl | rfl | rfl | rfl
              · exact ⟨⟨2, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
              · exact ⟨⟨3, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
              · exact ⟨⟨4, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
              · exact ⟨⟨5, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
            have hsum : ∑ m ∈ ({2 * a, 3 * a, 4 * a, 5 * a} : Finset ℕ), w m =
                w (2 * a) + (w (3 * a) + (w (4 * a) + w (5 * a))) := by
              rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
                Finset.sum_pair (by omega)]
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nonneg m)
            rw [hsum, hw5_2 (by omega) ha6n, hw5_3 (by omega) ha6n,
              hw5_4 (by omega) ha6n, hw5_5 (by omega) ha6n] at hle
            have haP : (0 : ℝ) < a := by exact_mod_cast ha1
            have hgoal : (1 : ℝ) / a ≤ 1 / (4 * a) + (1 / (3 * a) + (1 / (4 * a) + 1 / (5 * a))) := by
              have hdiff : 1 / (4 * (a : ℝ)) + (1 / (3 * a) + (1 / (4 * a) + 1 / (5 * a))) - 1 / a =
                  1 / (30 * a) := by field_simp; ring
              have hpos : (0 : ℝ) ≤ 1 / (30 * a) := by positivity
              linarith
            linarith
  have hbiUnion : A.biUnion M ⊆ Icc 1 n := Finset.biUnion_subset.mpr hM_sub
  have hsum_A : ∑ a ∈ A, (1 : ℝ) / a ≤ ∑ m ∈ Icc 1 n, w m := by
    calc ∑ a ∈ A, (1 : ℝ) / a
        ≤ ∑ a ∈ A, ∑ m ∈ M a, w m := Finset.sum_le_sum hM_cover
      _ = ∑ m ∈ A.biUnion M, w m := (Finset.sum_biUnion hM_disj).symm
      _ ≤ ∑ m ∈ Icc 1 n, w m := Finset.sum_le_sum_of_subset_of_nonneg hbiUnion (fun m _ _ => hw_nonneg m)
  let S1 := Ioc (n / 2) n
  let S2 := Ioc (n / 3) (n / 2)
  let S3 := Ioc (n / 5) (n / 3)
  have hS_eq : ∑ m ∈ Icc 1 n, w m =
      ∑ m ∈ S1, (1 : ℝ) / m + (∑ m ∈ S2, (1 : ℝ) / (2 * m) + ∑ m ∈ S3, (1 : ℝ) / (6 * m)) := by
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [S1, S2, mem_Ioc] at hm1 hm2; omega
    have hdisj13 : Disjoint S1 S3 := by
      rw [Finset.disjoint_left]; intro m hm1 hm3
      simp only [S1, S3, mem_Ioc] at hm1 hm3; omega
    have hdisj23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro m hm2 hm3
      simp only [S2, S3, mem_Ioc] at hm2 hm3; omega
    have hUsub : S1 ∪ (S2 ∪ S3) ⊆ Icc 1 n := by
      intro m hm
      simp only [S1, S2, S3, mem_union, mem_Ioc, mem_Icc] at hm ⊢
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hzero : ∀ m ∈ Icc 1 n, m ∉ S1 ∪ (S2 ∪ S3) → w m = 0 := by
      intro m hm hnotin
      simp only [S1, S2, S3, mem_union, mem_Ioc, mem_Icc, not_or, not_and] at hm hnotin
      have hm5 : 5 * m ≤ n := by omega
      dsimp [w]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hsum_sub : ∑ m ∈ Icc 1 n, w m = ∑ m ∈ S1 ∪ (S2 ∪ S3), w m :=
      (Finset.sum_subset hUsub hzero).symm
    rw [hsum_sub, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj13⟩),
      Finset.sum_union hdisj23]
    have hs1 : ∑ m ∈ S1, w m = ∑ m ∈ S1, (1 : ℝ) / m := by
      apply Finset.sum_congr rfl; intro m hm
      simp only [S1, mem_Ioc] at hm; dsimp [w]; rw [if_pos (by omega)]
    have hs2 : ∑ m ∈ S2, w m = ∑ m ∈ S2, (1 : ℝ) / (2 * m) := by
      apply Finset.sum_congr rfl; intro m hm
      simp only [S2, mem_Ioc] at hm; dsimp [w]; rw [if_neg (by omega), if_pos (by omega)]
    have hs3 : ∑ m ∈ S3, w m = ∑ m ∈ S3, (1 : ℝ) / (6 * m) := by
      apply Finset.sum_congr rfl; intro m hm
      simp only [S3, mem_Ioc] at hm; dsimp [w]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [hs1, hs2, hs3]
  have hS1_bound : ∑ m ∈ S1, (1 : ℝ) / m ≤ Real.log n - Real.log (n / 2 : ℕ) :=
    tail_le_log (n / 2) (by omega) n (by omega)
  have hS2_bound : ∑ m ∈ S2, (1 : ℝ) / (2 * m) ≤
      (1 / 2) * (Real.log (n / 2 : ℕ) - Real.log (n / 3 : ℕ)) := by
    have hrew : ∑ m ∈ S2, (1 : ℝ) / (2 * m) = (1 / 2) * ∑ m ∈ S2, (1 : ℝ) / m := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [hrew]
    linarith [tail_le_log (n / 3) (by omega) (n / 2) (by omega)]
  have hS3_bound : ∑ m ∈ S3, (1 : ℝ) / (6 * m) ≤
      (1 / 6) * (Real.log (n / 3 : ℕ) - Real.log (n / 5 : ℕ)) := by
    have hrew : ∑ m ∈ S3, (1 : ℝ) / (6 * m) = (1 / 6) * ∑ m ∈ S3, (1 : ℝ) / m := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [hrew]
    linarith [tail_le_log (n / 5) (by omega) (n / 3) (by omega)]
  have hl1 : Real.log n - Real.log (n / 2 : ℕ) ≤ Real.log 2 + 1 / (n / 2 : ℕ) := by
    apply log_div_bound n (n / 2) 2 (by omega) (by omega) (by norm_num)
    have h1 : n < 2 * (n / 2 + 1) := Nat.lt_mul_div_succ n (by omega)
    have h1R : (n : ℝ) < 2 * ((n / 2 : ℕ) + 1) := by exact_mod_cast h1
    linarith
  have hl2 : Real.log (n / 2 : ℕ) - Real.log (n / 3 : ℕ) ≤ Real.log (3 / 2 : ℝ) + 1 / (n / 3 : ℕ) := by
    apply log_div_bound (n / 2) (n / 3) (3 / 2) (by omega) (by omega) (by norm_num)
    have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have h2 : n < 3 * (n / 3 + 1) := Nat.lt_mul_div_succ n (by omega)
    have h12R : (2 : ℝ) * (n / 2 : ℕ) < 3 * ((n / 3 : ℕ) + 1) := by exact_mod_cast (by omega : 2 * (n / 2) < 3 * (n / 3 + 1))
    linarith
  have hl3 : Real.log (n / 3 : ℕ) - Real.log (n / 5 : ℕ) ≤ Real.log (5 / 3 : ℝ) + 1 / (n / 5 : ℕ) := by
    apply log_div_bound (n / 3) (n / 5) (5 / 3) (by omega) (by omega) (by norm_num)
    have h1 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
    have h2 : n < 5 * (n / 5 + 1) := Nat.lt_mul_div_succ n (by omega)
    have h12R : (3 : ℝ) * (n / 3 : ℕ) < 5 * ((n / 5 : ℕ) + 1) := by exact_mod_cast (by omega : 3 * (n / 3) < 5 * (n / 5 + 1))
    linarith
  have hi1 : 1 / ((n / 2 : ℕ) : ℝ) ≤ 1 / 500 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 500 ≤ n / 2))
  have hi2 : 1 / ((n / 3 : ℕ) : ℝ) ≤ 1 / 333 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 333 ≤ n / 3))
  have hi3 : 1 / ((n / 5 : ℕ) : ℝ) ≤ 1 / 200 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 200 ≤ n / 5))
  have hl2d := Real.log_two_lt_d9
  have hl32 := log_three_halves_lt
  have hl53 := log_five_thirds_lt
  linarith

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2.H2 := by
  intro h1 h2 K _hK η hη
  by_cases hK8 : 8 ≤ K
  · exact h2 K hK8 η hη
  · by_cases hK7 : K = 7
    · subst hK7; exact h1 η hη
    · have hK6 : K ≤ 6 := by omega
      filter_upwards [Filter.eventually_ge_atTop 1000] with n hn A hA hAK
      have h6 : ∀ a ∈ A, n < 6 * a := fun a ha =>
        (hAK a ha).trans_le (Nat.mul_le_mul_right a hK6)
      linarith [cutoff_six_le_one n hn A hA h6]

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1

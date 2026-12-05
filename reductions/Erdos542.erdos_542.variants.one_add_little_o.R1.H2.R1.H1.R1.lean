import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1
import Mathlib

-- Reduction Erdos542.erdos_542.variants.one_add_little_o.R1.H2.R1.H1.R1 of step Erdos542.erdos_542.variants.one_add_little_o.R1.H2.R1.H1
-- Credit: @trnrhx

/-!
# Erdős 542 with a fixed prime member: the case `p = 5` proved, split at `p = 7` and `p ≥ 11`
-/

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → 7 ∈ A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → p ∈ A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

lemma log_succ_sub_le_inv {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k : ℝ) + 1) - Real.log k ≤ 1 / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / k by positivity)
  rw [Real.log_div (by linarith) hkpos.ne'] at h
  have e : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
  linarith

lemma log_le_tail (x y : ℕ) (_hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.log ((y : ℝ) + 1) - Real.log ((x : ℝ) + 1) ≤ ∑ k ∈ Ioc x y, (1 : ℝ) / k := by
  induction y, hxy using Nat.le_induction with
  | base => simp
  | succ y hxy ih =>
    rw [Finset.sum_Ioc_succ_top hxy]
    have h := log_succ_sub_le_inv (k := y + 1) (by omega)
    push_cast at h ⊢
    linarith

lemma not_dvd_five_tail (a b : ℕ) (ha : 5 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ (Ioc a b).filter (fun m => m % 5 ≠ 0), (1 : ℝ) / m ≤
      (4 / 5) * (Real.log b - Real.log a) + 1 / a := by
  have hsplit :
      ∑ m ∈ (Ioc a b).filter (fun m => m % 5 ≠ 0), (1 : ℝ) / m +
        ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 5 ≠ 0)), (1 : ℝ) / m =
      ∑ m ∈ Ioc a b, (1 : ℝ) / m :=
    Finset.sum_filter_add_sum_filter_not (Ioc a b) (fun m => m % 5 ≠ 0) (fun m => (1 : ℝ) / m)
  have htot := OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1.tail_le_log a (by omega) b hab
  have hfilt : (Ioc a b).filter (fun m => ¬ (m % 5 ≠ 0)) =
      (Ioc (a / 5) (b / 5)).image (fun k => 5 * k) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_image, not_not]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨m / 5, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hsum5 : ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 5 ≠ 0)), (1 : ℝ) / m =
      (1 / 5 : ℝ) * ∑ k ∈ Ioc (a / 5) (b / 5), (1 : ℝ) / k := by
    rw [hfilt, Finset.sum_image]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
    · intro k _ k' _ h
      dsimp only at h
      omega
  have hlow := log_le_tail (a / 5) (b / 5) (by omega) (Nat.div_le_div_right hab)
  have hapos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have ha5 : ((a / 5 : ℕ) : ℝ) + 1 ≤ ((a : ℝ) + 5) / 5 := by
    have h1 : 5 * (a / 5) ≤ a := Nat.mul_div_le a 5
    have h1R : (5 : ℝ) * (a / 5 : ℕ) ≤ a := by exact_mod_cast h1
    linarith
  have hb5 : (b : ℝ) / 5 ≤ ((b / 5 : ℕ) : ℝ) + 1 := by
    have h1 : b < 5 * (b / 5 + 1) := Nat.lt_mul_div_succ b (by omega)
    have h1R : (b : ℝ) < 5 * ((b / 5 : ℕ) + 1) := by exact_mod_cast h1
    linarith
  have hlogb : Real.log ((b : ℝ) / 5) ≤ Real.log (((b / 5 : ℕ) : ℝ) + 1) :=
    Real.log_le_log (by positivity) hb5
  have hloga : Real.log (((a / 5 : ℕ) : ℝ) + 1) ≤ Real.log (((a : ℝ) + 5) / 5) :=
    Real.log_le_log (by positivity) ha5
  rw [Real.log_div hbpos.ne' (by norm_num)] at hlogb
  rw [Real.log_div (by linarith) (by norm_num)] at hloga
  have hlog_err : Real.log ((a : ℝ) + 5) - Real.log a ≤ 5 / a := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((a : ℝ) + 5) / a by positivity)
    rw [Real.log_div (by linarith) hapos.ne'] at h
    have e : ((a : ℝ) + 5) / a - 1 = 5 / a := by field_simp; ring
    linarith
  have hsum5_low : (1 / 5 : ℝ) * (Real.log (((b / 5 : ℕ) : ℝ) + 1) - Real.log (((a / 5 : ℕ) : ℝ) + 1)) ≤
      ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 5 ≠ 0)), (1 : ℝ) / m := by
    rw [hsum5]
    linarith
  have h5_ge : (1 / 5 : ℝ) * (Real.log b - Real.log a) - 1 / a ≤
      ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 5 ≠ 0)), (1 : ℝ) / m := by
    have h1 : Real.log b - Real.log a - 5 / a ≤
        Real.log (((b / 5 : ℕ) : ℝ) + 1) - Real.log (((a / 5 : ℕ) : ℝ) + 1) := by linarith
    calc (1 / 5 : ℝ) * (Real.log b - Real.log a) - 1 / a
        = (1 / 5 : ℝ) * (Real.log b - Real.log a - 5 / a) := by ring
      _ ≤ (1 / 5 : ℝ) * (Real.log (((b / 5 : ℕ) : ℝ) + 1) - Real.log (((a / 5 : ℕ) : ℝ) + 1)) := by linarith
      _ ≤ ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 5 ≠ 0)), (1 : ℝ) / m := hsum5_low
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

lemma five_mem_le_one (n : ℕ) (hn : 2000 ≤ n) (A : Finset ℕ) (hA : Erdos542.IsLcmFree n A)
    (h5 : 5 ∈ A) : ∑ a ∈ A, (1 : ℝ) / a ≤ 1 := by
  obtain ⟨hAsub, hpair⟩ := hA
  have hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n := fun a ha => mem_Icc.mp (hAsub ha)
  have hprop : ∀ a ∈ A.erase 5, 1 ≤ a ∧ a ≤ n ∧ a % 5 ≠ 0 ∧ n < 5 * a := by
    intro a ha
    rw [mem_erase] at ha
    obtain ⟨hne, haA⟩ := ha
    obtain ⟨ha1, haN⟩ := hmem a haA
    have hlcm : n < Nat.lcm 5 a := hpair h5 haA (Ne.symm hne)
    have hndvd : ¬ 5 ∣ a := by
      intro hd
      have h1 : Nat.lcm 5 a ∣ a := Nat.lcm_dvd hd dvd_rfl
      have h2 := Nat.le_of_dvd (by omega) h1
      omega
    have hd5 : Nat.lcm 5 a ∣ 5 * a := Nat.lcm_dvd (dvd_mul_right 5 a) (dvd_mul_left a 5)
    have hle5 := Nat.le_of_dvd (by omega) hd5
    omega
  let w : ℕ → ℝ := fun m =>
    if n < 2 * m then (1 : ℝ) / m
    else if n < 3 * m then (1 : ℝ) / (2 * m)
    else if n < 5 * m then (1 : ℝ) / (6 * m)
    else 0
  have hw_nonneg : ∀ m : ℕ, 0 ≤ w m := by
    intro m
    dsimp [w]
    split_ifs <;> positivity
  let M : ℕ → Finset ℕ := fun a => ((Icc 1 4).image (fun j => j * a)).filter (· ≤ n)
  have hM_sub : ∀ a ∈ A.erase 5, M a ⊆ (Icc 1 n).filter (fun m => m % 5 ≠ 0) := by
    intro a ha m hm
    obtain ⟨ha1, _, ha5, _⟩ := hprop a ha
    simp only [M, mem_filter, mem_image, mem_Icc] at hm
    obtain ⟨⟨j, ⟨hj1, hj4⟩, rfl⟩, hmn⟩ := hm
    rw [mem_filter, mem_Icc]
    refine ⟨⟨by nlinarith, hmn⟩, ?_⟩
    have hjmod : j % 5 ≠ 0 := by omega
    intro hmod
    have hd : 5 ∣ j * a := Nat.dvd_of_mod_eq_zero hmod
    rcases (by norm_num : Nat.Prime 5).dvd_mul.mp hd with h | h <;> omega
  have hM_disj : (A.erase 5 : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    change Disjoint (M a) (M b)
    rw [Finset.disjoint_left]
    intro m hma hmb
    simp only [M, mem_filter, mem_image, mem_Icc] at hma hmb
    obtain ⟨⟨ja, ⟨hja1, _⟩, rfl⟩, hmn⟩ := hma
    obtain ⟨⟨jb, ⟨hjb1, _⟩, hjb⟩, _⟩ := hmb
    have haA : a ∈ A := (mem_erase.mp ha).2
    have hbA : b ∈ A := (mem_erase.mp hb).2
    have hpos : 0 < ja * a := by
      have := (hmem a haA).1
      nlinarith
    have hd : Nat.lcm a b ∣ ja * a :=
      Nat.lcm_dvd (dvd_mul_left a ja) (hjb ▸ dvd_mul_left b jb)
    have hle := Nat.le_of_dvd hpos hd
    have hlcm := hpair haA hbA hab
    omega
  have hM_cover : ∀ a ∈ A.erase 5, (1 : ℝ) / a ≤ ∑ m ∈ M a, w m := by
    intro a ha
    obtain ⟨ha1, haN, _, ha5n⟩ := hprop a ha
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
          rw [hsum, hw4_1 (by omega) ha5n, hw4_2 (by omega) ha5n,
            hw4_3 (by omega) ha5n, hw4_4 (by omega) ha5n] at hle
          have hgoal : (1 : ℝ) / a = 1 / (6 * a) + (1 / (4 * a) + (1 / (3 * a) + 1 / (4 * a))) := by
            field_simp; ring
          linarith
  have hbiUnion : (A.erase 5).biUnion M ⊆ (Icc 1 n).filter (fun m => m % 5 ≠ 0) :=
    Finset.biUnion_subset.mpr hM_sub
  have hsum_erase : ∑ a ∈ A.erase 5, (1 : ℝ) / a ≤
      ∑ m ∈ (Icc 1 n).filter (fun m => m % 5 ≠ 0), w m := by
    calc ∑ a ∈ A.erase 5, (1 : ℝ) / a
        ≤ ∑ a ∈ A.erase 5, ∑ m ∈ M a, w m := Finset.sum_le_sum hM_cover
      _ = ∑ m ∈ (A.erase 5).biUnion M, w m := (Finset.sum_biUnion hM_disj).symm
      _ ≤ ∑ m ∈ (Icc 1 n).filter (fun m => m % 5 ≠ 0), w m :=
          Finset.sum_le_sum_of_subset_of_nonneg hbiUnion (fun m _ _ => hw_nonneg m)
  let S1 := (Ioc (n / 2) n).filter (fun m => m % 5 ≠ 0)
  let S2 := (Ioc (n / 3) (n / 2)).filter (fun m => m % 5 ≠ 0)
  let S3 := (Ioc (n / 5) (n / 3)).filter (fun m => m % 5 ≠ 0)
  have hS_eq : ∑ m ∈ (Icc 1 n).filter (fun m => m % 5 ≠ 0), w m =
      ∑ m ∈ S1, (1 : ℝ) / m +
      (∑ m ∈ S2, (1 : ℝ) / (2 * m) + ∑ m ∈ S3, (1 : ℝ) / (6 * m)) := by
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [S1, S2, mem_filter, mem_Ioc] at hm1 hm2
      omega
    have hdisj13 : Disjoint S1 S3 := by
      rw [Finset.disjoint_left]
      intro m hm1 hm3
      simp only [S1, S3, mem_filter, mem_Ioc] at hm1 hm3
      omega
    have hdisj23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]
      intro m hm2 hm3
      simp only [S2, S3, mem_filter, mem_Ioc] at hm2 hm3
      omega
    have hUsub : S1 ∪ (S2 ∪ S3) ⊆ (Icc 1 n).filter (fun m => m % 5 ≠ 0) := by
      intro m hm
      simp only [S1, S2, S3, mem_union, mem_filter, mem_Ioc, mem_Icc] at hm ⊢
      rcases hm with ⟨⟨h1, h2⟩, h5⟩ | ⟨⟨h1, h2⟩, h5⟩ | ⟨⟨h1, h2⟩, h5⟩ <;> exact ⟨⟨by omega, by omega⟩, h5⟩
    have hzero : ∀ m ∈ (Icc 1 n).filter (fun m => m % 5 ≠ 0),
        m ∉ S1 ∪ (S2 ∪ S3) → w m = 0 := by
      intro m hm hnotin
      simp only [S1, S2, S3, mem_union, mem_filter, mem_Ioc, mem_Icc, not_or, not_and] at hm hnotin
      have hm5 : 5 * m ≤ n := by omega
      dsimp [w]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hsum_sub : ∑ m ∈ (Icc 1 n).filter (fun m => m % 5 ≠ 0), w m =
        ∑ m ∈ S1 ∪ (S2 ∪ S3), w m :=
      (Finset.sum_subset hUsub hzero).symm
    rw [hsum_sub, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj13⟩),
      Finset.sum_union hdisj23]
    have hs1 : ∑ m ∈ S1, w m = ∑ m ∈ S1, (1 : ℝ) / m := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [S1, mem_filter, mem_Ioc] at hm
      dsimp [w]; rw [if_pos (by omega)]
    have hs2 : ∑ m ∈ S2, w m = ∑ m ∈ S2, (1 : ℝ) / (2 * m) := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [S2, mem_filter, mem_Ioc] at hm
      dsimp [w]; rw [if_neg (by omega), if_pos (by omega)]
    have hs3 : ∑ m ∈ S3, w m = ∑ m ∈ S3, (1 : ℝ) / (6 * m) := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [S3, mem_filter, mem_Ioc] at hm
      dsimp [w]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [hs1, hs2, hs3]
  have hS1_bound : ∑ m ∈ S1, (1 : ℝ) / m ≤ (4 / 5) * (Real.log n - Real.log (n / 2 : ℕ)) + 1 / (n / 2 : ℕ) :=
    not_dvd_five_tail (n / 2) n (by omega) (by omega)
  have hS2_bound : ∑ m ∈ S2, (1 : ℝ) / (2 * m) ≤
      (1 / 2) * ((4 / 5) * (Real.log (n / 2 : ℕ) - Real.log (n / 3 : ℕ)) + 1 / (n / 3 : ℕ)) := by
    have hrew : ∑ m ∈ S2, (1 : ℝ) / (2 * m) = (1 / 2) * ∑ m ∈ S2, (1 : ℝ) / m := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [hrew]
    linarith [not_dvd_five_tail (n / 3) (n / 2) (by omega) (by omega)]
  have hS3_bound : ∑ m ∈ S3, (1 : ℝ) / (6 * m) ≤
      (1 / 6) * ((4 / 5) * (Real.log (n / 3 : ℕ) - Real.log (n / 5 : ℕ)) + 1 / (n / 5 : ℕ)) := by
    have hrew : ∑ m ∈ S3, (1 : ℝ) / (6 * m) = (1 / 6) * ∑ m ∈ S3, (1 : ℝ) / m := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [hrew]
    linarith [not_dvd_five_tail (n / 5) (n / 3) (by omega) (by omega)]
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
  have hi1 : 1 / ((n / 2 : ℕ) : ℝ) ≤ 1 / 1000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 1000 ≤ n / 2))
  have hi2 : 1 / ((n / 3 : ℕ) : ℝ) ≤ 1 / 666 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 666 ≤ n / 3))
  have hi3 : 1 / ((n / 5 : ℕ) : ℝ) ≤ 1 / 400 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 400 ≤ n / 5))
  have hl2d := Real.log_two_lt_d9
  have hl32 := log_three_halves_lt
  have hl53 := log_five_thirds_lt
  have hsplitA : ∑ a ∈ A, (1 : ℝ) / a = 1 / 5 + ∑ a ∈ A.erase 5, (1 : ℝ) / a := by
    rw [← Finset.add_sum_erase A _ h5]
    norm_num
  linarith

theorem case_five : ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → 5 ∈ A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n := by
  refine ⟨fun n => if n < 2000 then (n : ℝ) else 0, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2000] with n hn
    simp [show ¬ n < 2000 by omega]
  · intro n A hA h5
    by_cases hn : n < 2000
    · simp only [hn, if_true]
      have hcard : A.card ≤ n := by
        have := card_le_card hA.1
        simpa using this
      have hterm : ∀ a ∈ A, (1 : ℝ) / a ≤ 1 := by
        intro a ha
        have h1 : (1 : ℝ) ≤ a := by exact_mod_cast (mem_Icc.mp (hA.1 ha)).1
        rw [div_le_one (by linarith)]
        exact h1
      have hs := sum_le_sum hterm
      simp only [sum_const, nsmul_eq_mul, mul_one] at hs
      have hc : (A.card : ℝ) ≤ n := by exact_mod_cast hcard
      linarith
    · simp only [hn, if_false, add_zero]
      exact five_mem_le_one n (by omega) A hA h5

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1.H1 := by
  intro h1 h2 p hp hp5
  by_cases hp11 : 11 ≤ p
  · exact h2 p hp hp11
  · interval_cases p
    · exact case_five
    · exfalso; exact absurd hp (by norm_num)
    · exact h1
    · exfalso; exact absurd hp (by norm_num)
    · exfalso; exact absurd hp (by norm_num)
    · exfalso; exact absurd hp (by norm_num)

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1

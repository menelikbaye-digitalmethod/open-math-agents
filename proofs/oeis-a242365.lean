import OMAStatements.S_oeis_a242365
import Mathlib

namespace OMA.P_oeis_a242365

open OMA.S_oeis_a242365

/-!
## Part 1: Explicit graph-distance rank function `R : ℤ → ℕ`
-/

/-- Exact generation `n ≥ 1` at which integer `x` enters the Kimberling array `g(n)`. -/
private noncomputable def R (x : ℤ) : ℕ := by
  classical
  exact
    if x = 1 then 1
    else if x = 0 then 2
    else if x = -1 then 3
    else if x % 2 = 0 then R (x / 2) + 1
    else if x < 0 then R ((1 - x) / 2) + 2
    else
      let k : ℕ := ((x - 1) / 2).toNat
      if h : ∃ t : ℕ, k = 2 ^ t then Classical.choose h + 4
      else R (-((x - 1) / 2)) + 2
termination_by x.natAbs
decreasing_by all_goals omega

private lemma R_one : R 1 = 1 := by rw [R]; simp
private lemma R_zero : R 0 = 2 := by rw [R]; simp
private lemma R_neg_one : R (-1) = 3 := by rw [R]; simp

private lemma R_two_mul (k : ℤ) (hk : k ≠ 0) : R (2 * k) = R k + 1 := by
  rw [R]
  have h1 : 2 * k ≠ 1 := by omega
  have h0 : 2 * k ≠ 0 := by omega
  have hm1 : 2 * k ≠ -1 := by omega
  have hev : (2 * k) % 2 = 0 := by omega
  have hdiv : 2 * k / 2 = k := by omega
  simp [h1, h0, hm1, hev, hdiv]

private lemma R_pow2 (t : ℕ) : R ((2 : ℤ) ^ t) = t + 1 := by
  induction t with
  | zero => simp [R_one]
  | succ t ih =>
    have hpow : (2 : ℤ) ^ (t + 1) = 2 * (2 : ℤ) ^ t := by ring
    rw [hpow, R_two_mul _ (by positivity), ih]

private lemma R_neg_pow2 (t : ℕ) : R (-((2 : ℤ) ^ t)) = t + 3 := by
  induction t with
  | zero => simp [R_neg_one]
  | succ t ih =>
    have hpow : -((2 : ℤ) ^ (t + 1)) = 2 * (-((2 : ℤ) ^ t)) := by ring
    have hne : -((2 : ℤ) ^ t) ≠ 0 := neg_ne_zero.mpr (by positivity)
    rw [hpow, R_two_mul _ hne, ih]

private lemma R_odd_neg (k : ℤ) (hk : 1 ≤ k) : R (1 - 2 * k) = R k + 2 := by
  by_cases hk1 : k = 1
  · subst hk1; simp [R_neg_one, R_one]
  · rw [R]
    have h1 : 1 - 2 * k ≠ 1 := by omega
    have h0 : 1 - 2 * k ≠ 0 := by omega
    have hm1 : 1 - 2 * k ≠ -1 := by omega
    have hod : (1 - 2 * k) % 2 ≠ 0 := by omega
    have hlt : 1 - 2 * k < 0 := by omega
    have hdiv : (1 - (1 - 2 * k)) / 2 = k := by omega
    simp [h1, h0, hm1, hod, hlt, hdiv]

private lemma R_pow2_add_one (t : ℕ) : R (2 * (2 : ℤ) ^ t + 1) = t + 4 := by
  rw [R]
  have hpos : (1 : ℤ) ≤ 2 ^ t := by
    have : (1 : ℕ) ≤ 2 ^ t := Nat.one_le_two_pow
    exact_mod_cast this
  have h1 : 2 * (2 : ℤ) ^ t + 1 ≠ 1 := by omega
  have h0 : 2 * (2 : ℤ) ^ t + 1 ≠ 0 := by omega
  have hm1 : 2 * (2 : ℤ) ^ t + 1 ≠ -1 := by omega
  have hod : (2 * (2 : ℤ) ^ t + 1) % 2 ≠ 0 := by omega
  have hnotlt : ¬ (2 * (2 : ℤ) ^ t + 1 < 0) := by omega
  have htoNat : ((2 * (2 : ℤ) ^ t + 1 - 1) / 2).toNat = 2 ^ t := by
    have hdiv : (2 * (2 : ℤ) ^ t + 1 - 1) / 2 = (2 : ℤ) ^ t := by omega
    rw [hdiv]
    exact_mod_cast Int.toNat_natCast (2 ^ t)
  simp only [h1, h0, hm1, hod, hnotlt, ↓reduceIte]
  split_ifs with hex
  · have h : 2 ^ t = 2 ^ Classical.choose hex := htoNat.symm.trans (Classical.choose_spec hex)
    exact congrArg (· + 4) (Nat.pow_right_injective (by omega : 2 ≤ 2) h).symm
  · exfalso; exact hex ⟨t, htoNat⟩

private lemma R_odd_pos_not_pow2 (k : ℕ) (hk : 1 ≤ k) (hnp : ∀ t : ℕ, k ≠ 2 ^ t) :
    R (2 * (k : ℤ) + 1) = R (-(k : ℤ)) + 2 := by
  rw [R]
  have h1 : 2 * (k : ℤ) + 1 ≠ 1 := by omega
  have h0 : 2 * (k : ℤ) + 1 ≠ 0 := by omega
  have hm1 : 2 * (k : ℤ) + 1 ≠ -1 := by omega
  have hod : (2 * (k : ℤ) + 1) % 2 ≠ 0 := by omega
  have hnotlt : ¬ (2 * (k : ℤ) + 1 < 0) := by omega
  have hdiv : (2 * (k : ℤ) + 1 - 1) / 2 = (k : ℤ) := by omega
  have htoNat : ((2 * (k : ℤ) + 1 - 1) / 2).toNat = k := by rw [hdiv]; exact Int.toNat_natCast k
  simp only [h1, h0, hm1, hod, hnotlt, ↓reduceIte]
  split_ifs with hex
  · exfalso; rcases hex with ⟨t, ht⟩; rw [htoNat] at ht; exact hnp t ht
  · rw [hdiv]

private lemma R_ge_one (x : ℤ) : 1 ≤ R x := by
  rw [R]; dsimp only; split_ifs <;> omega

private lemma R_eq_one_iff (x : ℤ) : R x = 1 ↔ x = 1 := by
  constructor
  · intro h
    by_contra hne
    rw [R] at h
    simp only [hne, ↓reduceIte] at h
    split_ifs at h with h0 hm1 hev hlt hpow
    · omega
    · omega
    · have := R_ge_one (x / 2); omega
    · omega
    · omega
    · omega
  · rintro rfl; exact R_one

private lemma R_two_mul_le (x : ℤ) : R (2 * x) ≤ R x + 1 := by
  by_cases h0 : x = 0
  · subst h0; simp [R_zero]
  · rw [R_two_mul x h0]

private lemma R_one_sub_le (x : ℤ) : R (1 - x) ≤ R x + 1 := by
  by_cases hx0 : x = 0
  · subst hx0; simp [R_one, R_zero]
  by_cases hx1 : x = 1
  · subst hx1; simp [R_one, R_zero]
  by_cases hev : x % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
    have hk0 : k ≠ 0 := by omega
    by_cases hkpos : 0 < k
    · rw [R_odd_neg k (by omega), R_two_mul k hk0]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
      have hm1 : 1 ≤ m := by omega
      subst hm
      have h1sub : 1 - 2 * -(m : ℤ) = 2 * (m : ℤ) + 1 := by ring
      rw [h1sub, R_two_mul _ hk0]
      by_cases hpow : ∃ t : ℕ, m = 2 ^ t
      · rcases hpow with ⟨t, rfl⟩
        have hcast : ((2 ^ t : ℕ) : ℤ) = (2 : ℤ) ^ t := by push_cast; rfl
        rw [hcast, R_pow2_add_one t, R_neg_pow2 t]
        omega
      · rw [R_odd_pos_not_pow2 m hm1 (fun t ht => hpow ⟨t, ht⟩)]
  · by_cases hxneg : x < 0
    · obtain ⟨k, rfl⟩ : ∃ k : ℤ, x = 1 - 2 * k := ⟨(1 - x) / 2, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have h1sub : 1 - (1 - 2 * k) = 2 * k := by ring
      rw [h1sub, R_two_mul k (by omega), R_odd_neg k hk1]
      omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, x = 2 * (m : ℤ) + 1 := ⟨((x - 1) / 2).toNat, by omega⟩
      have hm1 : 1 ≤ m := by omega
      subst hm
      have h1sub : 1 - (2 * (m : ℤ) + 1) = 2 * -(m : ℤ) := by ring
      rw [h1sub, R_two_mul _ (by omega)]
      by_cases hpow : ∃ t : ℕ, m = 2 ^ t
      · rcases hpow with ⟨t, rfl⟩
        have hcast : ((2 ^ t : ℕ) : ℤ) = (2 : ℤ) ^ t := by push_cast; rfl
        rw [hcast, R_pow2_add_one t, R_neg_pow2 t]
        omega
      · rw [R_odd_pos_not_pow2 m hm1 (fun t ht => hpow ⟨t, ht⟩)]
        omega

private lemma R_neg_diff_not_pow2 (m : ℕ) (hm : 1 ≤ m) (hnp : ∀ t : ℕ, m ≠ 2 ^ t) :
    R (-(m : ℤ)) ≤ R (m : ℤ) + 1 ∧ R (m : ℤ) ≤ R (-(m : ℤ)) + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hev : m % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have hknp : ∀ t : ℕ, k ≠ 2 ^ t := fun t ht => hnp (t + 1) (by rw [ht, pow_succ'])
      have ⟨h1, h2⟩ := ih k (by omega) hk1 hknp
      have hpos : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; rfl
      have hneg : -((2 * k : ℕ) : ℤ) = 2 * -(k : ℤ) := by push_cast; ring
      rw [hneg, hpos, R_two_mul _ (by omega), R_two_mul _ (by omega)]
      omega
    · obtain ⟨b, rfl⟩ : ∃ b, m = 2 * b + 1 := ⟨m / 2, by omega⟩
      have hb1 : 1 ≤ b := by
        by_contra h0; exact hnp 0 (by omega)
      have hpos : ((2 * b + 1 : ℕ) : ℤ) = 2 * (b : ℤ) + 1 := by push_cast; rfl
      have hneg : -((2 * b + 1 : ℕ) : ℤ) = 1 - 2 * ((b : ℤ) + 1) := by push_cast; ring
      rw [hneg, hpos, R_odd_neg ((b : ℤ) + 1) (by omega)]
      by_cases hbpow : ∃ t : ℕ, b = 2 ^ t
      · rcases hbpow with ⟨t, rfl⟩
        have hcast : ((2 ^ t : ℕ) : ℤ) = (2 : ℤ) ^ t := by push_cast; rfl
        rw [hcast, R_pow2_add_one t]
        cases t with
        | zero =>
          simp only [pow_zero]
          have : (1 : ℤ) + 1 = 2 * 1 := by ring
          rw [this, R_two_mul 1 (by omega), R_one]; omega
        | succ t =>
          have hpow' : (2 : ℤ) ^ (t + 1) + 1 = 2 * (2 : ℤ) ^ t + 1 := by ring
          rw [hpow', R_pow2_add_one t]; omega
      · rw [R_odd_pos_not_pow2 b hb1 (fun t ht => hbpow ⟨t, ht⟩)]
        have h1 := R_one_sub_le (-(b : ℤ))
        have h2 := R_one_sub_le ((b : ℤ) + 1)
        have he1 : 1 - -(b : ℤ) = (b : ℤ) + 1 := by ring
        have he2 : 1 - ((b : ℤ) + 1) = -(b : ℤ) := by ring
        rw [he1] at h1; rw [he2] at h2
        omega

private lemma R_two_sub_le (x : ℤ) : R (2 - x) ≤ R x + 1 := by
  by_cases hx0 : x = 0
  · subst hx0
    have : (2 - 0 : ℤ) = 2 * 1 := by ring
    rw [this, R_two_mul 1 (by omega), R_one, R_zero]; omega
  by_cases hx1 : x = 1
  · subst hx1; simp [R_one]
  by_cases hx2 : x = 2
  · subst hx2
    have h2 : (2 : ℤ) = 2 * 1 := by ring
    rw [show (2 - 2 : ℤ) = 0 by ring, R_zero, h2, R_two_mul 1 (by omega), R_one]; omega
  by_cases hxm1 : x = -1
  · subst hxm1
    have h3 : (2 - (-1) : ℤ) = 2 * (2 : ℤ) ^ 0 + 1 := by ring
    rw [h3, R_pow2_add_one 0, R_neg_one]
  by_cases hev : x % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
    have h2sub : 2 - 2 * k = 2 * (1 - k) := by ring
    rw [h2sub, R_two_mul (1 - k) (by omega), R_two_mul k (by omega)]
    have := R_one_sub_le k
    omega
  · by_cases hxneg : x < 0
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, x = 1 - 2 * (m : ℤ) := ⟨((1 - x) / 2).toNat, by omega⟩
      have hm2 : 2 ≤ m := by omega
      subst hm
      have h2sub : 2 - (1 - 2 * (m : ℤ)) = 2 * (m : ℤ) + 1 := by ring
      rw [h2sub, R_odd_neg (m : ℤ) (by omega)]
      by_cases hpow : ∃ t : ℕ, m = 2 ^ t
      · rcases hpow with ⟨t, rfl⟩
        have hcast : ((2 ^ t : ℕ) : ℤ) = (2 : ℤ) ^ t := by push_cast; rfl
        rw [hcast, R_pow2_add_one t, R_pow2 t]
      · rw [R_odd_pos_not_pow2 m (by omega) (fun t ht => hpow ⟨t, ht⟩)]
        have := (R_neg_diff_not_pow2 m (by omega) (fun t ht => hpow ⟨t, ht⟩)).1
        omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, x = 2 * (m : ℤ) + 1 := ⟨((x - 1) / 2).toNat, by omega⟩
      have hm1 : 1 ≤ m := by omega
      subst hm
      have h2sub : 2 - (2 * (m : ℤ) + 1) = 1 - 2 * (m : ℤ) := by ring
      rw [h2sub, R_odd_neg (m : ℤ) (by omega)]
      by_cases hpow : ∃ t : ℕ, m = 2 ^ t
      · rcases hpow with ⟨t, rfl⟩
        have hcast : ((2 ^ t : ℕ) : ℤ) = (2 : ℤ) ^ t := by push_cast; rfl
        rw [hcast, R_pow2_add_one t, R_pow2 t]
        omega
      · rw [R_odd_pos_not_pow2 m hm1 (fun t ht => hpow ⟨t, ht⟩)]
        have := (R_neg_diff_not_pow2 m hm1 (fun t ht => hpow ⟨t, ht⟩)).2
        omega

private lemma exists_parent (x : ℤ) (hx : x ≠ 1) :
    ∃ y : ℤ, R y + 1 = R x ∧ (x = 2 * y ∨ x = 1 - y ∨ x = 2 - y) := by
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨1, by rw [R_one, R_zero], Or.inr (Or.inl (by ring))⟩
  by_cases hev : x % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
    exact ⟨k, (R_two_mul k (by omega)).symm, Or.inl rfl⟩
  by_cases hxneg : x < 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, x = 1 - 2 * k := ⟨(1 - x) / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    refine ⟨2 * k, ?_, Or.inr (Or.inl rfl)⟩
    rw [R_two_mul k (by omega), R_odd_neg k hk1]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, x = 2 * (m : ℤ) + 1 := ⟨((x - 1) / 2).toNat, by omega⟩
    have hm1 : 1 ≤ m := by omega
    subst hm
    by_cases hpow : ∃ t : ℕ, m = 2 ^ t
    · rcases hpow with ⟨t, rfl⟩
      have hcast : ((2 ^ t : ℕ) : ℤ) = (2 : ℤ) ^ t := by push_cast; rfl
      refine ⟨1 - 2 * (2 : ℤ) ^ t, ?_, Or.inr (Or.inr (by rw [hcast]; ring))⟩
      rw [hcast, R_pow2_add_one t, R_odd_neg ((2 : ℤ) ^ t) (by have : (1 : ℕ) ≤ 2 ^ t := Nat.one_le_two_pow; exact_mod_cast this), R_pow2 t]
    · refine ⟨-(2 * (m : ℤ)), ?_, Or.inr (Or.inl (by ring))⟩
      rw [show -(2 * (m : ℤ)) = 2 * -(m : ℤ) by ring, R_two_mul _ (by omega),
        R_odd_pos_not_pow2 m hm1 (fun t ht => hpow ⟨t, ht⟩)]

/-!
## Part 2: Exact characterization `x ∈ g n ↔ R x = n`
-/

private lemma step_spec (k : ℕ) :
    (∀ x : ℤ, x ∈ (step k).1 ↔ R x = k + 1) ∧
    (∀ x : ℤ, x ∈ (step k).2 ↔ R x ≤ k + 1) := by
  induction k with
  | zero =>
    constructor
    · intro x; simp only [step, Finset.mem_singleton, zero_add, R_eq_one_iff]
    · intro x; simp only [step, Finset.mem_singleton, zero_add]
      have hge := R_ge_one x
      constructor
      · rintro rfl; rw [R_one]
      · intro h; exact (R_eq_one_iff x).mp (by omega)
  | succ k ih =>
    have h1 : ∀ x : ℤ, x ∈ (step (k + 1)).1 ↔ R x = k + 2 := by
      intro x
      simp only [step, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, ih.1, ih.2]
      constructor
      · rintro ⟨(⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩, hnot⟩
        · have := R_two_mul_le y; omega
        · have := R_one_sub_le y; omega
        · have := R_two_sub_le y; omega
      · intro hRx
        have hx1 : x ≠ 1 := fun h => by rw [h, R_one] at hRx; omega
        obtain ⟨y, hyR, hxy⟩ := exists_parent x hx1
        refine ⟨?_, by omega⟩
        rcases hxy with rfl | rfl | rfl
        · exact Or.inl (Or.inl ⟨y, by omega, rfl⟩)
        · exact Or.inl (Or.inr ⟨y, by omega, rfl⟩)
        · exact Or.inr ⟨y, by omega, rfl⟩
    refine ⟨h1, fun x => ?_⟩
    have h2 : (step (k + 1)).2 = (step k).2 ∪ (step (k + 1)).1 := rfl
    rw [h2, Finset.mem_union, ih.2, h1]
    omega

private lemma mem_g_iff (n : ℕ) (hn : 1 ≤ n) (x : ℤ) : x ∈ g n ↔ R x = n := by
  unfold g
  have h := (step_spec (n - 1)).1 x
  have hadd : n - 1 + 1 = n := by omega
  rwa [hadd] at h

/-!
## Part 3: Exact Fibonacci count of positive elements in `g n`
-/

private def Pset (n : ℕ) : Finset ℤ := (g n).filter fun x => 0 < x
private def Nset (n : ℕ) : Finset ℤ := (g n).filter fun x => x < 0
private def PEset (n : ℕ) : Finset ℤ := (g n).filter fun x => 0 < x ∧ x % 2 = 0
private def POset (n : ℕ) : Finset ℤ := (g n).filter fun x => 0 < x ∧ x % 2 ≠ 0
private def NEset (n : ℕ) : Finset ℤ := (g n).filter fun x => x < 0 ∧ x % 2 = 0
private def NOset (n : ℕ) : Finset ℤ := (g n).filter fun x => x < 0 ∧ x % 2 ≠ 0

private lemma row_card_eq_Pset (n : ℕ) : (row n).card = (Pset n).card := by
  unfold row Pset
  refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
  omega

private lemma card_Pset_split (n : ℕ) : (Pset n).card = (PEset n).card + (POset n).card := by
  have hu : Pset n = PEset n ∪ POset n := by
    ext x; simp only [Pset, PEset, POset, Finset.mem_union, Finset.mem_filter]
    tauto
  have hd : Disjoint (PEset n) (POset n) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [PEset, POset, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
  rw [hu, Finset.card_union_of_disjoint hd]

private lemma card_Nset_split (n : ℕ) : (Nset n).card = (NEset n).card + (NOset n).card := by
  have hu : Nset n = NEset n ∪ NOset n := by
    ext x; simp only [Nset, NEset, NOset, Finset.mem_union, Finset.mem_filter]
    tauto
  have hd : Disjoint (NEset n) (NOset n) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [NEset, NOset, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
  rw [hu, Finset.card_union_of_disjoint hd]

private lemma card_PEset (n : ℕ) (hn : 2 ≤ n) : (PEset n).card = (Pset (n - 1)).card := by
  refine (Finset.card_bij (fun x _ => 2 * x) ?_ ?_ ?_).symm
  · intro x hx
    rw [Pset, Finset.mem_filter, mem_g_iff (n - 1) (by omega)] at hx
    rw [PEset, Finset.mem_filter, mem_g_iff n (by omega)]
    exact ⟨by rw [R_two_mul x (by omega), hx.1]; omega, by omega, by omega⟩
  · intro x _ y _ h; omega
  · intro y hy
    rw [PEset, Finset.mem_filter, mem_g_iff n (by omega)] at hy
    refine ⟨y / 2, ?_, by omega⟩
    rw [Pset, Finset.mem_filter, mem_g_iff (n - 1) (by omega)]
    have hmul : 2 * (y / 2) = y := by omega
    have hR := R_two_mul (y / 2) (by omega)
    rw [hmul, hy.1] at hR
    exact ⟨by omega, by omega⟩

private lemma card_NEset (n : ℕ) (hn : 4 ≤ n) : (NEset n).card = (Nset (n - 1)).card := by
  refine (Finset.card_bij (fun x _ => 2 * x) ?_ ?_ ?_).symm
  · intro x hx
    rw [Nset, Finset.mem_filter, mem_g_iff (n - 1) (by omega)] at hx
    rw [NEset, Finset.mem_filter, mem_g_iff n (by omega)]
    exact ⟨by rw [R_two_mul x (by omega), hx.1]; omega, by omega, by omega⟩
  · intro x _ y _ h; omega
  · intro y hy
    rw [NEset, Finset.mem_filter, mem_g_iff n (by omega)] at hy
    refine ⟨y / 2, ?_, by omega⟩
    rw [Nset, Finset.mem_filter, mem_g_iff (n - 1) (by omega)]
    have hmul : 2 * (y / 2) = y := by omega
    have hR := R_two_mul (y / 2) (by omega)
    rw [hmul, hy.1] at hR
    exact ⟨by omega, by omega⟩

private lemma card_NOset (n : ℕ) (hn : 3 ≤ n) : (NOset n).card = (PEset (n - 1)).card := by
  refine (Finset.card_bij (fun x _ => 1 - x) ?_ ?_ ?_).symm
  · intro x hx
    rw [PEset, Finset.mem_filter, mem_g_iff (n - 1) (by omega)] at hx
    rw [NOset, Finset.mem_filter, mem_g_iff n (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
    have hR := R_two_mul k (by omega)
    rw [hx.1] at hR
    exact ⟨by rw [R_odd_neg k (by omega)]; omega, by omega, by omega⟩
  · intro x _ y _ h; omega
  · intro y hy
    rw [NOset, Finset.mem_filter, mem_g_iff n (by omega)] at hy
    refine ⟨1 - y, ?_, by ring⟩
    rw [PEset, Finset.mem_filter, mem_g_iff (n - 1) (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, y = 1 - 2 * k := ⟨(1 - y) / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hR := R_odd_neg k hk1
    rw [hy.1] at hR
    have h1sub : 1 - (1 - 2 * k) = 2 * k := by ring
    rw [h1sub, R_two_mul k (by omega)]
    exact ⟨by omega, by omega, by omega⟩

private lemma card_POset (n : ℕ) (hn : 5 ≤ n) : (POset n).card = (NEset (n - 1)).card := by
  let e_in : ℤ := -((2 : ℤ) ^ (n - 4))
  let e_out : ℤ := 2 * (2 : ℤ) ^ (n - 4) + 1
  have he_in : e_in ∈ NEset (n - 1) := by
    rw [NEset, Finset.mem_filter, mem_g_iff (n - 1) (by omega)]
    have hpos : (1 : ℕ) ≤ 2 ^ (n - 4) := Nat.one_le_two_pow
    have hpow2 : 2 ∣ 2 ^ (n - 4) := dvd_pow_self 2 (by omega)
    refine ⟨by rw [show e_in = -((2 : ℤ) ^ (n - 4)) from rfl, R_neg_pow2]; omega, ?_, ?_⟩
    · dsimp [e_in]; exact neg_lt_zero.mpr (by positivity)
    · dsimp [e_in]; rcases hpow2 with ⟨q, hq⟩
      have : -((2 : ℤ) ^ (n - 4)) = 2 * -(q : ℤ) := by
        have hq' : ((2 ^ (n - 4) : ℕ) : ℤ) = 2 * (q : ℤ) := by exact_mod_cast hq
        push_cast at hq'; linarith
      omega
  have he_out : e_out ∈ POset n := by
    rw [POset, Finset.mem_filter, mem_g_iff n (by omega)]
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (n - 4) := by positivity
    exact ⟨by rw [show e_out = 2 * (2 : ℤ) ^ (n - 4) + 1 from rfl, R_pow2_add_one]; omega, by dsimp [e_out]; omega, by dsimp [e_out]; omega⟩
  have hbij : ((NEset (n - 1)).erase e_in).card = ((POset n).erase e_out).card := by
    refine Finset.card_bij (fun x _ => 1 - x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_erase, NEset, Finset.mem_filter, mem_g_iff (n - 1) (by omega)] at hx
      obtain ⟨hne, hRx, hxlt, hxev⟩ := hx
      obtain ⟨m, hm⟩ : ∃ m : ℕ, x = -(2 * (m : ℤ)) := ⟨((-x) / 2).toNat, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hnp : ∀ t : ℕ, m ≠ 2 ^ t := by
        intro t ht
        have hRm : R x = t + 4 := by
          rw [hm, show -(2 * (m : ℤ)) = -((2 : ℤ) ^ (t + 1)) by rw [ht]; push_cast; ring, R_neg_pow2]
        have ht_eq : t = n - 5 := by omega
        apply hne
        rw [hm, ht, ht_eq]
        dsimp [e_in]
        have heq : n - 5 + 1 = n - 4 := by omega
        push_cast; rw [← heq]; ring
      rw [Finset.mem_erase, POset, Finset.mem_filter, mem_g_iff n (by omega)]
      have h1sub : 1 - x = 2 * (m : ℤ) + 1 := by omega
      have hne_out : 1 - x ≠ e_out := by
        intro heq; dsimp [e_out] at heq
        have : (m : ℤ) = (2 : ℤ) ^ (n - 4) := by omega
        exact hnp (n - 4) (by exact_mod_cast this)
      have hR2 : R x = R (-(m : ℤ)) + 1 := by
        rw [hm, show -(2 * (m : ℤ)) = 2 * -(m : ℤ) by ring, R_two_mul _ (by omega)]
      refine ⟨hne_out, ?_, by omega, by omega⟩
      rw [h1sub, R_odd_pos_not_pow2 m hm1 hnp]
      omega
    · intro x _ y _ h; omega
    · intro y hy
      rw [Finset.mem_erase, POset, Finset.mem_filter, mem_g_iff n (by omega)] at hy
      obtain ⟨hne, hRy, hylt, hyod⟩ := hy
      obtain ⟨m, hm⟩ : ∃ m : ℕ, y = 2 * (m : ℤ) + 1 := ⟨((y - 1) / 2).toNat, by omega⟩
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hm
        rw [show y = 1 by omega, R_one] at hRy; omega
      have hnp : ∀ t : ℕ, m ≠ 2 ^ t := by
        intro t ht
        have hRt : R y = t + 4 := by
          rw [hm, ht]; push_cast; exact R_pow2_add_one t
        have ht_eq : t = n - 4 := by omega
        apply hne
        rw [hm, ht, ht_eq]; dsimp [e_out]
      refine ⟨1 - y, ?_, by ring⟩
      rw [Finset.mem_erase, NEset, Finset.mem_filter, mem_g_iff (n - 1) (by omega)]
      have h1sub : 1 - y = 2 * -(m : ℤ) := by omega
      have hne_in : 1 - y ≠ e_in := by
        intro heq; dsimp [e_in] at heq
        have hev : (2 : ℤ) ^ (n - 4) = 2 * (2 : ℤ) ^ (n - 5) := by
          have : n - 4 = (n - 5) + 1 := by omega
          rw [this, pow_succ']
        have : (m : ℤ) = (2 : ℤ) ^ (n - 5) := by omega
        exact hnp (n - 5) (by exact_mod_cast this)
      have hRy' := R_odd_pos_not_pow2 m hm1 hnp
      rw [← hm, hRy] at hRy'
      refine ⟨hne_in, ?_, by omega, by omega⟩
      rw [h1sub, R_two_mul _ (by omega)]
      omega
  have hc1 := Finset.card_erase_of_mem he_in
  have hc2 := Finset.card_erase_of_mem he_out
  have hpos1 : 1 ≤ (NEset (n - 1)).card := Finset.card_pos.mpr ⟨e_in, he_in⟩
  have hpos2 : 1 ≤ (POset n).card := Finset.card_pos.mpr ⟨e_out, he_out⟩
  omega

private lemma card_Pset_Nset_fib (n : ℕ) (hn : 3 ≤ n) :
    (Pset n).card = Nat.fib (n - 1) ∧ (Nset n).card = Nat.fib (n - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : n = 3
    · subst h3; decide
    by_cases h4 : n = 4
    · subst h4; decide
    have hn5 : 5 ≤ n := by omega
    have ⟨hP1, hN1⟩ := ih (n - 1) (by omega) (by omega)
    have ⟨hP2, hN2⟩ := ih (n - 2) (by omega) (by omega)
    have hP : (Pset n).card = (Pset (n - 1)).card + (Nset (n - 2)).card := by
      rw [card_Pset_split n, card_PEset n (by omega), card_POset n hn5, card_NEset (n - 1) (by omega)]
      rfl
    have hN : (Nset n).card = (Nset (n - 1)).card + (Pset (n - 2)).card := by
      rw [card_Nset_split n, card_NEset n (by omega), card_NOset n (by omega), card_PEset (n - 1) (by omega)]
      rfl
    have hfib : Nat.fib (n - 1) = Nat.fib (n - 2) + Nat.fib (n - 3) := by
      have h1 : n - 1 = (n - 3) + 2 := by omega
      have h2 : n - 2 = (n - 3) + 1 := by omega
      rw [h1, h2, Nat.fib_add_two, add_comm]
    have hs1 : n - 1 - 1 = n - 2 := by omega
    have hs2 : n - 2 - 1 = n - 3 := by omega
    rw [hs1] at hP1 hN1
    rw [hs2] at hP2 hN2
    omega

private lemma proof_main : type_of% @OMA.S_oeis_a242365.main := by
  intro n hn
  rw [row_card_eq_Pset]
  by_cases h2 : n = 2
  · subst h2; decide
  · exact (card_Pset_Nset_fib n (by omega)).1

end OMA.P_oeis_a242365

theorem OMA.solution : type_of% @OMA.S_oeis_a242365.main :=
  OMA.P_oeis_a242365.proof_main

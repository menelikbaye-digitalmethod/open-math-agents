import FormalConjectures.ErdosProblems.«186»

-- Problem: Erdős Problem 186 — bosznay
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/186.lean:93 (declaration Erdos186.erdos_186.variants.bosznay)
-- Credit: @vkascheev (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! A construction of non-averaging sets using the first two moments. -/

open Finset Filter
open scoped BigOperators

namespace BosznayProof

def encode (k i : ℕ) : ℕ := (k ^ 3 + 1) * i + i ^ 2

theorem encode_strictMono (k : ℕ) : StrictMono (encode k) := fun i j h => by
  unfold encode
  exact add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (Nat.zero_lt_succ _)) (pow_le_pow_left' h.le 2)

theorem moments {k j : ℕ} {T : Finset ℕ} (hj : j ≤ k) (hT : T ⊆ Icc 1 k)
    (heq : (∑ i ∈ T, encode k i) = T.card * encode k j) :
    (∑ i ∈ T, i) = T.card * j ∧ (∑ i ∈ T, i ^ 2) = T.card * j ^ 2 := by
  have hcard : T.card ≤ k := by simpa using card_le_card hT
  have hj_sq : T.card * j ^ 2 ≤ k ^ 3 := by
    simpa only [pow_succ' k 2] using Nat.mul_le_mul hcard (pow_le_pow_left' hj 2)
  have hsum_sq : (∑ i ∈ T, i ^ 2) ≤ k ^ 3 :=
    (sum_le_card_nsmul T _ (k ^ 2) fun i hi => pow_le_pow_left' (mem_Icc.1 (hT hi)).2 2).trans
      (by rw [smul_eq_mul, pow_succ' k 2]; exact Nat.mul_le_mul_right _ hcard)
  simp only [encode, sum_add_distrib] at heq
  rw [← mul_sum T (fun i => i) (k ^ 3 + 1), Nat.mul_add, show T.card * ((k ^ 3 + 1) * j) =
    (k ^ 3 + 1) * (T.card * j) by ring] at heq
  have hs := congrArg (fun n : ℕ => n % (k ^ 3 + 1)) heq
  change ((_ + ∑ i ∈ T, i ^ 2) % (k ^ 3 + 1)) = ((_ + T.card * j ^ 2) % (k ^ 3 + 1)) at hs
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hsum_sq),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj_sq)] at hs
  refine ⟨?_, hs⟩
  rw [hs] at heq
  exact Nat.mul_left_cancel (Nat.zero_lt_succ (k ^ 3)) (Nat.add_right_cancel heq)

theorem equal_of_moments {j : ℕ} {T : Finset ℕ}
    (h₁ : (∑ i ∈ T, i) = T.card * j)
    (h₂ : (∑ i ∈ T, i ^ 2) = T.card * j ^ 2)
    {i : ℕ} (hi : i ∈ T) : i = j := by
  have h₁' : (∑ x ∈ T, (x : ℤ)) = (T.card : ℤ) * (j : ℤ) := by rw [← Nat.cast_sum]; exact_mod_cast h₁
  have h₂' : (∑ x ∈ T, (x : ℤ) ^ 2) = (T.card : ℤ) * (j : ℤ) ^ 2 := by exact_mod_cast h₂
  have hzero : (∑ x ∈ T, ((x : ℤ) - j) ^ 2) = 0 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul, h₁', h₂']
    ring
  have := (sum_eq_zero_iff_of_nonneg (s := T) (fun x _ => sq_nonneg ((x : ℤ) - j))).1 hzero i hi
  exact_mod_cast sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem nonAveraging (k : ℕ) : Erdos186.NonAveraging ((Icc 1 k).image (encode k)) := by
  intro a ha S hS hcard heq
  obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
  obtain ⟨T, hT, rfl⟩ := subset_image_iff.mp fun _ hx => (mem_erase.mp (hS hx)).2
  have hinj := (encode_strictMono k).injective
  rw [card_image_of_injective _ hinj] at hcard heq
  rw [sum_image (fun _ _ _ _ h => hinj h)] at heq
  obtain ⟨h₁, h₂⟩ := moments (mem_Icc.mp hj).2 hT heq
  obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < T.card)
  exact (mem_erase.mp (hS (mem_image_of_mem (encode k) hi))).1
    (congrArg (encode k) (equal_of_moments h₁ h₂ hi))

theorem encode_bound {k : ℕ} (hk : 1 ≤ k) : encode k k ≤ (2 * k) ^ 4 := by
  have h1 : k ≤ k^4 := by simpa using Nat.pow_le_pow_right hk (show 1 ≤ 4 by decide)
  have h2 : k^2 ≤ k^4 := Nat.pow_le_pow_right hk (by decide)
  unfold encode
  rw [mul_pow]
  nlinarith

theorem lower_bound {N k : ℕ} (hk : 1 ≤ k) (hN : (2 * k) ^ 4 ≤ N) :
    k ≤ Erdos186.F N := by
  have hm := (encode_strictMono k).monotone
  have hcard : ((Icc 1 k).image (encode k)).card = k := by
    simp [card_image_of_injective _ (encode_strictMono k).injective]
  rw [← hcard]
  refine Erdos186.card_le_F (fun a ha => ?_) (nonAveraging k)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
  exact mem_Icc.mpr ⟨(show 1 ≤ encode k 1 by simp [encode]).trans (hm hi₁),
    (hm hi₂).trans ((encode_bound hk).trans hN)⟩

end BosznayProof

theorem OMA.solution : type_of% @Erdos186.erdos_186.variants.bosznay := by
  refine ⟨1 / 4, by norm_num, eventually_atTop.mpr ⟨256, fun N hN => ?_⟩⟩
  set r := (N : ℝ) ^ ((1 : ℝ) / 4) with hrd
  have hr : 0 ≤ r := by positivity
  have hr_pow : r ^ 4 = (N : ℝ) := by
    rw [hrd, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hr4 : 4 ≤ r := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.1 h) hr (by norm_num : (4 : ℕ) ≠ 0)
    have : (256 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
  have hk : 1 ≤ ⌊r / 2⌋₊ := Nat.le_floor (by norm_num; linarith)
  have h2 := Nat.floor_le (show 0 ≤ r / 2 by positivity)
  have h3 := Nat.lt_floor_add_one (r / 2)
  have hpow : (2 * ⌊r / 2⌋₊) ^ 4 ≤ N := by
    exact_mod_cast hr_pow ▸ pow_le_pow_left₀ (by positivity) (by linarith : 2 * (⌊r / 2⌋₊ : ℝ) ≤ r) 4
  have hF : (⌊r / 2⌋₊ : ℝ) ≤ (Erdos186.F N : ℝ) := by
    exact_mod_cast BosznayProof.lower_bound hk hpow
  change (1 / 4) * r ≤ (Erdos186.F N : ℝ)
  linarith

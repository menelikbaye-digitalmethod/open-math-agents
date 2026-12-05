import OMAReductions.R_Erdos39_erdos_39_R2

/-!
# Reduction `Erdos39.erdos_39.R2.H1.R1` — polynomial-envelope dyadic Sidon blocks

The step asks one envelope `g : ℕ -> ℕ` to do two jobs at once: be sub-exponential
(`g j ^ r <= 2 ^ j` eventually, for every `r`) and be the size loss of a dyadic Sidon block packing.
This file fixes the envelope to the concrete polynomial `g j = (j + 2) ^ 2` and splits the jobs.

* The block core: blocks in `[2^j, 2^(j+1))`, each Sidon, with `2 ^ j <= (B j).card ^ 2 * (j + 2) ^ 4`,
  separating positive differences at every pair of distinct scales. That separation is demanded
  for all `i < j`, so it is stronger than the window `2 ^ j <= (2 ^ i * (4 * g j)) ^ 2` the step asks
  for, and the envelope is named, not existentially quantified.
* The envelope claim: a polynomial is sub-exponential on the dyadic scale. It is arithmetic, so it
  is discharged below and the step solver keeps only the combinatorics.
-/

-- Credit: @DataCraftsmanAU

namespace OMA.R_Erdos39_erdos_39_R2_H1_R1

open Finset

/-- Dyadic Sidon blocks at the concrete polynomial envelope, with cross-scale difference separation
at every pair of distinct scales. -/
def H1 : Prop :=
  ∃ B : ℕ -> Finset ℕ,
    (∀ j, B j ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1))) ∧
    (∀ j, IsSidon ((B j : Finset ℕ) : Set ℕ)) ∧
    (∀ j, 2 ^ j ≤ (B j).card ^ 2 * (j + 2) ^ 4) ∧
    ∀ i j, i < j -> ∀ a ∈ B i, ∀ b ∈ B i, ∀ u ∈ B j, ∀ v ∈ B j, b < a -> v < u -> a - b ≠ u - v

/-- The concrete polynomial envelope is sub-exponential on the dyadic scale. -/
def H2 : Prop :=
  ∀ r ≥ 1, ∃ J, ∀ j ≥ J, ((j + 2) ^ 2) ^ r ≤ 2 ^ j

/-- `k ^ 2 <= 2 ^ (2 * k - 1)`, all `k`. From `2 * k ^ 2 + 1 <= 2 ^ (2 * k)`. -/
lemma sq_le_two_pow_pred {k : ℕ} : k ^ 2 ≤ 2 ^ (2 * k - 1) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; norm_num
  · have h1 : 2 * k ^ 2 ≤ 2 ^ (2 * k) :=
      (Nat.le_add_right (2 * k ^ 2) 1).trans (Nat.two_mul_sq_add_one_le_two_pow_two_mul k)
    have h2 : 2 * 2 ^ (2 * k - 1) = 2 ^ (2 * k) := by
      have hpos : 1 ≤ 2 * k := by omega
      calc 2 * 2 ^ (2 * k - 1) = 2 ^ (2 * k - 1) * 2 := by ring
        _ = 2 ^ ((2 * k - 1) + 1) := by rw [pow_succ]
        _ = 2 ^ (2 * k) := by rw [Nat.sub_add_cancel hpos]
    rw [← h2] at h1
    exact Nat.le_of_mul_le_mul_left h1 (by norm_num : (0 : ℕ) < 2)

/-- `(2 * n - 1) * n + n = 2 * n ^ 2` for `n >= 1`. -/
lemma mul_pred_mul_add {n : ℕ} (hn : 1 ≤ n) : n + (2 * n - 1) * n = 2 * n ^ 2 := by
  cases n with
  | zero => omega
  | succ m =>
    have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h1, Nat.add_mul, Nat.mul_add, Nat.pow_two]
    nlinarith

/-- The induction base: `(2 * n ^ 2) ^ n <= 2 ^ (2 * n ^ 2)`. -/
lemma base_pow_le_two_pow {n : ℕ} (hn : 1 ≤ n) : (2 * n ^ 2) ^ n ≤ 2 ^ (2 * n ^ 2) := by
  calc (2 * n ^ 2) ^ n = 2 ^ n * (n ^ 2) ^ n := by rw [Nat.mul_pow]
    _ ≤ 2 ^ n * (2 ^ (2 * n - 1)) ^ n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sq_le_two_pow_pred (k := n)) n)
    _ = 2 ^ n * 2 ^ ((2 * n - 1) * n) := by rw [← pow_mul]
    _ = 2 ^ (n + (2 * n - 1) * n) := by rw [← pow_add]
    _ = 2 ^ (2 * n ^ 2) := by rw [mul_pred_mul_add hn]

/-- `(j + 1) ^ n <= 2 * j ^ n` once `2 * n <= j`. The ratio `(1 + 1/j) ^ n` is at most
`Real.exp (1/2)`, and `Real.log 2 > 0.693` puts that below 2. -/
lemma succ_pow_le_two_mul_pow {n j : ℕ} (hn : 1 ≤ n) (hj : 2 * n ≤ j) :
    (j + 1) ^ n ≤ 2 * j ^ n := by
  have hmono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ n ≤ b ^ n := by gcongr
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hjr : (2 : ℝ) * (n : ℝ) <= (j : ℝ) := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < (j : ℝ) := by linarith
  have h2n0 : (0 : ℝ) < 2 * (n : ℝ) := mul_pos zero_lt_two hn0
  have hexp : Real.exp ((n : ℝ) * (1 / (2 * (n : ℝ)))) <= Real.exp (1 / 2) :=
    Real.exp_le_exp.mpr (by field_simp; linarith)
  have hb1 : 1 + 1 / (j : ℝ) <= 1 + 1 / (2 * (n : ℝ)) := by
    have hdiv : (1 : ℝ) / (j : ℝ) <= 1 / (2 * (n : ℝ)) :=
      one_div_le_one_div_of_le h2n0 hjr
    exact add_le_add_right hdiv 1
  have hb2 : 1 + 1 / (2 * (n : ℝ)) <= Real.exp (1 / (2 * (n : ℝ))) := by
    have h := Real.add_one_le_exp (1 / (2 * (n : ℝ)))
    linarith
  have hexp2 : Real.exp (1 / 2) <= 2 := by
    have hlog : (1 / 2 : ℝ) <= Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  have hratio : (((j : ℝ) + 1) / j) ^ n <= Real.exp (1 / 2) := by
    rw [show ((j : ℝ) + 1) / j = 1 + 1 / (j : ℝ) by field_simp]
    calc (1 + 1 / (j : ℝ)) ^ n <= (1 + 1 / (2 * (n : ℝ))) ^ n := hmono (by positivity) hb1
      _ <= (Real.exp (1 / (2 * (n : ℝ)))) ^ n := hmono (by positivity) hb2
      _ = Real.exp ((n : ℝ) * (1 / (2 * (n : ℝ)))) := by rw [Real.exp_nat_mul]
      _ <= Real.exp (1 / 2) := hexp
  have hmain : ((j : ℝ) + 1) ^ n <= (j : ℝ) ^ n * 2 := by
    have hpow : (j : ℝ) ^ n * (((j : ℝ) + 1) / j) ^ n = ((j : ℝ) + 1) ^ n := by
      rw [← mul_pow]
      field_simp
    calc ((j : ℝ) + 1) ^ n = (j : ℝ) ^ n * (((j : ℝ) + 1) / j) ^ n := hpow.symm
      _ ≤ (j : ℝ) ^ n * Real.exp (1 / 2) :=
        mul_le_mul_of_nonneg_left hratio (pow_nonneg (by positivity) n)
      _ ≤ (j : ℝ) ^ n * 2 := mul_le_mul_of_nonneg_left hexp2 (pow_nonneg (by positivity) n)
  exact_mod_cast (hmain.trans (le_of_eq (mul_comm _ _)))

/-- `j ^ n <= 2 ^ j` once `2 * n ^ 2 <= j`: the exponential beats every fixed polynomial. -/
lemma pow_le_two_pow_of_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ j : ℕ, 2 * n ^ 2 ≤ j -> j ^ n ≤ 2 ^ j := by
  intro j
  induction' j with j ih
  · intro h; nlinarith
  · intro hj
    rcases Nat.eq_or_lt_of_le hj with he | hj'
    · rw [← he]; exact base_pow_le_two_pow hn
    · have hjj : 2 * n ^ 2 ≤ j := by omega
      calc (j + 1) ^ n ≤ 2 * j ^ n := succ_pow_le_two_mul_pow hn (by nlinarith)
        _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 (ih hjj)
        _ = 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- The envelope claim is arithmetic, so it is discharged here. -/
theorem envelope_subexponential : H2 := by
  intro r hr
  refine (⟨32 * r ^ 2, ?_⟩)
  intro j hj
  have hn : 1 ≤ 4 * r := by omega
  have hkey : j ^ (4 * r) ≤ 2 ^ j :=
    pow_le_two_pow_of_le hn j (show 2 * (4 * r) ^ 2 ≤ j by
      rw [show (2 : ℕ) * (4 * r) ^ 2 = 32 * r ^ 2 by ring]; exact hj)
  have hj2 : (2 : ℕ) ≤ j := by nlinarith
  have hsq : j + 2 ≤ j ^ 2 := by nlinarith
  calc ((j + 2) ^ 2) ^ r = (j + 2) ^ (2 * r) := by rw [← pow_mul]
    _ ≤ (j ^ 2) ^ (2 * r) := Nat.pow_le_pow_left hsq (2 * r)
    _ = j ^ (4 * r) := by rw [← pow_mul, show (2 : ℕ) * (2 * r) = 4 * r by ring]
    _ ≤ 2 ^ j := hkey

theorem main : H1 → H2 → OMA.R_Erdos39_erdos_39_R2.H1 := by
  intro hblocks henv
  obtain ⟨B, hIco, hSidon, hsize, hsep⟩ := hblocks
  refine (⟨fun j => (j + 2) ^ 2, 1, fun j => Nat.one_le_pow 2 (j + 2) (by omega), henv, ?_⟩)
  intro N
  refine (⟨B, hIco, hSidon, ?_, ?_⟩)
  · intro j _ _
    have he : (((j + 2) ^ 2) ^ 2 : ℕ) = (j + 2) ^ 4 := by
      rw [← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num]
    rw [he]; exact hsize j
  · intro i j hij _
    exact hsep i j hij

end OMA.R_Erdos39_erdos_39_R2_H1_R1

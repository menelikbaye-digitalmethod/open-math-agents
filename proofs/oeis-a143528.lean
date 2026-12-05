import OMAStatements.S_oeis_a143528
import Mathlib

namespace OMA.A143528Proof

open OMA.S_oeis_a143528

section Pell

lemma cH_zero : cH 0 = 1 := rfl
lemma cH_one : cH 1 = 3 := rfl
lemma cH_succ_succ (n : ℕ) : cH (n + 2) = 2 * cH (n + 1) + cH n := rfl

lemma cK_zero : cK 0 = 1 := rfl
lemma cK_one : cK 1 = 2 := rfl
lemma cK_succ_succ (n : ℕ) : cK (n + 2) = 2 * cK (n + 1) + cK n := rfl

lemma cH_ge_succ : ∀ n : ℕ, (n : ℤ) + 1 ≤ cH n
  | 0 => by simp [cH_zero]
  | 1 => by simp [cH_one]
  | n + 2 => by
    have h0 := cH_ge_succ n
    have h1 := cH_ge_succ (n + 1)
    rw [cH_succ_succ]
    omega

lemma cK_ge_succ : ∀ n : ℕ, (n : ℤ) + 1 ≤ cK n
  | 0 => by simp [cK_zero]
  | 1 => by simp [cK_one]
  | n + 2 => by
    have h0 := cK_ge_succ n
    have h1 := cK_ge_succ (n + 1)
    rw [cK_succ_succ]
    omega

lemma cH_pos (n : ℕ) : 0 < cH n := by
  have := cH_ge_succ n
  omega

lemma cK_pos (n : ℕ) : 0 < cK n := by
  have := cK_ge_succ n
  omega

lemma cK_lt_cK_succ (n : ℕ) : cK n < cK (n + 1) := by
  cases n with
  | zero => simp [cK_zero, cK_one]
  | succ m =>
    have hm := cK_pos m
    have hm1 := cK_pos (m + 1)
    rw [cK_succ_succ]
    omega

lemma cK_mono : Monotone cK := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (cK_lt_cK_succ _).le

private lemma pell_aux (n : ℕ) :
    (cH n ^ 2 - 2 * cK n ^ 2 = (-1 : ℤ) ^ (n + 1)) ∧
    (cH (n + 1) ^ 2 - 2 * cK (n + 1) ^ 2 = (-1 : ℤ) ^ (n + 2)) ∧
    (cH (n + 1) * cH n - 2 * cK (n + 1) * cK n = (-1 : ℤ) ^ (n + 1)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [cH_zero, cH_one, cK_zero, cK_one]
  | succ n ih =>
    rcases ih with ⟨h0, h1, hq⟩
    refine ⟨h1, ?_, ?_⟩
    · rw [show n + 1 + 1 = n + 2 from rfl, cH_succ_succ, cK_succ_succ,
        show n + 1 + 2 = (n + 1) + 2 from rfl, pow_add]
      linear_combination 4 * h1 + 4 * hq + h0
    · rw [show n + 1 + 1 = n + 2 from rfl, cH_succ_succ, cK_succ_succ, pow_succ]
      linear_combination 2 * h1 + hq

lemma cH_cK_pell (n : ℕ) : cH n ^ 2 - 2 * cK n ^ 2 = (-1 : ℤ) ^ (n + 1) :=
  (pell_aux n).1

lemma cH_cK_det (n : ℕ) : cH (n + 1) * cK n - cK (n + 1) * cH n = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [cH_zero, cH_one, cK_zero, cK_one]
  | succ n ih =>
    rw [cH_succ_succ, cK_succ_succ, pow_succ]
    linear_combination -ih

lemma det_even_succ_odd (i : ℕ) :
    cH (2 * i + 1) * cK (2 * i) - cK (2 * i + 1) * cH (2 * i) = 1 := by
  have h := cH_cK_det (2 * i)
  simpa using h

lemma det_odd_pred_even (j : ℕ) :
    cH (2 * j + 1) * cK (2 * j + 2) - cK (2 * j + 1) * cH (2 * j + 2) = 1 := by
  have h := cH_cK_det (2 * j + 1)
  have hpow : (-1 : ℤ) ^ (2 * j + 1) = -1 := by simp [pow_add]
  linarith

lemma cH_four_step (n : ℕ) : cH (n + 4) + cH n = 6 * cH (n + 2) := by
  rw [show n + 4 = (n + 2) + 2 from rfl, cH_succ_succ,
      show n + 2 + 1 = (n + 1) + 2 from rfl, cH_succ_succ, cH_succ_succ]
  ring

lemma cK_four_step (n : ℕ) : cK (n + 4) + cK n = 6 * cK (n + 2) := by
  rw [show n + 4 = (n + 2) + 2 from rfl, cK_succ_succ,
      show n + 2 + 1 = (n + 1) + 2 from rfl, cK_succ_succ, cK_succ_succ]
  ring

lemma det_odd_prev_next_even (j : ℕ) :
    cH (2 * j + 1) * cK (2 * j + 4) - cK (2 * j + 1) * cH (2 * j + 4) = 5 := by
  have hH := cH_four_step (2 * j)
  have hK := cK_four_step (2 * j)
  have h0 := det_even_succ_odd j
  have h2 := det_odd_pred_even j
  linear_combination 6 * h2 - h0 + cH (2 * j + 1) * hK - cK (2 * j + 1) * hH

lemma det_even_prev_even (j : ℕ) :
    cH (2 * j + 2) * cK (2 * j) - cK (2 * j + 2) * cH (2 * j) = 2 := by
  have h0 := det_even_succ_odd j
  rw [cH_succ_succ, cK_succ_succ]
  linear_combination 2 * h0

lemma det_even_next_even (j : ℕ) :
    cH (2 * j + 2) * cK (2 * j + 4) - cK (2 * j + 2) * cH (2 * j + 4) = -2 := by
  have h := det_even_prev_even (j + 1)
  rw [show 2 * (j + 1) + 2 = 2 * j + 4 from by ring,
      show 2 * (j + 1) = 2 * j + 2 from by ring] at h
  linarith

end Pell

section Sqrt2Num

lemma sqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma sq_ne_two_mul_sq (a b : ℤ) (hb : b ≠ 0) : a ^ 2 ≠ 2 * b ^ 2 := by
  intro heq
  have hrat : ((a : ℝ) / (b : ℝ)) ^ 2 = 2 := by
    have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have heq' : a ^ 2 = b ^ 2 * 2 := by linarith
    field_simp
    exact_mod_cast heq'
  have hsq : ((a : ℝ) / (b : ℝ)) ^ 2 = Real.sqrt 2 ^ 2 := by rw [hrat, sqrt2_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · have : ((a / b : ℚ) : ℝ) = Real.sqrt 2 := by push_cast; exact h
    exact irrational_sqrt_two.ne_rat (a / b) this.symm
  · have : (((-a : ℤ) / b : ℚ) : ℝ) = Real.sqrt 2 := by push_cast; rw [neg_div, h, neg_neg]
    exact irrational_sqrt_two.ne_rat (-a / b) this.symm

lemma lt_num_mul_sqrt2 (q : ℕ) : (q : ℝ) * Real.sqrt 2 < (num q : ℝ) := by
  unfold num
  push_cast
  exact Int.lt_floor_add_one _

lemma num_sub_one_lt_mul_sqrt2 {q : ℕ} (hq : 1 ≤ q) :
    ((num q - 1 : ℤ) : ℝ) < (q : ℝ) * Real.sqrt 2 := by
  unfold num
  have hle : ((⌊(q : ℝ) * Real.sqrt 2⌋ : ℤ) : ℝ) ≤ (q : ℝ) * Real.sqrt 2 := Int.floor_le _
  have hne : ((⌊(q : ℝ) * Real.sqrt 2⌋ : ℤ) : ℝ) ≠ (q : ℝ) * Real.sqrt 2 := by
    intro heq
    have hrat : (((⌊(q : ℝ) * Real.sqrt 2⌋ : ℤ) / (q : ℤ) : ℚ) : ℝ) = Real.sqrt 2 := by
      have hqR : (q : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      exact heq
    exact irrational_sqrt_two.ne_rat _ hrat.symm
  have hlt := lt_of_le_of_ne hle hne
  push_cast
  linarith

lemma num_pos (q : ℕ) : 0 < num q := by
  have : (0 : ℝ) < (num q : ℝ) := by
    have h0 : (0 : ℝ) ≤ (q : ℝ) * Real.sqrt 2 := by positivity
    linarith [lt_num_mul_sqrt2 q]
  exact_mod_cast this

lemma num_sq_gt {q : ℕ} : 2 * (q : ℤ) ^ 2 < num q ^ 2 := by
  have hp : (0 : ℝ) ≤ (num q : ℝ) := by exact_mod_cast (num_pos q).le
  have hq : (0 : ℝ) ≤ (q : ℝ) * Real.sqrt 2 := by positivity
  have hlt := lt_num_mul_sqrt2 q
  have hsq : ((q : ℝ) * Real.sqrt 2) ^ 2 < (num q : ℝ) ^ 2 := sq_lt_sq' (by linarith) hlt
  rw [mul_pow, sqrt2_sq] at hsq
  have hsqℤ : (q : ℤ) ^ 2 * 2 < num q ^ 2 := by exact_mod_cast hsq
  linarith

lemma num_sub_one_sq_lt {q : ℕ} (hq : 1 ≤ q) : (num q - 1) ^ 2 < 2 * (q : ℤ) ^ 2 := by
  have hlt := num_sub_one_lt_mul_sqrt2 hq
  have hp1 : (0 : ℝ) ≤ ((num q - 1 : ℤ) : ℝ) := by
    have : 1 ≤ num q := num_pos q
    exact_mod_cast (by omega : (0 : ℤ) ≤ num q - 1)
  have hsq : ((num q - 1 : ℤ) : ℝ) ^ 2 < ((q : ℝ) * Real.sqrt 2) ^ 2 :=
    sq_lt_sq' (by linarith [sqrt2_pos]) hlt
  rw [mul_pow, sqrt2_sq] at hsq
  have hsqℤ : (num q - 1) ^ 2 < (q : ℤ) ^ 2 * 2 := by exact_mod_cast hsq
  linarith

lemma num_eq_of_bounds {q : ℕ} {p : ℤ}
    (hl : (q : ℝ) * Real.sqrt 2 < (p : ℝ))
    (hu : (p - 1 : ℝ) < (q : ℝ) * Real.sqrt 2) : p = num q := by
  unfold num
  have hfl : ⌊(q : ℝ) * Real.sqrt 2⌋ = p - 1 := by
    rw [Int.floor_eq_iff]
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  omega

lemma num_le_of_pos_sub {d : ℕ} (hd : 0 < d) {c : ℤ}
    (hc : 0 < (c : ℝ) / (d : ℝ) - Real.sqrt 2) : num d ≤ c := by
  have hdR : (0 : ℝ) < (d : ℝ) := by positivity
  have hlt : (d : ℝ) * Real.sqrt 2 < (c : ℝ) := by
    have h1 : Real.sqrt 2 < (c : ℝ) / (d : ℝ) := by linarith
    rw [mul_comm]
    exact (lt_div_iff₀ hdR).mp h1
  unfold num
  have hfl : ⌊(d : ℝ) * Real.sqrt 2⌋ < c := (Int.floor_lt).mpr (by exact_mod_cast hlt)
  omega

lemma cH_even_lt_sqrt2 (i : ℕ) : (cH (2 * i) : ℝ) < (cK (2 * i) : ℝ) * Real.sqrt 2 := by
  have hpell := cH_cK_pell (2 * i)
  have hpow : (-1 : ℤ) ^ (2 * i + 1) = -1 := by simp [pow_add]
  rw [hpow] at hpell
  have hsqℤ : cH (2 * i) ^ 2 < 2 * cK (2 * i) ^ 2 := by omega
  have hsqR : (cH (2 * i) : ℝ) ^ 2 < ((cK (2 * i) : ℝ) * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, sqrt2_sq]
    exact_mod_cast (by linarith : cH (2 * i) ^ 2 < cK (2 * i) ^ 2 * 2)
  have hH : (0 : ℝ) ≤ (cH (2 * i) : ℝ) := by exact_mod_cast (cH_pos _).le
  have hK : (0 : ℝ) ≤ (cK (2 * i) : ℝ) * Real.sqrt 2 := by
    have := cK_pos (2 * i)
    positivity
  nlinarith

lemma sq_gt_of_all_w_pos {c d : ℤ} (hd : 0 < d) (_hc : 0 ≤ c)
    (hw : ∀ j : ℕ, 1 ≤ c * cK (2 * j) - d * cH (2 * j)) :
    2 * d ^ 2 < c ^ 2 := by
  let j := d.toNat
  have hjK : d < cK (2 * j) := by
    have h1 := cK_ge_succ (2 * j)
    omega
  have h1 : 1 ≤ c * cK (2 * j) - d * cH (2 * j) := hw j
  have hHpos : 0 < cH (2 * j) := cH_pos _
  have hKpos : 0 < cK (2 * j) := cK_pos _
  have hlt : d * cH (2 * j) < c * cK (2 * j) := by omega
  have hsq : (d * cH (2 * j)) ^ 2 < (c * cK (2 * j)) ^ 2 :=
    sq_lt_sq' (by nlinarith) hlt
  have hpell := cH_cK_pell (2 * j)
  have hpow : (-1 : ℤ) ^ (2 * j + 1) = -1 := by simp [pow_add]
  rw [hpow] at hpell
  have hdiff : (2 * d ^ 2 - c ^ 2) * cK (2 * j) ^ 2 < d ^ 2 := by
    have hcalc : (c * cK (2 * j)) ^ 2 - (d * cH (2 * j)) ^ 2 =
        (c ^ 2 - 2 * d ^ 2) * cK (2 * j) ^ 2 + d ^ 2 := by
      linear_combination -(d ^ 2) * hpell
    linarith
  have hd_sq : d ^ 2 < cK (2 * j) ^ 2 := by nlinarith
  have hle : 2 * d ^ 2 - c ^ 2 ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have : 1 ≤ 2 * d ^ 2 - c ^ 2 := by omega
    have : cK (2 * j) ^ 2 ≤ (2 * d ^ 2 - c ^ 2) * cK (2 * j) ^ 2 := by nlinarith
    omega
  have hne : c ^ 2 ≠ 2 * d ^ 2 := sq_ne_two_mul_sq c d (by omega)
  omega

end Sqrt2Num

section ValueL

noncomputable def v (q i : ℕ) : ℤ := num q * cK (2 * i) - (q : ℤ) * cH (2 * i)

lemma v_pos {q : ℕ} (hq : 1 ≤ q) (i : ℕ) : 1 ≤ v q i := by
  have h1 : (q : ℝ) * (cH (2 * i) : ℝ) < (q : ℝ) * ((cK (2 * i) : ℝ) * Real.sqrt 2) := by
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    exact mul_lt_mul_of_pos_left (cH_even_lt_sqrt2 i) hqR
  have h2 : (q : ℝ) * ((cK (2 * i) : ℝ) * Real.sqrt 2) < (num q : ℝ) * (cK (2 * i) : ℝ) := by
    have hK : (0 : ℝ) < (cK (2 * i) : ℝ) := by exact_mod_cast cK_pos _
    calc (q : ℝ) * ((cK (2 * i) : ℝ) * Real.sqrt 2)
        = ((q : ℝ) * Real.sqrt 2) * (cK (2 * i) : ℝ) := by ring
      _ < (num q : ℝ) * (cK (2 * i) : ℝ) := mul_lt_mul_of_pos_right (lt_num_mul_sqrt2 q) hK
  have h3 : (0 : ℝ) < (v q i : ℝ) := by
    unfold v
    push_cast
    linarith
  have h4 : 0 < v q i := by exact_mod_cast h3
  omega

lemma v_diff (q i : ℕ) :
    v q (i + 1) - v q i = 2 * (num q * cK (2 * i + 1) - (q : ℤ) * cH (2 * i + 1)) := by
  unfold v
  rw [show 2 * (i + 1) = 2 * i + 2 from by ring, cK_succ_succ, cH_succ_succ]
  ring

lemma w_four_step (c d : ℤ) (j : ℕ) (hj : 1 ≤ j) :
    (c * cK (2 * (j - 1)) - d * cH (2 * (j - 1))) +
      (c * cK (2 * (j + 1)) - d * cH (2 * (j + 1))) =
    6 * (c * cK (2 * j) - d * cH (2 * j)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [show m + 1 - 1 = m from by omega,
      show 2 * (m + 1 + 1) = 2 * m + 4 from by ring,
      show 2 * (m + 1) = 2 * m + 2 from by ring]
  have hH := cH_four_step (2 * m)
  have hK := cK_four_step (2 * m)
  linear_combination c * hK - d * hH

lemma v_three (q i : ℕ) (hi : 1 ≤ i) : v q (i - 1) + v q (i + 1) = 6 * v q i :=
  w_four_step (num q) (q : ℤ) i hi

lemma v_strictMono_tail {q : ℕ} (hq : 1 ≤ q) {i : ℕ} (hi : q ≤ i) :
    v q i < v q (i + 1) := by
  rw [← sub_pos, v_diff]
  have hK : (q : ℤ) < cK (2 * i + 1) := by
    have := cK_ge_succ (2 * i + 1)
    omega
  have hpell := cH_cK_pell (2 * i + 1)
  have hpow : (-1 : ℤ) ^ (2 * i + 1 + 1) = 1 := by
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) from by ring]
    simp
  rw [hpow] at hpell
  have hnum := num_sq_gt (q := q)
  have hdiff : (q : ℤ) ^ 2 * cH (2 * i + 1) ^ 2 < (num q) ^ 2 * cK (2 * i + 1) ^ 2 := by
    have h1 : 1 ≤ num q ^ 2 - 2 * (q : ℤ) ^ 2 := by omega
    have hKsq : (q : ℤ) ^ 2 < cK (2 * i + 1) ^ 2 := by nlinarith
    have hcalc : (num q) ^ 2 * cK (2 * i + 1) ^ 2 - (q : ℤ) ^ 2 * cH (2 * i + 1) ^ 2 =
        (num q ^ 2 - 2 * (q : ℤ) ^ 2) * cK (2 * i + 1) ^ 2 - (q : ℤ) ^ 2 := by
      linear_combination -(q : ℤ) ^ 2 * hpell
    have hpos : 0 < (num q ^ 2 - 2 * (q : ℤ) ^ 2) * cK (2 * i + 1) ^ 2 - (q : ℤ) ^ 2 := by
      nlinarith
    linarith
  have hp : 0 < num q := num_pos q
  have hKpos : 0 < cK (2 * i + 1) := cK_pos _
  have hHpos : 0 < cH (2 * i + 1) := cH_pos _
  have hlt : (q : ℤ) * cH (2 * i + 1) < num q * cK (2 * i + 1) := by
    by_contra hle
    push Not at hle
    have h1 : (num q * cK (2 * i + 1)) ^ 2 ≤ ((q : ℤ) * cH (2 * i + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow, mul_pow] at h1
    linarith
  omega

lemma v_tail_ge {q : ℕ} (hq : 1 ≤ q) {i : ℕ} (hi : q ≤ i) : v q q ≤ v q i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep := v_strictMono_tail hq (by omega : q ≤ q + k)
    rw [← add_assoc]
    omega

noncomputable def L (q : ℕ) : ℕ :=
  ((Finset.range (q + 1)).image (fun i => (v q i).toNat)).min'
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ q)⟩)

lemma L_pos {q : ℕ} (hq : 1 ≤ q) : 1 ≤ L q := by
  unfold L
  rw [Finset.le_min'_iff]
  rintro x hx
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  have hvi := v_pos hq i
  omega

lemma L_le_v {q : ℕ} (hq : 1 ≤ q) (i : ℕ) : (L q : ℤ) ≤ v q i := by
  by_cases hi : i ≤ q
  · have hmem : (v q i).toNat ∈ (Finset.range (q + 1)).image (fun j => (v q j).toNat) :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have hmin : L q ≤ (v q i).toNat := Finset.min'_le _ _ hmem
    have hvi := v_pos hq i
    omega
  · have hqle : q ≤ i := by omega
    have htail := v_tail_ge hq hqle
    have hmem : (v q q).toNat ∈ (Finset.range (q + 1)).image (fun j => (v q j).toNat) :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have hmin : L q ≤ (v q q).toNat := Finset.min'_le _ _ hmem
    have hvq := v_pos hq q
    omega

noncomputable def minSet (q : ℕ) : Finset ℕ :=
  (Finset.range (q + 1)).filter (fun i => v q i = (L q : ℤ))

lemma minSet_nonempty {q : ℕ} (hq : 1 ≤ q) : (minSet q).Nonempty := by
  have hmem := Finset.min'_mem
    ((Finset.range (q + 1)).image (fun i => (v q i).toNat))
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ q)⟩)
  rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
  refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
  have hvi := v_pos hq i
  change (v q i).toNat = L q at heq
  omega

noncomputable def imax (q : ℕ) : ℕ :=
  if h : (minSet q).Nonempty then (minSet q).max' h else 0

lemma imax_le (q : ℕ) (hq : 1 ≤ q) : imax q ≤ q := by
  unfold imax
  rw [dif_pos (minSet_nonempty hq)]
  have hmem := Finset.max'_mem (minSet q) (minSet_nonempty hq)
  have hmem' : (minSet q).max' (minSet_nonempty hq) ∈ Finset.range (q + 1) :=
    (Finset.mem_filter.mp hmem).1
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem')

lemma v_imax_eq {q : ℕ} (hq : 1 ≤ q) : v q (imax q) = (L q : ℤ) := by
  unfold imax
  rw [dif_pos (minSet_nonempty hq)]
  have hmem := Finset.max'_mem (minSet q) (minSet_nonempty hq)
  unfold minSet at hmem
  rw [Finset.mem_filter] at hmem
  exact hmem.2

lemma v_imax_succ_ge_add_two {q : ℕ} (hq : 1 ≤ q) :
    (L q : ℤ) + 2 ≤ v q (imax q + 1) := by
  have hne : v q (imax q + 1) ≠ (L q : ℤ) := by
    by_cases hlt : imax q < q
    · intro heq
      have hmem : imax q + 1 ∈ minSet q :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
      have hle : imax q + 1 ≤ imax q := by
        change imax q + 1 ≤ if h : (minSet q).Nonempty then (minSet q).max' h else 0
        rw [dif_pos (minSet_nonempty hq)]
        exact Finset.le_max' (minSet q) _ hmem
      omega
    · have heqq : imax q = q := by have := imax_le q hq; omega
      rw [heqq]
      have h1 := v_strictMono_tail hq le_rfl
      have h2 := v_imax_eq hq
      rw [heqq] at h2
      omega
  have hge := L_le_v hq (imax q + 1)
  have hdiff := v_diff q (imax q)
  have heq := v_imax_eq hq
  omega

lemma w_ge_of_local_min {c d : ℤ} {B : ℤ} (hB : 0 < B) (i : ℕ)
    (hwi : c * cK (2 * i) - d * cH (2 * i) = B)
    (hwl : 1 ≤ i → B ≤ c * cK (2 * (i - 1)) - d * cH (2 * (i - 1)))
    (hwr : B ≤ c * cK (2 * (i + 1)) - d * cH (2 * (i + 1))) :
    ∀ j : ℕ, B ≤ c * cK (2 * j) - d * cH (2 * j) := by
  let w : ℕ → ℤ := fun j => c * cK (2 * j) - d * cH (2 * j)
  change ∀ j, B ≤ w j
  have hright : ∀ k : ℕ, B ≤ w (i + k) ∧ (1 ≤ k → w (i + k - 1) ≤ w (i + k)) := by
    intro k
    induction k with
    | zero => exact ⟨by simpa [w] using hwi.ge, fun h => by omega⟩
    | succ k ih =>
      rcases k with _ | k
      · refine ⟨hwr, fun _ => ?_⟩
        simpa [w, hwi] using hwr
      · obtain ⟨ih1, ih2⟩ := ih
        have hm1 : w (i + k) ≤ w (i + (k + 1)) := ih2 (by omega)
        have hstep := w_four_step c d (i + k + 1) (by omega)
        change w (i + k + 1 - 1) + w (i + k + 1 + 1) = 6 * w (i + k + 1) at hstep
        rw [show i + k + 1 - 1 = i + k from by omega,
            show i + k + 1 + 1 = i + (k + 2) from by omega,
            show i + k + 1 = i + (k + 1) from by omega] at hstep
        have hnext : w (i + (k + 1)) ≤ w (i + (k + 2)) := by
          change B ≤ w (i + (k + 1)) at ih1
          omega
        have hB_next : B ≤ w (i + (k + 2)) := by
          change B ≤ w (i + (k + 1)) at ih1
          omega
        rw [show i + (k + 1 + 1) = i + (k + 2) from rfl]
        refine ⟨hB_next, fun _ => ?_⟩
        rw [show i + (k + 2) - 1 = i + (k + 1) from by omega]
        exact hnext
  have hleft : ∀ k : ℕ, k ≤ i → B ≤ w (i - k) ∧ (1 ≤ k → w (i - k + 1) ≤ w (i - k)) := by
    intro k hk
    induction k with
    | zero => exact ⟨by simpa [w] using hwi.ge, fun h => by omega⟩
    | succ k ih =>
      rcases k with _ | k
      · refine ⟨hwl (by omega), fun _ => ?_⟩
        rw [show i - 1 + 1 = i from by omega]
        have := hwl (by omega)
        simpa [w, hwi] using this
      · obtain ⟨ih1, ih2⟩ := ih (by omega)
        have hm1 : w (i - (k + 1) + 1) ≤ w (i - (k + 1)) := ih2 (by omega)
        have hstep := w_four_step c d (i - (k + 1)) (by omega)
        change w (i - (k + 1) - 1) + w (i - (k + 1) + 1) = 6 * w (i - (k + 1)) at hstep
        rw [show i - (k + 1) - 1 = i - (k + 2) from by omega] at hstep
        have hnext : w (i - (k + 1)) ≤ w (i - (k + 2)) := by
          change B ≤ w (i - (k + 1)) at ih1
          omega
        have hB_next : B ≤ w (i - (k + 2)) := by
          change B ≤ w (i - (k + 1)) at ih1
          omega
        rw [show i - (k + 1 + 1) = i - (k + 2) from rfl]
        refine ⟨hB_next, fun _ => ?_⟩
        rw [show i - (k + 2) + 1 = i - (k + 1) from by omega]
        exact hnext
  intro j
  rcases le_or_gt i j with hij | hij
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact (hright k).1
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij.le
    have hk_le : k ≤ i := by omega
    have hjk : j = i - k := by omega
    rw [hjk]
    exact (hleft k hk_le).1

end ValueL

section Subtraction

private lemma pos_sub_of_cross {q : ℕ} (hq : 1 ≤ q) {hr kr : ℤ}
    (hkr : 0 < kr) (hcross : (num q - hr) * (q : ℤ) ≤ num q * ((q : ℤ) - kr))
    {i : ℕ} (hw : 1 ≤ (num q - hr) * cK (2 * i) - ((q : ℤ) - kr) * cH (2 * i)) :
    0 < (q : ℤ) - kr ∧ (q : ℤ) - kr < (q : ℤ) := by
  set d := (q : ℤ) - kr
  set c := num q - hr
  refine ⟨?_, by omega⟩
  by_contra hd0
  push Not at hd0
  rcases eq_or_lt_of_le hd0 with hdz | hdn
  · rw [hdz] at hcross hw
    have hc0 : c ≤ 0 := by
      nlinarith [show (0 : ℤ) < (q : ℤ) from by omega]
    have hKpos := cK_pos (2 * i)
    nlinarith
  · have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    have hKpos : (0 : ℝ) < (cK (2 * i) : ℝ) := by exact_mod_cast cK_pos _
    have h1 : (num q : ℝ) * (-d : ℝ) ≤ (-c : ℝ) * (q : ℝ) := by
      exact_mod_cast (by linarith : num q * (-d) ≤ (-c) * (q : ℤ))
    have h2 : (-c : ℝ) * (cK (2 * i) : ℝ) < (-d : ℝ) * (cH (2 * i) : ℝ) := by
      exact_mod_cast (by linarith : (-c) * cK (2 * i) < (-d) * cH (2 * i))
    have h3 : (q : ℝ) * (cH (2 * i) : ℝ) < (num q : ℝ) * (cK (2 * i) : ℝ) := by
      have := v_pos hq i
      unfold v at this
      exact_mod_cast (by omega : (q : ℤ) * cH (2 * i) < num q * cK (2 * i))
    have h4 : (-c : ℝ) * (q : ℝ) * (cK (2 * i) : ℝ) < (-d : ℝ) * (q : ℝ) * (cH (2 * i) : ℝ) := by
      nlinarith
    have h5 : (-d : ℝ) * (q : ℝ) * (cH (2 * i) : ℝ) < (-d : ℝ) * (num q : ℝ) * (cK (2 * i) : ℝ) := by
      have hdneg : (0 : ℝ) < (-d : ℝ) := by exact_mod_cast (by omega : 0 < -d)
      nlinarith
    nlinarith

private lemma L_eq_pred_of_witness {q : ℕ} (hq : 1 ≤ q) (hL : 2 ≤ L q)
    {hr kr : ℤ} (hkr : 0 < kr) (i : ℕ)
    (hcross : (num q - hr) * (q : ℤ) ≤ num q * ((q : ℤ) - kr))
    (hwi : (num q - hr) * cK (2 * i) - ((q : ℤ) - kr) * cH (2 * i) = (L q : ℤ) - 1)
    (hwl : 1 ≤ i → (L q : ℤ) - 1 ≤ (num q - hr) * cK (2 * (i - 1)) - ((q : ℤ) - kr) * cH (2 * (i - 1)))
    (hwr : (L q : ℤ) - 1 ≤ (num q - hr) * cK (2 * (i + 1)) - ((q : ℤ) - kr) * cH (2 * (i + 1))) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ L d = L q - 1 ∧ num d * (q : ℤ) ≤ num q * (d : ℤ) := by
  have ⟨hdpos, hdlt⟩ := pos_sub_of_cross hq hkr hcross (i := i) (by omega)
  set dℤ : ℤ := (q : ℤ) - kr
  set cℤ : ℤ := num q - hr
  have hBpos : (0 : ℤ) < (L q : ℤ) - 1 := by omega
  have hall := w_ge_of_local_min hBpos i hwi hwl hwr
  have hc_nonneg : 0 ≤ cℤ := by
    have h0 := hall 0
    rw [mul_zero, cK_zero, cH_zero] at h0
    omega
  have hsq : 2 * dℤ ^ 2 < cℤ ^ 2 :=
    sq_gt_of_all_w_pos hdpos hc_nonneg (fun j => by have := hall j; omega)
  have hc_pos : 0 < cℤ := by nlinarith
  have hc_gt : (dℤ : ℝ) * Real.sqrt 2 < (cℤ : ℝ) := by
    have hsqR : ((dℤ : ℝ) * Real.sqrt 2) ^ 2 < (cℤ : ℝ) ^ 2 := by
      rw [mul_pow, sqrt2_sq]
      exact_mod_cast (by linarith : dℤ ^ 2 * 2 < cℤ ^ 2)
    exact lt_of_pow_lt_pow_left₀ 2 (by exact_mod_cast hc_pos.le) hsqR
  have hc_lt : (cℤ - 1 : ℝ) < (dℤ : ℝ) * Real.sqrt 2 := by
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    have hdR : (0 : ℝ) < (dℤ : ℝ) := by exact_mod_cast hdpos
    have hc_le : (cℤ : ℝ) * (q : ℝ) ≤ (num q : ℝ) * (dℤ : ℝ) := by exact_mod_cast hcross
    have hnum_lt : (num q - 1 : ℝ) < (q : ℝ) * Real.sqrt 2 := by
      simpa using num_sub_one_lt_mul_sqrt2 hq
    have hd_lt_q : (dℤ : ℝ) < (q : ℝ) := by exact_mod_cast hdlt
    nlinarith
  let d : ℕ := dℤ.toNat
  have hd_eq : (d : ℤ) = dℤ := Int.toNat_of_nonneg hdpos.le
  have hd_R : (d : ℝ) = (dℤ : ℝ) := by exact_mod_cast hd_eq
  have hd_pos_nat : 0 < d := by omega
  have hd_lt_nat : d < q := by omega
  have hc_eq : cℤ = num d := num_eq_of_bounds (by rw [hd_R]; exact hc_gt) (by rw [hd_R]; exact hc_lt)
  have hv_all : ∀ j : ℕ, (L q : ℤ) - 1 ≤ v d j := by
    intro j
    unfold v
    rw [← hc_eq, hd_eq]
    exact hall j
  have hv_at_i : v d i = (L q : ℤ) - 1 := by
    unfold v
    rw [← hc_eq, hd_eq]
    exact hwi
  have hLd_eq : (L d : ℤ) = (L q : ℤ) - 1 := by
    apply le_antisymm
    · rw [← hv_at_i]
      exact L_le_v hd_pos_nat i
    · have him := v_imax_eq hd_pos_nat
      have := hv_all (imax d)
      omega
  refine ⟨d, hd_pos_nat, hd_lt_nat, by omega, ?_⟩
  rw [← hc_eq, hd_eq]
  exact hcross

private lemma num_eq_of_sq {q : ℕ} {p : ℤ} (hp : 1 ≤ p)
    (hl : 2 * (q : ℤ) ^ 2 < p ^ 2) (hu : (p - 1) ^ 2 < 2 * (q : ℤ) ^ 2) : num q = p := by
  refine (num_eq_of_bounds ?_ ?_).symm
  · have hsq : ((q : ℝ) * Real.sqrt 2) ^ 2 < (p : ℝ) ^ 2 := by
      rw [mul_pow, sqrt2_sq]
      exact_mod_cast (by linarith : (q : ℤ) ^ 2 * 2 < p ^ 2)
    exact lt_of_pow_lt_pow_left₀ 2 (by exact_mod_cast (by omega : 0 ≤ p)) hsq
  · have hsq : (p - 1 : ℝ) ^ 2 < ((q : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, sqrt2_sq]
      exact_mod_cast (by linarith : (p - 1) ^ 2 < (q : ℤ) ^ 2 * 2)
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private lemma exists_pred_L_le_five {q : ℕ} (hq1 : 1 ≤ q) (hq5 : q ≤ 5) (hL : 2 ≤ L q) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ L d = L q - 1 ∧ num d * (q : ℤ) ≤ num q * (d : ℤ) := by
  have hsmall : q = 3 ∨ q = 4 ∨ q = 5 := by
    have h12 : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases h12 with rfl | rfl | h
    · have h1 : L 1 ≤ (v 1 0 : ℤ) := L_le_v (by omega) 0
      have hn1 : num 1 = 2 := num_eq_of_sq (by omega) (by norm_num) (by norm_num)
      have hv0 : v 1 0 = 1 := by unfold v; rw [hn1, cK_zero, cH_zero]; ring
      omega
    · have h2 : L 2 ≤ (v 2 0 : ℤ) := L_le_v (by omega) 0
      have hn2 : num 2 = 3 := num_eq_of_sq (by omega) (by norm_num) (by norm_num)
      have hv0 : v 2 0 = 1 := by unfold v; rw [hn2, cK_zero, cH_zero]; ring
      omega
    · exact h
  have hn2 : num 2 = 3 := num_eq_of_sq (by omega) (by norm_num) (by norm_num)
  have hn3 : num 3 = 5 := num_eq_of_sq (by omega) (by norm_num) (by norm_num)
  have hn4 : num 4 = 6 := num_eq_of_sq (by omega) (by norm_num) (by norm_num)
  have hn5 : num 5 = 8 := num_eq_of_sq (by omega) (by norm_num) (by norm_num)
  rcases hsmall with rfl | rfl | rfl
  · refine L_eq_pred_of_witness (q := 3) (by omega) hL (hr := 2) (kr := 1) (by omega) 0 ?_ ?_ ?_ ?_
    · rw [hn3]; omega
    · rw [hn3, cK_zero, cH_zero]
      have hv0 : v 3 0 = 2 := by unfold v; rw [hn3, cK_zero, cH_zero]; ring
      have hv1 : v 3 1 = 4 := by unfold v; rw [hn3, show 2 * 1 = 2 from rfl, cK_succ_succ, cK_one, cK_zero, cH_succ_succ, cH_one, cH_zero]; ring
      have hL3 : (L 3 : ℤ) = 2 := by
        apply le_antisymm
        · rw [← hv0]; exact L_le_v (by omega) 0
        · have him := v_imax_eq (q := 3) (by omega)
          have hge : ∀ j, 2 ≤ v 3 j := w_ge_of_local_min (by omega) 0 hv0 (by omega)
            (by unfold v at hv1; rw [show 2 * (0 + 1) = 2 * 1 from rfl]; omega)
          have := hge (imax 3)
          omega
      omega
    · omega
    · rw [hn3, show 2 * (0 + 1) = 2 from rfl, cK_succ_succ, cK_one, cK_zero,
          cH_succ_succ, cH_one, cH_zero]
      have hL3 : (L 3 : ℤ) ≤ 2 := by
        have := L_le_v (q := 3) (by omega) 0
        unfold v at this
        rw [hn3, cK_zero, cH_zero] at this
        omega
      omega
  · refine L_eq_pred_of_witness (q := 4) (by omega) hL (hr := 3) (kr := 2) (by omega) 0 ?_ ?_ ?_ ?_
    · rw [hn4]; omega
    · have hv0 : v 4 0 = 2 := by unfold v; rw [hn4, cK_zero, cH_zero]; ring
      have hv1 : v 4 1 = 2 := by unfold v; rw [hn4, show 2 * 1 = 2 from rfl, cK_succ_succ, cK_one, cK_zero, cH_succ_succ, cH_one, cH_zero]; ring
      have hL4 : (L 4 : ℤ) = 2 := by
        apply le_antisymm
        · rw [← hv0]; exact L_le_v (by omega) 0
        · have him := v_imax_eq (q := 4) (by omega)
          have hge : ∀ j, 2 ≤ v 4 j := w_ge_of_local_min (by omega) 0 hv0 (by omega)
            (by unfold v at hv1; rw [show 2 * (0 + 1) = 2 * 1 from rfl]; omega)
          have := hge (imax 4)
          omega
      rw [hn4, cK_zero, cH_zero]; omega
    · omega
    · have hv0 : v 4 0 = 2 := by unfold v; rw [hn4, cK_zero, cH_zero]; ring
      have hL4 : (L 4 : ℤ) ≤ 2 := by linarith [L_le_v (q := 4) (by omega) 0]
      rw [hn4, show 2 * (0 + 1) = 2 from rfl, cK_succ_succ, cK_one, cK_zero,
          cH_succ_succ, cH_one, cH_zero]
      omega
  · refine L_eq_pred_of_witness (q := 5) (by omega) hL (hr := 2) (kr := 1) (by omega) 0 ?_ ?_ ?_ ?_
    · rw [hn5]; omega
    · have hv0 : v 5 0 = 3 := by unfold v; rw [hn5, cK_zero, cH_zero]; ring
      have hv1 : v 5 1 = 5 := by unfold v; rw [hn5, show 2 * 1 = 2 from rfl, cK_succ_succ, cK_one, cK_zero, cH_succ_succ, cH_one, cH_zero]; ring
      have hL5 : (L 5 : ℤ) = 3 := by
        apply le_antisymm
        · rw [← hv0]; exact L_le_v (by omega) 0
        · have him := v_imax_eq (q := 5) (by omega)
          have hge : ∀ j, 3 ≤ v 5 j := w_ge_of_local_min (by omega) 0 hv0 (by omega)
            (by unfold v at hv1; rw [show 2 * (0 + 1) = 2 * 1 from rfl]; omega)
          have := hge (imax 5)
          omega
      rw [hn5, cK_zero, cH_zero]; omega
    · omega
    · have hv0 : v 5 0 = 3 := by unfold v; rw [hn5, cK_zero, cH_zero]; ring
      have hL5 : (L 5 : ℤ) ≤ 3 := by linarith [L_le_v (q := 5) (by omega) 0]
      rw [hn5, show 2 * (0 + 1) = 2 from rfl, cK_succ_succ, cK_one, cK_zero,
          cH_succ_succ, cH_one, cH_zero]
      omega

lemma exists_pred_L {q : ℕ} (hq : 1 ≤ q) (hL : 2 ≤ L q) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ L d = L q - 1 ∧ num d * (q : ℤ) ≤ num q * (d : ℤ) := by
  by_cases hi0 : imax q = 0
  · have hsucc := v_imax_succ_ge_add_two hq
    have heq := v_imax_eq hq
    rw [hi0] at hsucc heq
    have hdiff := v_diff q 0
    rw [cK_one, cH_one] at hdiff
    have hlin : 3 * (q : ℤ) + 1 ≤ 2 * num q := by omega
    have hsub := num_sub_one_sq_lt hq
    have hq_le : q ≤ 5 := by
      by_contra hq6
      push Not at hq6
      have : (3 * (q : ℤ) - 1) ^ 2 ≤ (2 * (num q - 1)) ^ 2 := by nlinarith
      nlinarith
    exact exists_pred_L_le_five hq hq_le hL
  · have hi_pos : 1 ≤ imax q := by omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hi_pos
    have him := v_imax_eq hq
    have hsucc := v_imax_succ_ge_add_two hq
    have hpred := L_le_v hq (imax q - 1)
    have hthree := v_three q (imax q) hi_pos
    have h0 := det_even_succ_odd j
    have h2 := det_odd_pred_even j
    have h5 := det_odd_prev_next_even j
    have hep := det_even_prev_even j
    have hen := det_even_next_even j
    have hdiff_prev : v q (imax q) - v q (imax q - 1) =
        2 * (num q * cK (2 * j + 1) - (q : ℤ) * cH (2 * j + 1)) := by
      have hv := v_diff q j
      rw [show imax q = j + 1 from hj, show j + 1 - 1 = j from by omega]
      linarith
    have hEven_succ : ∃ t : ℤ, v q (imax q + 1) - v q (imax q) = 2 * t :=
      ⟨_, v_diff q (imax q)⟩
    rcases le_or_gt ((L q : ℤ) + 4) (v q (imax q + 1)) with hcaseA | hcaseB
    · refine L_eq_pred_of_witness hq hL (hr := cH (2 * j + 1)) (kr := cK (2 * j + 1))
          (cK_pos (2 * j + 1)) (imax q) ?_ ?_ ?_ ?_
      · linarith
      · unfold v at him
        rw [show imax q = j + 1 from hj, show 2 * (j + 1) = 2 * j + 2 from by ring] at him ⊢
        linear_combination him - h2
      · intro _
        unfold v at hpred
        rw [show imax q - 1 = j from by omega] at hpred ⊢
        have hcalc : (num q - cH (2 * j + 1)) * cK (2 * j) - ((q : ℤ) - cK (2 * j + 1)) * cH (2 * j) =
            (num q * cK (2 * j) - (q : ℤ) * cH (2 * j)) -
              (cH (2 * j + 1) * cK (2 * j) - cK (2 * j + 1) * cH (2 * j)) := by ring
        linarith
      · unfold v at hcaseA
        rw [show imax q + 1 = j + 2 from by omega, show 2 * (j + 2) = 2 * j + 4 from by ring] at hcaseA ⊢
        have hcalc : (num q - cH (2 * j + 1)) * cK (2 * j + 4) - ((q : ℤ) - cK (2 * j + 1)) * cH (2 * j + 4) =
            (num q * cK (2 * j + 4) - (q : ℤ) * cH (2 * j + 4)) -
              (cH (2 * j + 1) * cK (2 * j + 4) - cK (2 * j + 1) * cH (2 * j + 4)) := by ring
        linarith
    · have hv_succ_eq : v q (imax q + 1) = (L q : ℤ) + 2 := by
        rcases hEven_succ with ⟨t, ht⟩
        omega
      have hv_pred_eq : v q (imax q - 1) = 5 * (L q : ℤ) - 2 := by linarith
      refine L_eq_pred_of_witness hq hL (hr := cH (2 * j + 1) + cH (2 * j + 2))
          (kr := cK (2 * j + 1) + cK (2 * j + 2))
          (by linarith [cK_pos (2 * j + 1), cK_pos (2 * j + 2)]) (imax q) ?_ ?_ ?_ ?_
      · have hval : 2 * (num q * (cK (2 * j + 1) + cK (2 * j + 2)) -
            (q : ℤ) * (cH (2 * j + 1) + cH (2 * j + 2))) =
            (v q (imax q) - v q (imax q - 1)) + 2 * v q (imax q) := by
          unfold v at hdiff_prev ⊢
          rw [hj, show j + 1 - 1 = j from by omega, show 2 * (j + 1) = 2 * j + 2 from by ring] at hdiff_prev ⊢
          linarith
        linarith
      · unfold v at him
        rw [hj, show 2 * (j + 1) = 2 * j + 2 from by ring] at him ⊢
        linear_combination him - h2
      · intro _
        unfold v at hv_pred_eq
        rw [show imax q - 1 = j from by omega] at hv_pred_eq ⊢
        have hcalc : (num q - (cH (2 * j + 1) + cH (2 * j + 2))) * cK (2 * j) -
            ((q : ℤ) - (cK (2 * j + 1) + cK (2 * j + 2))) * cH (2 * j) =
            (num q * cK (2 * j) - (q : ℤ) * cH (2 * j)) -
              (cH (2 * j + 1) * cK (2 * j) - cK (2 * j + 1) * cH (2 * j)) -
              (cH (2 * j + 2) * cK (2 * j) - cK (2 * j + 2) * cH (2 * j)) := by ring
        omega
      · unfold v at hv_succ_eq
        rw [show imax q + 1 = j + 2 from by omega, show 2 * (j + 2) = 2 * j + 4 from by ring] at hv_succ_eq ⊢
        have hcalc : (num q - (cH (2 * j + 1) + cH (2 * j + 2))) * cK (2 * j + 4) -
            ((q : ℤ) - (cK (2 * j + 1) + cK (2 * j + 2))) * cH (2 * j + 4) =
            (num q * cK (2 * j + 4) - (q : ℤ) * cH (2 * j + 4)) -
              (cH (2 * j + 1) * cK (2 * j + 4) - cK (2 * j + 1) * cH (2 * j + 4)) -
              (cH (2 * j + 2) * cK (2 * j + 4) - cK (2 * j + 2) * cH (2 * j + 4)) := by ring
        linarith

end Subtraction

section RowSetCharacterization

lemma RowSet_iff : ∀ (m q : ℕ), q ∈ RowSet m ↔ 1 ≤ q ∧ L q = m + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro q
    rw [RowSet]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hq0, hprev, p, hp0, hbest⟩
      have hq1 : 1 ≤ q := hq0
      have hm_le : m + 1 ≤ L q := by
        have hLpos := L_pos hq1
        by_contra hlt
        push Not at hlt
        have hmem := hprev (L q - 1) (by omega)
        rw [ih (L q - 1) (by omega)] at hmem
        exact hmem ⟨hq1, by omega⟩
      by_contra hne
      have hm2 : 2 ≤ L q := by omega
      obtain ⟨d, hd0, hdq, hLd, hcross⟩ := exists_pred_L hq1 hm2
      have hd_not_prev : ∀ i < m, d ∉ RowSet i := by
        intro i hi hmem
        rw [ih i hi] at hmem
        omega
      have hcd : 0 < (num d : ℝ) / (d : ℝ) - Real.sqrt 2 := by
        have hdR : (0 : ℝ) < (d : ℝ) := by positivity
        have := lt_num_mul_sqrt2 d
        rw [sub_pos, lt_div_iff₀ hdR]
        linarith
      have hlt := hbest d hd0 hdq hd_not_prev (num d) hcd
      have hnum_le := num_le_of_pos_sub hq0 hp0
      have hqR : (0 : ℝ) < (q : ℝ) := by positivity
      have hdR : (0 : ℝ) < (d : ℝ) := by positivity
      have hq_le_p : (num q : ℝ) / (q : ℝ) ≤ (p : ℝ) / (q : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hnum_le) hqR.le
      have hfrac : (num q : ℝ) / (q : ℝ) < (num d : ℝ) / (d : ℝ) := by linarith
      have hnum_lt : (num q : ℝ) * (d : ℝ) < (num d : ℝ) * (q : ℝ) := by
        rw [div_lt_div_iff₀ hqR hdR] at hfrac
        exact hfrac
      have hnum_ltZ : num q * (d : ℤ) < num d * (q : ℤ) := by exact_mod_cast hnum_lt
      omega
    · rintro ⟨hq1, hLq⟩
      refine ⟨hq1, ?_, num q, ?_, ?_⟩
      · intro i hi hmem
        rw [ih i hi] at hmem
        omega
      · have hqR : (0 : ℝ) < (q : ℝ) := by positivity
        rw [sub_pos, lt_div_iff₀ hqR]
        linarith [lt_num_mul_sqrt2 q]
      · intro d hd0 hdq hd_not_prev c hc0
        have hm_le_d : m + 1 ≤ L d := by
          have hLdpos := L_pos hd0
          by_contra hlt
          push Not at hlt
          have hmem := hd_not_prev (L d - 1) (by omega)
          rw [ih (L d - 1) (by omega)] at hmem
          exact hmem ⟨hd0, by omega⟩
        have hnd : num d ≤ c := num_le_of_pos_sub hd0 hc0
        by_contra hle
        push Not at hle
        have hqR : (0 : ℝ) < (q : ℝ) := by positivity
        have hdR : (0 : ℝ) < (d : ℝ) := by positivity
        have hfrac : (num d : ℝ) / (d : ℝ) ≤ (num q : ℝ) / (q : ℝ) := by
          have : (num d : ℝ) / (d : ℝ) ≤ (c : ℝ) / (d : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hnd) hdR.le
          linarith
        have hcrossR : (num d : ℝ) * (q : ℝ) ≤ (num q : ℝ) * (d : ℝ) := by
          rw [div_le_div_iff₀ hdR hqR] at hfrac
          exact hfrac
        have hcross : num d * (q : ℤ) ≤ num q * (d : ℤ) := by exact_mod_cast hcrossR
        let i := imax q
        have hvi := v_imax_eq hq1
        have hvd := L_le_v hd0 i
        have hKnonneg : 0 ≤ cK (2 * i) := (cK_pos _).le
        have h1 : (q : ℤ) * (L d : ℤ) ≤ (q : ℤ) * v d i := by nlinarith
        have h2 : (q : ℤ) * v d i ≤ (d : ℤ) * v q i := by
          unfold v
          nlinarith
        have h3 : (d : ℤ) * (L q : ℤ) < (q : ℤ) * (L d : ℤ) := by
          nlinarith
        have hvi' : v q i = (L q : ℤ) := v_imax_eq hq1
        rw [hvi'] at h2
        omega

end RowSetCharacterization

section Successor

lemma exists_mem_RowSet {n : ℕ} (hn : 1 ≤ n) : ∃ q : ℕ, q ∈ RowSet (n - 1) := by
  let k := cK (2 * n + 1)
  have hk_ge : (2 * n : ℤ) + 2 ≤ k := by
    have := cK_ge_succ (2 * n + 1)
    omega
  let q : ℕ := n * k.toNat
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hq_eq : (q : ℤ) = (n : ℤ) * k := by
    dsimp [q]
    rw [hk_eq]
  have hq_pos : 1 ≤ q := by
    have : 1 ≤ k.toNat := by omega
    exact Nat.mul_pos hn this
  let p : ℤ := (n : ℤ) * cH (2 * n + 1)
  have hpell := cH_cK_pell (2 * n + 1)
  have hpow : (-1 : ℤ) ^ (2 * n + 1 + 1) = 1 := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) from by ring]
    simp
  rw [hpow] at hpell
  have hp_sq : p ^ 2 - 2 * (q : ℤ) ^ 2 = (n : ℤ) ^ 2 := by
    dsimp [p]
    rw [hq_eq]
    linear_combination (n : ℤ) ^ 2 * hpell
  have hcH_ge : (2 * n : ℤ) + 2 ≤ cH (2 * n + 1) := by
    have := cH_ge_succ (2 * n + 1)
    omega
  have hp_sub_sq : (p - 1) ^ 2 < 2 * (q : ℤ) ^ 2 := by
    have hp_ge : (n : ℤ) * ((2 * n : ℤ) + 2) ≤ p := by
      dsimp [p]
      nlinarith
    have hcalc : 2 * (q : ℤ) ^ 2 - (p - 1) ^ 2 = 2 * p - (n : ℤ) ^ 2 - 1 := by
      linear_combination -hp_sq
    nlinarith
  have hp_lt : (q : ℝ) * Real.sqrt 2 < (p : ℝ) := by
    have hsq : ((q : ℝ) * Real.sqrt 2) ^ 2 < (p : ℝ) ^ 2 := by
      rw [mul_pow, sqrt2_sq]
      have : (q : ℤ) ^ 2 * 2 < p ^ 2 := by nlinarith
      exact_mod_cast this
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := by
      have : (0 : ℤ) ≤ p := by dsimp [p]; nlinarith [cH_pos (2 * n + 1)]
      exact_mod_cast this
    nlinarith
  have hp_sub_lt : (p - 1 : ℝ) < (q : ℝ) * Real.sqrt 2 := by
    have hsq : (p - 1 : ℝ) ^ 2 < ((q : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, sqrt2_sq]
      have hp_sub_sq' : (p - 1) ^ 2 < (q : ℤ) ^ 2 * 2 := by linarith
      exact_mod_cast hp_sub_sq'
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hp_eq : p = num q := num_eq_of_bounds hp_lt hp_sub_lt
  have hn0 := det_even_succ_odd n
  have hn2 := det_odd_pred_even n
  have hn5 := det_odd_prev_next_even (n - 1)
  have hvi : v q n = (n : ℤ) := by
    unfold v
    rw [← hp_eq, hq_eq]
    dsimp [p, k]
    linear_combination (n : ℤ) * hn0
  have hvr : v q (n + 1) = (n : ℤ) := by
    unfold v
    rw [← hp_eq, hq_eq, show 2 * (n + 1) = 2 * n + 2 from by ring]
    dsimp [p, k]
    linear_combination (n : ℤ) * hn2
  have hvl : 1 ≤ n → (n : ℤ) ≤ v q (n - 1) := by
    intro hn'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn'
    unfold v
    rw [← hp_eq, hq_eq]
    dsimp [p, k]
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 from by ring]
    have hprev := det_odd_prev_next_even m
    have h5' : cH (2 * m + 3) * cK (2 * m) - cK (2 * m + 3) * cH (2 * m) = 5 := by
      have hm1 := det_even_succ_odd m
      have hH := cH_four_step (2 * m)
      have hK := cK_four_step (2 * m)
      have hsucc := det_odd_pred_even m
      have := cH_cK_det (2 * m + 2)
      have hpow' : (-1 : ℤ) ^ (2 * m + 2) = 1 := by
        rw [show 2 * m + 2 = 2 * (m + 1) from by ring]; simp
      have h23 : cH (2 * m + 3) * cK (2 * m + 2) - cK (2 * m + 3) * cH (2 * m + 2) = 1 := by
        linarith
      have hdiffH : cH (2 * m + 3) = 2 * cH (2 * m + 2) + cH (2 * m + 1) := cH_succ_succ _
      have hdiffK : cK (2 * m + 3) = 2 * cK (2 * m + 2) + cK (2 * m + 1) := cK_succ_succ _
      have hep := det_even_prev_even m
      rw [hdiffH, hdiffK]
      linear_combination 2 * hep + hm1
    have : (m + 1 : ℤ) * (cH (2 * m + 3) * cK (2 * m) - cK (2 * m + 3) * cH (2 * m)) =
        5 * (m + 1 : ℤ) := by rw [h5']; ring
    have hlhs : (m + 1 : ℤ) * cH (2 * m + 3) * cK (2 * m) -
        (m + 1 : ℤ) * cK (2 * m + 3) * cH (2 * m) = 5 * (m + 1 : ℤ) := by linarith
    have hn_pos : (1 : ℤ) ≤ (m + 1 : ℤ) := by omega
    linarith
  have hall : ∀ j : ℕ, (n : ℤ) ≤ v q j := by
    intro j
    exact w_ge_of_local_min (by omega) n hvi hvl hvr.ge j
  have hLq : L q = n := by
    have : (L q : ℤ) = (n : ℤ) := by
      apply le_antisymm
      · rw [← hvi]; exact L_le_v hq_pos n
      · rw [← v_imax_eq hq_pos]; exact hall (imax q)
    omega
  refine ⟨q, ?_⟩
  rw [RowSet_iff]
  exact ⟨hq_pos, by omega⟩

lemma next_mem_RowSet {q n : ℕ} (hq : 1 ≤ q) (hLq : L q = n) :
    let i := imax q
    let q' := q + (cK (2 * i)).toNat
    q < q' ∧ L q' = n ∧ num q' = num q + cH (2 * i) := by
  intro i q'
  have hKpos := cK_pos (2 * i)
  have hHpos := cH_pos (2 * i)
  have hK_eq : ((cK (2 * i)).toNat : ℤ) = cK (2 * i) := Int.toNat_of_nonneg hKpos.le
  have hq'_eq : (q' : ℤ) = (q : ℤ) + cK (2 * i) := by
    dsimp [q']
    omega
  have hq_lt : q < q' := by omega
  have hq'_pos : 1 ≤ q' := by omega
  let p' : ℤ := num q + cH (2 * i)
  have hvi : p' * cK (2 * i) - (q' : ℤ) * cH (2 * i) = (n : ℤ) := by
    dsimp [p']
    rw [hq'_eq]
    have him := v_imax_eq hq
    unfold v at him
    change num q * cK (2 * imax q) - (q : ℤ) * cH (2 * imax q) = (L q : ℤ) at him
    rw [hLq] at him
    change num q * cK (2 * i) - (q : ℤ) * cH (2 * i) = (n : ℤ) at him
    linear_combination him
  have hvr : (n : ℤ) ≤ p' * cK (2 * (i + 1)) - (q' : ℤ) * cH (2 * (i + 1)) := by
    have hsucc := v_imax_succ_ge_add_two hq
    unfold v at hsucc
    change (L q : ℤ) + 2 ≤ num q * cK (2 * (i + 1)) - (q : ℤ) * cH (2 * (i + 1)) at hsucc
    rw [hLq] at hsucc
    rw [show 2 * (i + 1) = 2 * i + 2 from by ring] at hsucc ⊢
    have hep := det_even_prev_even i
    have hcalc : p' * cK (2 * i + 2) - (q' : ℤ) * cH (2 * i + 2) =
        (num q * cK (2 * i + 2) - (q : ℤ) * cH (2 * i + 2)) -
          (cH (2 * i + 2) * cK (2 * i) - cK (2 * i + 2) * cH (2 * i)) := by
      dsimp [p']
      rw [hq'_eq]
      ring
    linarith
  have hvl : 1 ≤ i → (n : ℤ) ≤ p' * cK (2 * (i - 1)) - (q' : ℤ) * cH (2 * (i - 1)) := by
    intro hi
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hi
    rw [show i - 1 = m from by omega]
    have hpred := L_le_v hq m
    unfold v at hpred
    rw [hLq] at hpred
    have hep := det_even_prev_even m
    have him2 : 2 * i = 2 * m + 2 := by rw [hm]; ring
    have hcalc : p' * cK (2 * m) - (q' : ℤ) * cH (2 * m) =
        (num q * cK (2 * m) - (q : ℤ) * cH (2 * m)) +
          (cH (2 * m + 2) * cK (2 * m) - cK (2 * m + 2) * cH (2 * m)) := by
      dsimp [p']
      rw [hq'_eq, him2]
      ring
    linarith
  have hn_pos : (0 : ℤ) < (n : ℤ) := by have := L_pos hq; omega
  have hall := w_ge_of_local_min hn_pos i hvi hvl hvr
  have hp'_nonneg : 0 ≤ p' := by dsimp [p']; linarith [num_pos q]
  have hsq : 2 * (q' : ℤ) ^ 2 < p' ^ 2 :=
    sq_gt_of_all_w_pos (by omega) hp'_nonneg (fun j => by have := hall j; omega)
  have hp'_lt : (q' : ℝ) * Real.sqrt 2 < (p' : ℝ) := by
    have hsqR : ((q' : ℝ) * Real.sqrt 2) ^ 2 < (p' : ℝ) ^ 2 := by
      rw [mul_pow, sqrt2_sq]
      have hsq' : (q' : ℤ) ^ 2 * 2 < p' ^ 2 := by linarith
      exact_mod_cast hsq'
    nlinarith [sqrt2_pos, show (0 : ℝ) ≤ (q' : ℝ) from by positivity,
      show (0 : ℝ) ≤ (p' : ℝ) from by exact_mod_cast hp'_nonneg]
  have hp'_sub_lt : (p' - 1 : ℝ) < (q' : ℝ) * Real.sqrt 2 := by
    dsimp [p']
    have hq'_R : (q' : ℝ) = (q : ℝ) + (cK (2 * i) : ℝ) := by exact_mod_cast hq'_eq
    rw [hq'_R]
    push_cast
    have h1 := num_sub_one_lt_mul_sqrt2 hq
    have h2 := cH_even_lt_sqrt2 i
    push_cast at h1
    linarith
  have hp'_eq : p' = num q' := num_eq_of_bounds hp'_lt hp'_sub_lt
  have hLq' : L q' = n := by
    have : (L q' : ℤ) = (n : ℤ) := by
      apply le_antisymm
      · have hLle := L_le_v hq'_pos i
        unfold v at hLle
        rw [← hp'_eq] at hLle
        linarith
      · have him' := v_imax_eq hq'_pos
        unfold v at him'
        have := hall (imax q')
        rw [← hp'_eq] at him'
        linarith
    omega
  exact ⟨hq_lt, hLq', hp'_eq.symm⟩

lemma no_between_RowSet {q q'' n : ℕ} (hq : q ∈ RowSet (n - 1)) (hq'' : q'' ∈ RowSet (n - 1))
    (h1 : q < q'') (h2 : q'' < q + (cK (2 * imax q)).toNat) : False := by
  have hqR := (RowSet_iff (n - 1) q).mp hq
  have hq''R := (RowSet_iff (n - 1) q'').mp hq''
  have hq1 : 1 ≤ q := hqR.1
  have hq''1 : 1 ≤ q'' := hq''R.1
  let i := imax q
  have hKpos := cK_pos (2 * i)
  have hK_eq : ((cK (2 * i)).toNat : ℤ) = cK (2 * i) := Int.toNat_of_nonneg hKpos.le
  set d : ℤ := (q'' : ℤ) - (q : ℤ)
  set c : ℤ := num q'' - num q
  have hd_pos : 0 < d := by omega
  have hd_lt : d < cK (2 * i) := by
    have h2' : q'' < q + (cK (2 * i)).toNat := h2
    dsimp [d]
    omega
  have hfrac_lt : num q'' * (q : ℤ) < num q * (q'' : ℤ) := by
    rw [RowSet] at hq''
    simp only [Set.mem_ofPred_eq] at hq''
    rcases hq'' with ⟨_, _, p'', hp''0, hbest⟩
    have hq_not_prev : ∀ j < n - 1, q ∉ RowSet j := by
      intro j hj hmem
      rw [RowSet_iff] at hmem
      omega
    have hnum_q_pos : 0 < (num q : ℝ) / (q : ℝ) - Real.sqrt 2 := by
      have hqR' : (0 : ℝ) < (q : ℝ) := by positivity
      rw [sub_pos, lt_div_iff₀ hqR']
      linarith [lt_num_mul_sqrt2 q]
    have hlt := hbest q hq1 h1 hq_not_prev (num q) hnum_q_pos
    have hnum''_le := num_le_of_pos_sub hq''1 hp''0
    have hqR' : (0 : ℝ) < (q : ℝ) := by positivity
    have hq''R' : (0 : ℝ) < (q'' : ℝ) := by positivity
    have hle'' : (num q'' : ℝ) / (q'' : ℝ) ≤ (p'' : ℝ) / (q'' : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hnum''_le) hq''R'.le
    have hfrac : (num q'' : ℝ) / (q'' : ℝ) < (num q : ℝ) / (q : ℝ) := by linarith
    rw [div_lt_div_iff₀ hq''R' hqR'] at hfrac
    exact_mod_cast hfrac
  have hcq : c * (q : ℤ) < num q * d := by
    dsimp [c, d]
    linarith
  have hvi_diff : 0 ≤ c * cK (2 * i) - d * cH (2 * i) := by
    have h1' := L_le_v hq''1 i
    have h2' := v_imax_eq hq1
    unfold v at h1' h2'
    have hL_eq : L q'' = L q := by omega
    dsimp [c, d, i]
    linarith
  have hvi_ne : c * cK (2 * i) - d * cH (2 * i) ≠ 0 := by
    intro heq
    have hdet := det_even_succ_odd i
    have heq' : c * cK (2 * i) = d * cH (2 * i) := by linarith
    have hdvd : cK (2 * i) ∣ d := by
      refine ⟨cH (2 * i + 1) * d - cK (2 * i + 1) * c, ?_⟩
      calc d = d * (cH (2 * i + 1) * cK (2 * i) - cK (2 * i + 1) * cH (2 * i)) := by rw [hdet, mul_one]
        _ = cK (2 * i) * cH (2 * i + 1) * d - cK (2 * i + 1) * (d * cH (2 * i)) := by ring
        _ = cK (2 * i) * cH (2 * i + 1) * d - cK (2 * i + 1) * (c * cK (2 * i)) := by rw [← heq']
        _ = cK (2 * i) * (cH (2 * i + 1) * d - cK (2 * i + 1) * c) := by ring
    have hle := Int.le_of_dvd hd_pos hdvd
    omega
  have hA : 1 ≤ c * cK (2 * i) - d * cH (2 * i) := by omega
  rcases Nat.eq_zero_or_pos i with hi0 | hipos
  · rw [hi0, mul_zero, cK_zero] at hd_lt
    omega
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hipos
    have hpred := L_le_v hq1 m
    have him := v_imax_eq hq1
    have hdiff := v_diff q m
    rw [show imax q = m + 1 from hm] at him
    have hslope : num q * cK (2 * m + 1) ≤ (q : ℤ) * cH (2 * m + 1) := by linarith
    have hmul : c * (q : ℤ) * cK (2 * m + 1) < num q * cK (2 * m + 1) * d := by
      have hKpos' : 0 < cK (2 * m + 1) := cK_pos _
      nlinarith
    have hmul2 : c * cK (2 * m + 1) * (q : ℤ) < d * cH (2 * m + 1) * (q : ℤ) := by nlinarith
    have hB0 : c * cK (2 * m + 1) < d * cH (2 * m + 1) := by nlinarith [show (0 : ℤ) < (q : ℤ) from by omega]
    have hB : 1 ≤ d * cH (2 * m + 1) - c * cK (2 * m + 1) := by omega
    have hdet := det_odd_pred_even m
    set A := c * cK (2 * i) - d * cH (2 * i)
    set B := d * cH (2 * m + 1) - c * cK (2 * m + 1)
    have hid : A * cK (2 * m + 1) + B * cK (2 * i) = d := by
      have him2 : 2 * imax q = 2 * m + 2 := by
        have hm' : imax q = m + 1 := hm
        rw [hm']
        ring
      calc A * cK (2 * m + 1) + B * cK (2 * i)
          = (c * cK (2 * m + 2) - d * cH (2 * m + 2)) * cK (2 * m + 1) +
              (d * cH (2 * m + 1) - c * cK (2 * m + 1)) * cK (2 * m + 2) := by
            dsimp [A, B, i]
            rw [him2]
        _ = d * (cH (2 * m + 1) * cK (2 * m + 2) - cK (2 * m + 1) * cH (2 * m + 2)) := by ring
        _ = d := by rw [hdet, mul_one]
    have hK1pos : 0 < cK (2 * m + 1) := cK_pos _
    have hlower : cK (2 * m + 1) + cK (2 * i) ≤ d := by
      rw [← hid]
      nlinarith
    omega

lemma RowSet_infinite {n : ℕ} (hn : 1 ≤ n) : {q : ℕ | q ∈ RowSet (n - 1)}.Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_
  intro a
  obtain ⟨q₀, hq₀⟩ := exists_mem_RowSet hn
  have hrec : ∀ k : ℕ, ∃ q ∈ RowSet (n - 1), k ≤ q := by
    intro k
    induction k with
    | zero => exact ⟨q₀, hq₀, Nat.zero_le _⟩
    | succ k ih =>
      rcases ih with ⟨q, hq, hkq⟩
      by_cases hlt : k + 1 ≤ q
      · exact ⟨q, hq, hlt⟩
      · have hqR := (RowSet_iff (n - 1) q).mp hq
        obtain ⟨hlt', hLq', _⟩ := next_mem_RowSet hqR.1 hqR.2
        have hq'mem : q + (cK (2 * imax q)).toNat ∈ RowSet (n - 1) := by
          rw [RowSet_iff]
          exact ⟨by omega, hLq'⟩
        exact ⟨q + (cK (2 * imax q)).toNat, hq'mem, by omega⟩
  obtain ⟨q, hq, haq⟩ := hrec (a + 1)
  exact ⟨q, hq, by omega⟩

lemma D_succ_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    let q := D n k
    let i := imax q
    D n (k + 1) = q + (cK (2 * i)).toNat ∧ num (D n (k + 1)) = num q + cH (2 * i) := by
  intro q i
  have hinf := RowSet_infinite hn
  have hmem_q : q ∈ RowSet (n - 1) := by
    dsimp [q, D]
    exact Nat.nth_mem_of_infinite hinf (k - 1)
  have hqR := (RowSet_iff (n - 1) q).mp hmem_q
  have hL_q : L q = n - 1 + 1 := hqR.2
  have hLn : L q = n := by omega
  obtain ⟨hq_lt, hLq', hnum'⟩ := next_mem_RowSet hqR.1 hLn
  set q' := q + (cK (2 * i)).toNat
  have hmem_q' : q' ∈ RowSet (n - 1) := by
    rw [RowSet_iff]
    exact ⟨by omega, by omega⟩
  have hD_succ : D n (k + 1) = Nat.nth (· ∈ RowSet (n - 1)) ((k - 1) + 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    dsimp [D]
    exact congrArg (Nat.nth (· ∈ RowSet (n - 1))) hk_eq
  have hD_mem : D n (k + 1) ∈ RowSet (n - 1) := by
    rw [hD_succ]
    exact Nat.nth_mem_of_infinite hinf (k - 1 + 1)
  have hD_gt : q < D n (k + 1) := by
    rw [hD_succ]
    exact Nat.nth_strictMono hinf (Nat.lt_succ_self (k - 1))
  have hge_q' : q' ≤ D n (k + 1) := by
    by_contra hlt
    push Not at hlt
    exact no_between_RowSet hmem_q hD_mem hD_gt hlt
  have hle_q' : D n (k + 1) ≤ q' := by
    classical
    have hcount_eq : Nat.nth (· ∈ RowSet (n - 1)) (Nat.count (· ∈ RowSet (n - 1)) q') = q' :=
      Nat.nth_count hmem_q'
    have hk_lt_count : k - 1 < Nat.count (· ∈ RowSet (n - 1)) q' := by
      by_contra hle
      push Not at hle
      have : q' ≤ q := by
        rw [← hcount_eq]
        exact (Nat.nth_strictMono hinf).monotone hle
      omega
    rw [hD_succ, ← hcount_eq]
    exact (Nat.nth_strictMono hinf).monotone (by omega)
  have hDq : D n (k + 1) = q' := le_antisymm hle_q' hge_q'
  refine ⟨hDq, ?_⟩
  rw [hDq]
  exact hnum'

theorem main_proof : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    (∃ i : ℕ, ((num (D n (k + 1)) - num (D n k) : ℚ) / ((D n (k + 1) : ℚ) - (D n k : ℚ))) =
        (cH (2 * i) : ℚ) / (cK (2 * i) : ℚ)) ∧
      num (D n k) * (D n (k + 1) : ℤ) - (D n k : ℤ) * num (D n (k + 1)) = n := by
  intro n k hn hk
  obtain ⟨hD, hnum⟩ := D_succ_eq hn hk
  set q := D n k
  set i := imax q
  have hinf := RowSet_infinite hn
  have hmem_q : q ∈ RowSet (n - 1) := Nat.nth_mem_of_infinite hinf (k - 1)
  have hqR := (RowSet_iff (n - 1) q).mp hmem_q
  have hKpos := cK_pos (2 * i)
  have hK_eq : ((cK (2 * i)).toNat : ℤ) = cK (2 * i) := Int.toNat_of_nonneg hKpos.le
  constructor
  · refine ⟨i, ?_⟩
    have hD_Q : (D n (k + 1) : ℚ) - (q : ℚ) = (cK (2 * i) : ℚ) := by
      have hD_Z : (D n (k + 1) : ℤ) = (q : ℤ) + cK (2 * i) := by
        rw [hD]
        push_cast
        rw [hK_eq]
      exact_mod_cast (by linarith : (D n (k + 1) : ℤ) - (q : ℤ) = cK (2 * i))
    have hnum_Q : (num (D n (k + 1)) - num q : ℚ) = (cH (2 * i) : ℚ) := by
      exact_mod_cast (by linarith : num (D n (k + 1)) - num q = cH (2 * i))
    rw [hD_Q, hnum_Q]
  · have hD_Z : (D n (k + 1) : ℤ) = (q : ℤ) + cK (2 * i) := by
      rw [hD]
      push_cast
      rw [hK_eq]
    have him := v_imax_eq hqR.1
    unfold v at him
    have hLn : L q = n := by omega
    rw [hLn] at him
    rw [hD_Z, hnum]
    linear_combination him

end Successor

end OMA.A143528Proof

open OMA.A143528Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a143528.main :=
  main_proof

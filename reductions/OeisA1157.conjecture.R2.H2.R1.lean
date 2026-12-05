import OMAReductions.R_OeisA1157_conjecture_R2

-- Reduction OeisA1157.conjecture.R2.H2.R1 of step OeisA1157.conjecture.R2.H2
-- Credit: @galkatz373

/-!
# Unitary-factor cancellation, parity & mod-3 invariance, and p-adic divisibility for OeisA1157.R2.H2

For prime exponent `r` and positive integers `n, m` with `n.primeFactors ≠ m.primeFactors` and
`Int.fract (σ_r(n) / n^r) = Int.fract (σ_r(m) / m^r)`:
1. **Exact ratio equality & unitary descent:** `1 ≤ σ_r(x) / x^r < 2` converts fractional-part
   equality into exact rational equality `σ_r(n) / n^r = σ_r(m) / m^r`. Strong induction on `n + m`
   cancels every common unitary prime power `p ^ e` (preserving `n.primeFactors ≠ m.primeFactors`),
   and eliminates coprime and divisibility pairs (`¬ n ∣ m`, `¬ m ∣ n`, `¬ n.Coprime m`).
2. **Exact `p`-adic divisibility:** whenever `n.factorization p < m.factorization p`,
   `p ^ (r * (m.factorization p - n.factorization p)) ∣ σ_r(m / p ^ m.factorization p)`
   (and symmetrically), forcing `2 ≤ n.primeFactors.card` and `2 ≤ m.primeFactors.card`.
3. **Exact parity invariance (`2 ∣ n ↔ 2 ∣ m`):** rational telescoping on odd divisors rules out
   all mixed-parity pairs.
4. **Exact odd mod-3 invariance (`Odd n → (3 ∣ n ↔ 3 ∣ m)`):** rational telescoping on 6-coprime
   divisors rules out all mixed-mod-3 odd pairs.

This splits `OeisA1157.R2.H2` into three strictly constrained subcases (`H1`: both even with
`v_2(n) ≠ v_2(m)`; `H2`: both odd and divisible by 3 with `v_3(n) ≠ v_3(m)`; `H3`: both coprime
to 6, all primes `≥ 5`).
-/

namespace OMA.R_OeisA1157_conjecture_R2_H2_R1

open ArithmeticFunction Finset
open OMA.R_OeisA1157_conjecture_R2

private theorem telescope_inv (N : ℕ) :
    (∑ j ∈ Ico 1 (N + 1), ((1 : ℚ) / (j : ℚ) - 1 / ((j : ℚ) + 1))) =
      1 - 1 / ((N : ℚ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Ico 1 (N + 1 + 1) = insert (N + 1) (Ico 1 (N + 1)) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    rw [hsplit, sum_insert (by simp), ih]
    push_cast
    ring

private theorem telescope_inv_from_two (N : ℕ) (hN : 2 ≤ N) :
    (∑ j ∈ Ico 3 (N + 1), ((1 : ℚ) / ((j : ℚ) - 1) - 1 / (j : ℚ))) =
      (1 : ℚ) / 2 - 1 / (N : ℚ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have hsplit : Ico 3 (N + 1 + 1) = insert (N + 1) (Ico 3 (N + 1)) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    rw [hsplit, sum_insert (by simp), ih]
    push_cast
    ring

private theorem two_pow_le_four_mul_three_pow {k : ℕ} (hk : 2 ≤ k) :
    2 ^ k ≤ 4 * 3 ^ (k - 2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ, show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]
    omega

private theorem three_pow_le_nine_mul_five_pow {k : ℕ} (hk : 2 ≤ k) :
    3 ^ k ≤ 9 * 5 ^ (k - 2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ, show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]
    omega

private theorem sum_union_le_rat (s₁ s₂ : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have h0 : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private theorem odd_ratio_lt {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (ho : Odd n) :
    (sigma k n : ℚ) / (n : ℚ) ^ k < 1 + 1 / (2 : ℚ) ^ k := by
  rw [ratio_eq_sum k n hn]
  have hsplit := Finset.sum_erase_add n.divisors (fun d => (1 : ℚ) / (d : ℚ) ^ k)
    (Nat.one_mem_divisors.mpr hn.ne')
  simp only [Nat.cast_one, one_pow, div_one] at hsplit
  rw [← hsplit]
  let img := (Ico 1 (n + 1)).image (fun j => 2 * j + 1)
  have hsub : n.divisors.erase 1 ⊆ img := by
    intro d hd
    have hm := mem_of_mem_erase hd
    have hne := ne_of_mem_erase hd
    have hpos := Nat.pos_of_mem_divisors hm
    have hle := Nat.divisor_le hm
    have hod : Odd d := ho.of_dvd_nat (Nat.dvd_of_mem_divisors hm)
    obtain ⟨j, hj⟩ := hod
    refine mem_image.mpr ⟨j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have hsum_le : ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ k ≤
      ∑ j ∈ Ico 1 (n + 1), (1 : ℚ) / ((2 * j + 1 : ℕ) : ℚ) ^ k := by
    calc ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ k
        ≤ ∑ d ∈ img, (1 : ℚ) / (d : ℚ) ^ k :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ j ∈ Ico 1 (n + 1), (1 : ℚ) / ((2 * j + 1 : ℕ) : ℚ) ^ k :=
          sum_image (fun a _ b _ hab => by omega)
  have hterm_le : ∑ j ∈ Ico 1 (n + 1), (1 : ℚ) / ((2 * j + 1 : ℕ) : ℚ) ^ k ≤
      (1 / (4 * (3 : ℚ) ^ (k - 2))) *
        ∑ j ∈ Ico 1 (n + 1), ((1 : ℚ) / (j : ℚ) - 1 / ((j : ℚ) + 1)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjq : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
    have h1 : (4 : ℚ) * (j : ℚ) * ((j : ℚ) + 1) ≤ ((2 * j + 1 : ℕ) : ℚ) ^ 2 := by
      push_cast; nlinarith
    have h2 : (3 : ℚ) ^ (k - 2) ≤ ((2 * j + 1 : ℕ) : ℚ) ^ (k - 2) :=
      pow_le_pow_left₀ (by norm_num) (by push_cast; linarith) (k - 2)
    have hpow_eq : ((2 * j + 1 : ℕ) : ℚ) ^ k =
        ((2 * j + 1 : ℕ) : ℚ) ^ (k - 2) * ((2 * j + 1 : ℕ) : ℚ) ^ 2 := by
      rw [← pow_add, show k - 2 + 2 = k by omega]
    have hdenom : 4 * (3 : ℚ) ^ (k - 2) * ((j : ℚ) * ((j : ℚ) + 1)) ≤
        ((2 * j + 1 : ℕ) : ℚ) ^ k := by
      rw [hpow_eq]
      have hmul := mul_le_mul h2 h1 (by positivity) (by positivity)
      linarith
    have hrhs : (1 / (4 * (3 : ℚ) ^ (k - 2))) * ((1 : ℚ) / (j : ℚ) - 1 / ((j : ℚ) + 1)) =
        1 / (4 * (3 : ℚ) ^ (k - 2) * ((j : ℚ) * ((j : ℚ) + 1))) := by
      field_simp; ring
    rw [hrhs]
    exact one_div_le_one_div_of_le (by positivity) hdenom
  rw [telescope_inv n] at hterm_le
  have h2le : (2 : ℚ) ^ k ≤ 4 * (3 : ℚ) ^ (k - 2) := by
    exact_mod_cast two_pow_le_four_mul_three_pow hk
  have hfrac_le : 1 / (4 * (3 : ℚ) ^ (k - 2)) ≤ 1 / (2 : ℚ) ^ k :=
    one_div_le_one_div_of_le (by positivity) h2le
  have hpos_rem : (0 : ℚ) < (1 / (4 * (3 : ℚ) ^ (k - 2))) * (1 / ((n : ℚ) + 1)) := by positivity
  linarith

private theorem ratio_ge_of_dvd {k m p : ℕ} (hm : 0 < m) (hp : 1 < p) (hd : p ∣ m) :
    1 + 1 / (p : ℚ) ^ k ≤ (sigma k m : ℚ) / (m : ℚ) ^ k := by
  rw [ratio_eq_sum k m hm]
  have hsub : ({1, p} : Finset ℕ) ⊆ m.divisors := by
    intro d hd'
    simp only [mem_insert, mem_singleton] at hd'
    rcases hd' with rfl | rfl
    · exact Nat.one_mem_divisors.mpr hm.ne'
    · exact Nat.mem_divisors.mpr ⟨hd, hm.ne'⟩
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (f := fun d : ℕ => (1 : ℚ) / (d : ℚ) ^ k)
    (fun _ _ _ => by positivity)
  rw [sum_pair (by omega : 1 ≠ p)] at hsum
  simpa using hsum

private theorem two_dvd_iff_of_cross {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m)
    (hcross : sigma k n * m ^ k = sigma k m * n ^ k) : 2 ∣ n ↔ 2 ∣ m := by
  have hrat : (sigma k n : ℚ) / (n : ℚ) ^ k = (sigma k m : ℚ) / (m : ℚ) ^ k := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast hcross
  constructor
  · intro h2n
    by_contra h2m
    have hmo : Odd m := by rw [Nat.odd_iff]; omega
    have hlt := odd_ratio_lt hk hm hmo
    have hge := ratio_ge_of_dvd (k := k) hn (by decide : 1 < 2) h2n
    linarith
  · intro h2m
    by_contra h2n
    have hno : Odd n := by rw [Nat.odd_iff]; omega
    have hlt := odd_ratio_lt hk hn hno
    have hge := ratio_ge_of_dvd (k := k) hm (by decide : 1 < 2) h2m
    linarith

private theorem coprime_six_ratio_lt {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (ho : Odd n) (h3 : ¬ 3 ∣ n) :
    (sigma k n : ℚ) / (n : ℚ) ^ k < 1 + 1 / (3 : ℚ) ^ k := by
  rw [ratio_eq_sum k n hn]
  have hsplit := Finset.sum_erase_add n.divisors (fun d => (1 : ℚ) / (d : ℚ) ^ k)
    (Nat.one_mem_divisors.mpr hn.ne')
  simp only [Nat.cast_one, one_pow, div_one] at hsplit
  rw [← hsplit]
  let N := max 2 (n + 1)
  have hN2 : 2 ≤ N := le_max_left 2 (n + 1)
  let small : Finset ℕ := {5, 7, 11, 13}
  let tailM := (Ico 3 (N + 1)).image (fun j => 6 * j - 1)
  let tailP := (Ico 3 (N + 1)).image (fun j => 6 * j + 1)
  have hsub : n.divisors.erase 1 ⊆ small ∪ (tailM ∪ tailP) := by
    intro d hd
    have hm := mem_of_mem_erase hd
    have hne := ne_of_mem_erase hd
    have hpos := Nat.pos_of_mem_divisors hm
    have hle := Nat.divisor_le hm
    have hdvd := Nat.dvd_of_mem_divisors hm
    have hod : Odd d := ho.of_dvd_nat hdvd
    have hnot3 : ¬ 3 ∣ d := fun h => h3 (h.trans hdvd)
    have hmod2 : d % 2 = 1 := Nat.odd_iff.mp hod
    have hmod6 : d % 6 = 1 ∨ d % 6 = 5 := by omega
    rcases hmod6 with h1 | h5
    · let j := d / 6
      have hdj : d = 6 * j + 1 := by omega
      by_cases hj3 : j < 3
      · have : d = 7 ∨ d = 13 := by omega
        rcases this with rfl | rfl <;> simp [small]
      · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨j, mem_Ico.mpr ⟨by omega, ?_⟩, by omega⟩))
        have : j ≤ n := by omega
        exact lt_of_le_of_lt (le_trans this (le_trans (Nat.le_succ n) (le_max_right 2 (n + 1)))) (Nat.lt_succ_self N)
    · let j := d / 6 + 1
      have hdj : d = 6 * j - 1 := by omega
      by_cases hj3 : j < 3
      · have : d = 5 ∨ d = 11 := by omega
        rcases this with rfl | rfl <;> simp [small]
      · refine mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨j, mem_Ico.mpr ⟨by omega, ?_⟩, by omega⟩))
        have : j ≤ n + 1 := by omega
        exact lt_of_le_of_lt (le_trans this (le_max_right 2 (n + 1))) (Nat.lt_succ_self N)
  have hscale : ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ k ≤
      (1 / (5 : ℚ) ^ (k - 2)) * ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hm := mem_of_mem_erase hd
    have hne := ne_of_mem_erase hd
    have hpos := Nat.pos_of_mem_divisors hm
    have hdvd := Nat.dvd_of_mem_divisors hm
    have hod : Odd d := ho.of_dvd_nat hdvd
    have hnot3 : ¬ 3 ∣ d := fun h => h3 (h.trans hdvd)
    have hd5 : 5 ≤ d := by have := Nat.odd_iff.mp hod; omega
    have h5le : (5 : ℚ) ^ (k - 2) ≤ (d : ℚ) ^ (k - 2) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd5) (k - 2)
    have hpow_eq : (d : ℚ) ^ k = (d : ℚ) ^ (k - 2) * (d : ℚ) ^ 2 := by
      rw [← pow_add, show k - 2 + 2 = k by omega]
    have hdenom : (5 : ℚ) ^ (k - 2) * (d : ℚ) ^ 2 ≤ (d : ℚ) ^ k := by
      rw [hpow_eq]; exact mul_le_mul_of_nonneg_right h5le (by positivity)
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) hdenom
  have hsum2_le : ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ 2 ≤
      (∑ d ∈ small, (1 : ℚ) / (d : ℚ) ^ 2) +
        ((∑ d ∈ tailM, (1 : ℚ) / (d : ℚ) ^ 2) + (∑ d ∈ tailP, (1 : ℚ) / (d : ℚ) ^ 2)) := by
    have h1 : ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ 2 ≤
        ∑ d ∈ small ∪ (tailM ∪ tailP), (1 : ℚ) / (d : ℚ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : ∑ d ∈ small ∪ (tailM ∪ tailP), (1 : ℚ) / (d : ℚ) ^ 2 ≤
        (∑ d ∈ small, (1 : ℚ) / (d : ℚ) ^ 2) + ∑ d ∈ tailM ∪ tailP, (1 : ℚ) / (d : ℚ) ^ 2 :=
      sum_union_le_rat small (tailM ∪ tailP) (fun d => (1 : ℚ) / (d : ℚ) ^ 2)
        (fun d => div_nonneg zero_le_one (sq_nonneg (d : ℚ)))
    have h3 : ∑ d ∈ tailM ∪ tailP, (1 : ℚ) / (d : ℚ) ^ 2 ≤
        (∑ d ∈ tailM, (1 : ℚ) / (d : ℚ) ^ 2) + ∑ d ∈ tailP, (1 : ℚ) / (d : ℚ) ^ 2 :=
      sum_union_le_rat tailM tailP (fun d => (1 : ℚ) / (d : ℚ) ^ 2)
        (fun d => div_nonneg zero_le_one (sq_nonneg (d : ℚ)))
    linarith
  have hsmall_val : ∑ d ∈ small, (1 : ℚ) / (d : ℚ) ^ 2 =
      1 / 25 + 1 / 49 + 1 / 121 + 1 / 169 := by
    simp only [small]
    norm_num
  have htailM_eq : ∑ d ∈ tailM, (1 : ℚ) / (d : ℚ) ^ 2 =
      ∑ j ∈ Ico 3 (N + 1), (1 : ℚ) / ((6 * j - 1 : ℕ) : ℚ) ^ 2 := by
    apply sum_image
    intro a ha b hb hab
    dsimp only at hab
    have := (mem_Ico.mp ha).1; have := (mem_Ico.mp hb).1; omega
  have htailP_eq : ∑ d ∈ tailP, (1 : ℚ) / (d : ℚ) ^ 2 =
      ∑ j ∈ Ico 3 (N + 1), (1 : ℚ) / ((6 * j + 1 : ℕ) : ℚ) ^ 2 := by
    apply sum_image
    intro a _ b _ hab
    dsimp only at hab; omega
  have htail_le : (∑ d ∈ tailM, (1 : ℚ) / (d : ℚ) ^ 2) + (∑ d ∈ tailP, (1 : ℚ) / (d : ℚ) ^ 2) ≤
      (1 / 18 : ℚ) * ∑ j ∈ Ico 3 (N + 1), ((1 : ℚ) / ((j : ℚ) - 1) - 1 / (j : ℚ)) := by
    rw [htailM_eq, htailP_eq, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro j hj
    have hj3 : 3 ≤ j := (mem_Ico.mp hj).1
    have hjq : (3 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj3
    have hcM : ((6 * j - 1 : ℕ) : ℚ) = 6 * (j : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    have hcP : ((6 * j + 1 : ℕ) : ℚ) = 6 * (j : ℚ) + 1 := by push_cast; rfl
    rw [hcM, hcP]
    have hM : 36 * ((j : ℚ) - 1) * (j : ℚ) ≤ (6 * (j : ℚ) - 1) ^ 2 := by nlinarith
    have hP : 36 * ((j : ℚ) - 1) * (j : ℚ) ≤ (6 * (j : ℚ) + 1) ^ 2 := by nlinarith
    have hM' : 1 / (6 * (j : ℚ) - 1) ^ 2 ≤ 1 / (36 * ((j : ℚ) - 1) * (j : ℚ)) :=
      one_div_le_one_div_of_le (by nlinarith) hM
    have hP' : 1 / (6 * (j : ℚ) + 1) ^ 2 ≤ 1 / (36 * ((j : ℚ) - 1) * (j : ℚ)) :=
      one_div_le_one_div_of_le (by nlinarith) hP
    have hrhs : (1 / 18 : ℚ) * (1 / ((j : ℚ) - 1) - 1 / (j : ℚ)) =
        1 / (36 * ((j : ℚ) - 1) * (j : ℚ)) + 1 / (36 * ((j : ℚ) - 1) * (j : ℚ)) := by
      have hj0 : (j : ℚ) ≠ 0 := by linarith
      have hj1 : (j : ℚ) - 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  rw [telescope_inv_from_two N hN2] at htail_le
  have htail_lt : (1 / 18 : ℚ) * (1 / 2 - 1 / (N : ℚ)) < 1 / 36 := by
    have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
    have : (0 : ℚ) < 1 / (N : ℚ) := by positivity
    linarith
  have hsum2_lt : ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ 2 < 1 / 9 := by linarith
  have h5pos : (0 : ℚ) < 1 / (5 : ℚ) ^ (k - 2) := by positivity
  have hscaled_lt : (1 / (5 : ℚ) ^ (k - 2)) * ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ 2 <
      (1 / (5 : ℚ) ^ (k - 2)) * (1 / 9) :=
    mul_lt_mul_of_pos_left hsum2_lt h5pos
  have h3le : (3 : ℚ) ^ k ≤ 9 * (5 : ℚ) ^ (k - 2) := by
    exact_mod_cast three_pow_le_nine_mul_five_pow hk
  have hfrac_le : (1 / (5 : ℚ) ^ (k - 2)) * (1 / 9) ≤ 1 / (3 : ℚ) ^ k := by
    rw [one_div_mul_one_div, mul_comm ((5 : ℚ) ^ (k - 2)) 9]
    exact one_div_le_one_div_of_le (by positivity) h3le
  linarith

private theorem three_dvd_iff_of_odd_cross {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m)
    (hno : Odd n) (hmo : Odd m) (hcross : sigma k n * m ^ k = sigma k m * n ^ k) :
    3 ∣ n ↔ 3 ∣ m := by
  have hrat : (sigma k n : ℚ) / (n : ℚ) ^ k = (sigma k m : ℚ) / (m : ℚ) ^ k := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast hcross
  constructor
  · intro h3n
    by_contra h3m
    have hlt := coprime_six_ratio_lt hk hm hmo h3m
    have hge := ratio_ge_of_dvd (k := k) hn (by decide : 1 < 3) h3n
    linarith
  · intro h3m
    by_contra h3n
    have hlt := coprime_six_ratio_lt hk hn hno h3n
    have hge := ratio_ge_of_dvd (k := k) hm (by decide : 1 < 3) h3m
    linarith

private theorem ratio_eq_one_imp (k n : ℕ) (hn : 0 < n)
    (h : (sigma k n : ℚ) / (n : ℚ) ^ k = 1) : n = 1 := by
  by_contra hne
  have hsplit := Finset.sum_erase_add n.divisors (fun d => (1 : ℚ) / (d : ℚ) ^ k)
    (Nat.one_mem_divisors.mpr hn.ne')
  simp only [Nat.cast_one, one_pow, div_one] at hsplit
  rw [ratio_eq_sum k n hn, ← hsplit] at h
  have hmem : n ∈ n.divisors.erase 1 := mem_erase.mpr ⟨hne, Nat.mem_divisors_self n hn.ne'⟩
  have hterm : 1 / (n : ℚ) ^ k ≤ ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ k :=
    single_le_sum (f := fun d : ℕ => (1 : ℚ) / (d : ℚ) ^ k) (fun _ _ => by positivity) hmem
  have hpos : 0 < (1 : ℚ) / (n : ℚ) ^ k := by positivity
  linarith

private theorem eq_one_of_coprime_cross {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (hc : n.Coprime m) (h : sigma k n * m ^ k = sigma k m * n ^ k) : n = 1 := by
  have hkp : 0 < k := by omega
  have hcp : (n ^ k).Coprime (m ^ k) :=
    (Nat.coprime_pow_left_iff hkp n (m ^ k)).mpr ((Nat.coprime_pow_right_iff hkp n m).mpr hc)
  have hd : n ^ k ∣ sigma k n * m ^ k := by rw [h]; exact dvd_mul_left _ _
  obtain ⟨a, ha⟩ := hcp.dvd_of_dvd_mul_right hd
  have hrat : (sigma k n : ℚ) / (n : ℚ) ^ k = (a : ℚ) := by
    rw [ha, Nat.cast_mul, Nat.cast_pow]; field_simp
  obtain ⟨hlo, hhi⟩ := ratio_bounds k n hk hn
  rw [hrat] at hlo hhi
  have ha₁ : 1 ≤ a := by exact_mod_cast hlo
  have ha₂ : a < 2 := by exact_mod_cast hhi
  apply ratio_eq_one_imp k n hn
  rw [hrat, show a = 1 by omega, Nat.cast_one]

private theorem ratio_lt_of_dvd_of_ne {k n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hdvd : n ∣ m) (hne : n ≠ m) :
    (sigma k n : ℚ) / (n : ℚ) ^ k < (sigma k m : ℚ) / (m : ℚ) ^ k := by
  rw [ratio_eq_sum k n hn, ratio_eq_sum k m hm]
  have hsub : n.divisors ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hdvd, hm.ne'⟩
  have hmissing : m ∉ n.divisors := fun hmem =>
    hne (Nat.dvd_antisymm hdvd (Nat.dvd_of_mem_divisors hmem))
  exact sum_lt_sum_of_subset (f := fun d : ℕ => (1 : ℚ) / (d : ℚ) ^ k)
    hsub (Nat.mem_divisors_self m hm.ne') hmissing (by positivity) (fun _ _ _ => by positivity)

private theorem not_dvd_sigma_prime_pow {k p e : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    ¬ p ∣ sigma k (p ^ e) := by
  rw [sigma_apply_prime_pow hp]
  have hmod : (∑ i ∈ range (e + 1), p ^ (i * k)) % p = 1 % p := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih]
      have hdvd : p ∣ p ^ ((e + 1) * k) := dvd_pow_self p (by positivity)
      rw [Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
  intro hd
  have h0 := Nat.mod_eq_zero_of_dvd hd
  rw [hmod, Nat.mod_eq_of_lt hp.one_lt] at h0
  omega

private theorem prime_pow_dvd_cofactor_sigma {k n m p : ℕ} (hk : 1 ≤ k)
    (hn : 0 < n) (hm : 0 < m) (hp : p.Prime)
    (hcross : sigma k n * m ^ k = sigma k m * n ^ k)
    (hlt : n.factorization p < m.factorization p) :
    p ^ (k * (m.factorization p - n.factorization p)) ∣ sigma k (m / p ^ m.factorization p) := by
  set a := n.factorization p
  set b := m.factorization p
  set u := n / p ^ a
  set v := m / p ^ b
  have hnu : p ^ a * u = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hmv : p ^ b * v = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
  have hcop_u : (p ^ a).Coprime u := (Nat.coprime_ordCompl hp hn.ne').pow_left a
  have hcop_v : (p ^ b).Coprime v := (Nat.coprime_ordCompl hp hm.ne').pow_left b
  have hσn : sigma k n = sigma k (p ^ a) * sigma k u := by
    conv_lhs => rw [← hnu]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop_u
  have hσm : sigma k m = sigma k (p ^ b) * sigma k v := by
    conv_lhs => rw [← hmv]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop_v
  have hpow_b : p ^ (k * b) = p ^ (k * a) * p ^ (k * (b - a)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hlt.le]
  have hmul : (sigma k (p ^ a) * sigma k u) * (p ^ (k * b) * v ^ k) =
      (sigma k (p ^ b) * sigma k v) * (p ^ (k * a) * u ^ k) := by
    have h1 : m ^ k = p ^ (k * b) * v ^ k := by
      rw [← hmv, mul_pow, ← pow_mul, mul_comm b k]
    have h2 : n ^ k = p ^ (k * a) * u ^ k := by
      rw [← hnu, mul_pow, ← pow_mul, mul_comm a k]
    rw [hσn, hσm, h1, h2] at hcross
    exact hcross
  rw [hpow_b] at hmul
  have hcancel : sigma k (p ^ a) * sigma k u * v ^ k * p ^ (k * (b - a)) =
      sigma k (p ^ b) * sigma k v * u ^ k := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (k * a))
    linarith only [hmul]
  have hdvd : p ^ (k * (b - a)) ∣ sigma k (p ^ b) * sigma k v * u ^ k :=
    ⟨sigma k (p ^ a) * sigma k u * v ^ k, by linarith only [hcancel]⟩
  have hcop1 : (p ^ (k * (b - a))).Coprime (u ^ k) :=
    ((Nat.coprime_ordCompl hp hn.ne').pow_left _).pow_right k
  have hcop2 : (p ^ (k * (b - a))).Coprime (sigma k (p ^ b)) :=
    (hp.coprime_iff_not_dvd.2 (not_dvd_sigma_prime_pow hk hp)).pow_left _
  exact hcop2.dvd_of_dvd_mul_left (hcop1.dvd_of_dvd_mul_right hdvd)

private theorem two_le_primeFactors_card {k n m : ℕ} (hk : 1 ≤ k) (hn : 0 < n) (hm : 0 < m)
    (hnm : ¬ n ∣ m) (hcop : ¬ n.Coprime m)
    (hfac_ne : ∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p)
    (hcross : sigma k n * m ^ k = sigma k m * n ^ k) :
    2 ≤ n.primeFactors.card := by
  by_contra hlt
  have hpos : 1 ≤ n.primeFactors.card := by
    by_contra h0
    have hn1 : n = 1 := by
      rcases Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp (by omega : n.primeFactors.card = 0)) with rfl | rfl
      · omega
      · rfl
    subst hn1; exact hnm (one_dvd m)
  obtain ⟨p, hpf⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
  have hpm : p ∈ n.primeFactors := by simp [hpf]
  have hpp := Nat.prime_of_mem_primeFactors hpm
  have hprod := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [hpf, Finset.prod_singleton] at hprod
  have hpm_dvd : p ∣ m := by
    by_contra hnd
    apply hcop
    rw [hprod]
    exact (hpp.coprime_iff_not_dvd.2 hnd).pow_left _
  have hpm_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpm_dvd, hm.ne'⟩
  have hne := hfac_ne p hpm hpm_mem
  have hgt : m.factorization p < n.factorization p := by
    by_contra hle
    have hle' : n.factorization p ≤ m.factorization p := by omega
    apply hnm
    rw [hprod]
    exact (hpp.pow_dvd_iff_le_factorization hm.ne').2 hle'
  have hdvd := prime_pow_dvd_cofactor_sigma hk hm hn hpp hcross.symm hgt
  have hdiv1 : n / p ^ n.factorization p = 1 := by
    have := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hpp.pos _)
    rw [this, mul_one, ← hprod]
  rw [hdiv1] at hdvd
  have hσ1 : sigma k 1 = 1 := by simp
  rw [hσ1] at hdvd
  have hne0 : k * (n.factorization p - m.factorization p) ≠ 0 := by
    have : 0 < n.factorization p - m.factorization p := by omega
    positivity
  exact hpp.not_dvd_one (dvd_trans (dvd_pow_self p hne0) hdvd)

private theorem ordCompl_primeFactors {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (n / p ^ n.factorization p).primeFactors = n.primeFactors.erase p := by
  ext q
  simp only [Nat.mem_primeFactors, mem_erase, ne_eq]
  have hm0 : n / p ^ n.factorization p ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  constructor
  · rintro ⟨hq, hqd, -⟩
    have hne : q ≠ p := by
      rintro rfl
      have hcop := Nat.coprime_ordCompl hq hn
      exact hq.not_dvd_one (Nat.dvd_gcd dvd_rfl hqd |>.trans (by rw [hcop]))
    exact ⟨hne, hq, hqd.trans (Nat.ordCompl_dvd n p), hn⟩
  · rintro ⟨hne, hq, hqd, -⟩
    have hmul : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hcop : Nat.Coprime q (p ^ n.factorization p) :=
      ((Nat.coprime_primes hq hp).2 hne).pow_right _
    exact ⟨hq, hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hqd), hm0⟩

private theorem strip_common_unitary {r : ℕ} (hr : r.Prime) :
    ∀ total n m : ℕ, n + m = total → 0 < n → 0 < m →
      n.primeFactors ≠ m.primeFactors →
      (sigma r n : ℚ) / (n : ℚ) ^ r = (sigma r m : ℚ) / (m : ℚ) ^ r →
      ∃ n' m' : ℕ, 0 < n' ∧ 0 < m' ∧ ¬ n' ∣ m' ∧ ¬ m' ∣ n' ∧ ¬ n'.Coprime m' ∧
        n'.primeFactors ≠ m'.primeFactors ∧
        (∀ p ∈ n'.primeFactors, p ∈ m'.primeFactors → n'.factorization p ≠ m'.factorization p) ∧
        sigma r n' * m' ^ r = sigma r m' * n' ^ r := by
  intro total
  induction total using Nat.strong_induction_on with
  | h total ih =>
    intro n m htot hn hm hsupp hrat
    have hne : n ≠ m := fun h => hsupp (by rw [h])
    have hcross : sigma r n * m ^ r = sigma r m * n ^ r := by
      have hq := (div_eq_div_iff (by positivity : (n : ℚ) ^ r ≠ 0)
        (by positivity : (m : ℚ) ^ r ≠ 0)).mp hrat
      exact_mod_cast hq
    have hncop : ¬ n.Coprime m := fun hc =>
      hne ((eq_one_of_coprime_cross hr.two_le hn hc hcross).trans
        (eq_one_of_coprime_cross hr.two_le hm hc.symm hcross.symm).symm)
    have hnm : ¬ n ∣ m := fun hd => (ratio_lt_of_dvd_of_ne hn hm hd hne).ne hrat
    have hmn : ¬ m ∣ n := fun hd => (ratio_lt_of_dvd_of_ne hm hn hd hne.symm).ne hrat.symm
    by_cases hunit : ∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p
    · exact ⟨n, m, hn, hm, hnm, hmn, hncop, hsupp, hunit, hcross⟩
    · push Not at hunit
      obtain ⟨p, hpn, hpm, heq⟩ := hunit
      have hpp := Nat.prime_of_mem_primeFactors hpn
      have hpd := Nat.dvd_of_mem_primeFactors hpn
      have he1 : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hn.ne' hpd
      let d := p ^ n.factorization p
      have hd1 : 1 < d := one_lt_pow₀ hpp.one_lt (by omega)
      have hd0 : 0 < d := by omega
      let a := n / d
      let b := m / d
      have ha0 : 0 < a := Nat.ordCompl_pos p hn.ne'
      have hb0 : 0 < b := by
        have : d = p ^ m.factorization p := by dsimp [d]; rw [heq]
        dsimp [b]; rw [this]; exact Nat.ordCompl_pos p hm.ne'
      have hna : d * a = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hmb : d * b = m := by
        have : d = p ^ m.factorization p := by dsimp [d]; rw [heq]
        dsimp [b]; rw [this]; exact Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      have hca : d.Coprime a := (Nat.coprime_ordCompl hpp hn.ne').pow_left _
      have hcb : d.Coprime b := by
        have : d = p ^ m.factorization p := by dsimp [d]; rw [heq]
        dsimp [b]; rw [this]; exact (Nat.coprime_ordCompl hpp hm.ne').pow_left _
      have hal : a < n := by nlinarith
      have hbl : b < m := by nlinarith
      have hpf_a : a.primeFactors = n.primeFactors.erase p := ordCompl_primeFactors hn.ne' hpp
      have hpf_b : b.primeFactors = m.primeFactors.erase p := by
        have : d = p ^ m.factorization p := by dsimp [d]; rw [heq]
        dsimp [b]; rw [this]; exact ordCompl_primeFactors hm.ne' hpp
      have hsupp' : a.primeFactors ≠ b.primeFactors := by
        intro heq_pf
        apply hsupp
        rw [hpf_a, hpf_b] at heq_pf
        rw [← insert_erase hpn, ← insert_erase hpm, heq_pf]
      have hrat_mul : ∀ x : ℕ, d.Coprime x →
          (sigma r (d * x) : ℚ) / ((d * x : ℕ) : ℚ) ^ r =
            ((sigma r d : ℚ) / (d : ℚ) ^ r) * ((sigma r x : ℚ) / (x : ℚ) ^ r) := by
        intro x hcx
        rw [isMultiplicative_sigma.map_mul_of_coprime hcx, Nat.cast_mul, Nat.cast_mul, mul_pow,
          div_mul_div_comm]
      have hrat' : (sigma r a : ℚ) / (a : ℚ) ^ r = (sigma r b : ℚ) / (b : ℚ) ^ r := by
        rw [← hna, ← hmb, hrat_mul a hca, hrat_mul b hcb] at hrat
        have hnz : (sigma r d : ℚ) / (d : ℚ) ^ r ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le zero_lt_one (ratio_bounds r d hr.two_le hd0).1)
        exact mul_left_cancel₀ hnz hrat
      exact ih (a + b) (by omega) a b rfl ha0 hb0 hsupp' hrat'

/-- Prime-exponent even case (`2 ∣ n ∧ 2 ∣ m` with `n.factorization 2 ≠ m.factorization 2`),
at least 2 prime factors on each side, no common unitary prime powers, and exact `p`-adic
divisibility on every differing prime. -/
def H1 : Prop :=
  ∀ r n m : ℕ, r.Prime → 0 < n → 0 < m → 2 ∣ n → 2 ∣ m →
    n.factorization 2 ≠ m.factorization 2 →
    ¬ n ∣ m → ¬ m ∣ n → n.primeFactors ≠ m.primeFactors →
    2 ≤ n.primeFactors.card → 2 ≤ m.primeFactors.card →
    (∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p) →
    (∀ p : ℕ, p.Prime → n.factorization p < m.factorization p →
      p ^ (r * (m.factorization p - n.factorization p)) ∣ sigma r (m / p ^ m.factorization p)) →
    (∀ p : ℕ, p.Prime → m.factorization p < n.factorization p →
      p ^ (r * (n.factorization p - m.factorization p)) ∣ sigma r (n / p ^ n.factorization p)) →
    sigma r n * m ^ r ≠ sigma r m * n ^ r

/-- Prime-exponent odd divisible-by-3 case (`Odd n ∧ Odd m ∧ 3 ∣ n ∧ 3 ∣ m` with
`n.factorization 3 ≠ m.factorization 3`), at least 2 prime factors on each side, no common
unitary prime powers, and exact `p`-adic divisibility on every differing prime. -/
def H2 : Prop :=
  ∀ r n m : ℕ, r.Prime → Odd n → Odd m → 3 ∣ n → 3 ∣ m →
    n.factorization 3 ≠ m.factorization 3 →
    ¬ n ∣ m → ¬ m ∣ n → n.primeFactors ≠ m.primeFactors →
    2 ≤ n.primeFactors.card → 2 ≤ m.primeFactors.card →
    (∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p) →
    (∀ p : ℕ, p.Prime → n.factorization p < m.factorization p →
      p ^ (r * (m.factorization p - n.factorization p)) ∣ sigma r (m / p ^ m.factorization p)) →
    (∀ p : ℕ, p.Prime → m.factorization p < n.factorization p →
      p ^ (r * (n.factorization p - m.factorization p)) ∣ sigma r (n / p ^ n.factorization p)) →
    sigma r n * m ^ r ≠ sigma r m * n ^ r

/-- Prime-exponent 6-coprime case (`Odd n ∧ Odd m ∧ ¬ 3 ∣ n ∧ ¬ 3 ∣ m`, all prime factors `≥ 5`),
at least 2 prime factors on each side, no common unitary prime powers, and exact `p`-adic
divisibility on every differing prime. -/
def H3 : Prop :=
  ∀ r n m : ℕ, r.Prime → Odd n → Odd m → ¬ 3 ∣ n → ¬ 3 ∣ m →
    ¬ n ∣ m → ¬ m ∣ n → ¬ n.Coprime m → n.primeFactors ≠ m.primeFactors →
    2 ≤ n.primeFactors.card → 2 ≤ m.primeFactors.card →
    (∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p) →
    (∀ p : ℕ, p.Prime → n.factorization p < m.factorization p →
      p ^ (r * (m.factorization p - n.factorization p)) ∣ sigma r (m / p ^ m.factorization p)) →
    (∀ p : ℕ, p.Prime → m.factorization p < n.factorization p →
      p ^ (r * (n.factorization p - m.factorization p)) ∣ sigma r (n / p ^ n.factorization p)) →
    sigma r n * m ^ r ≠ sigma r m * n ^ r

theorem main : H1 → H2 → H3 → OMA.R_OeisA1157_conjecture_R2.H2 := by
  intro h1 h2 h3 r hr n₀ m₀ hn₀ hm₀ hsupp₀ hfract
  obtain ⟨hnlo, hnhi⟩ := ratio_bounds r n₀ hr.two_le hn₀
  obtain ⟨hmlo, hmhi⟩ := ratio_bounds r m₀ hr.two_le hm₀
  have hnf : ⌊(sigma r n₀ : ℚ) / (n₀ : ℚ) ^ r⌋ = 1 :=
    Int.floor_eq_iff.mpr (by norm_num; exact ⟨hnlo, hnhi⟩)
  have hmf : ⌊(sigma r m₀ : ℚ) / (m₀ : ℚ) ^ r⌋ = 1 :=
    Int.floor_eq_iff.mpr (by norm_num; exact ⟨hmlo, hmhi⟩)
  have hrat₀ : (sigma r n₀ : ℚ) / (n₀ : ℚ) ^ r = (sigma r m₀ : ℚ) / (m₀ : ℚ) ^ r := by
    simpa [Int.fract, hnf, hmf] using hfract
  obtain ⟨n, m, hn, hm, hnm, hmn, hncop, hsupp, hfac_ne, hcross⟩ :=
    strip_common_unitary hr (n₀ + m₀) n₀ m₀ rfl hn₀ hm₀ hsupp₀ hrat₀
  have hfac_ne_sym : ∀ p ∈ m.primeFactors, p ∈ n.primeFactors → m.factorization p ≠ n.factorization p :=
    fun p hpm hpn => (hfac_ne p hpn hpm).symm
  have hcard_n : 2 ≤ n.primeFactors.card :=
    two_le_primeFactors_card hr.one_lt.le hn hm hnm hncop hfac_ne hcross
  have hcard_m : 2 ≤ m.primeFactors.card :=
    two_le_primeFactors_card hr.one_lt.le hm hn hmn (fun h => hncop h.symm) hfac_ne_sym hcross.symm
  have hdvd_nm : ∀ p : ℕ, p.Prime → n.factorization p < m.factorization p →
      p ^ (r * (m.factorization p - n.factorization p)) ∣ sigma r (m / p ^ m.factorization p) :=
    fun p hp hlt => prime_pow_dvd_cofactor_sigma hr.one_lt.le hn hm hp hcross hlt
  have hdvd_mn : ∀ p : ℕ, p.Prime → m.factorization p < n.factorization p →
      p ^ (r * (n.factorization p - m.factorization p)) ∣ sigma r (n / p ^ n.factorization p) :=
    fun p hp hlt => prime_pow_dvd_cofactor_sigma hr.one_lt.le hm hn hp hcross.symm hlt
  have h2iff := two_dvd_iff_of_cross hr.two_le hn hm hcross
  by_cases h2n : 2 ∣ n
  · have h2m : 2 ∣ m := h2iff.mp h2n
    have h2ne : n.factorization 2 ≠ m.factorization 2 :=
      hfac_ne 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn.ne'⟩)
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2m, hm.ne'⟩)
    exact h1 r n m hr hn hm h2n h2m h2ne hnm hmn hsupp hcard_n hcard_m hfac_ne hdvd_nm hdvd_mn hcross
  · have h2m : ¬ 2 ∣ m := fun h => h2n (h2iff.mpr h)
    have hno : Odd n := by rw [Nat.odd_iff]; omega
    have hmo : Odd m := by rw [Nat.odd_iff]; omega
    have h3iff := three_dvd_iff_of_odd_cross hr.two_le hn hm hno hmo hcross
    by_cases h3n : 3 ∣ n
    · have h3m : 3 ∣ m := h3iff.mp h3n
      have h3ne : n.factorization 3 ≠ m.factorization 3 :=
        hfac_ne 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.ne'⟩)
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3m, hm.ne'⟩)
      exact h2 r n m hr hno hmo h3n h3m h3ne hnm hmn hsupp hcard_n hcard_m hfac_ne hdvd_nm hdvd_mn hcross
    · have h3m : ¬ 3 ∣ m := fun h => h3n (h3iff.mpr h)
      exact h3 r n m hr hno hmo h3n h3m hnm hmn hncop hsupp hcard_n hcard_m hfac_ne hdvd_nm hdvd_mn hcross

end OMA.R_OeisA1157_conjecture_R2_H2_R1

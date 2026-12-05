import OMAReductions.R_oeis_a003016_R3
import Mathlib

/-!
Step `oeis-a003016.R3.H1` of reduction `reductions/oeis-a003016.R3.lean`.

The centered-window test for a binomial entry in the near-edge range. Write
`P = prod_{i<k} 2 (r-i) = 2^k k! (r.choose k)`. Pairing the i-th factor with the
(k-1-i)-th one gives `(2(r-i)) (2(r-(k-1-i))) = M^2 - (k-1-2i)^2` with `M = 2r-k+1`,
so for `2k <= r` and `k^2 < 4r` the product is squeezed:

  (2r-k)^k < P < (2r-k+1)^k,

strictly on both sides, and the squared window `(M^2-(k-1)^2)^k <= P^2` follows from
`|k-1-2i| <= k-1`. Kummer (`Nat.factorization_choose`) identifies the carry counts of
`r.choose k` with the prime-power valuations of t, and `r % p^(t.factorization p) < k`
is the shipped residue lemma of the reduction. Conversely the window plus the carry
counts force `t`: they give `t | r.choose k`, and `(1+1/n)^k (1-k/n) <= 1` at `n = M-1`
(with `n >= 3k`) bounds `r.choose k` by `2t`.
-/

open Finset
open scoped Finset

private theorem prod_two_choose (r k : ℕ) (hk : 0 < k) (hkr : k ≤ r) :
    (Finset.range k).prod (fun i => 2 * (r - i)) = 2 ^ k * k.factorial * r.choose k := by
  have h1 : (Finset.range k).prod (fun i => 2 * (r - i))
      = ((Finset.range k).prod (fun _ => 2)) * ((Finset.range k).prod (fun i => r - i)) := by
    rw [← Finset.prod_mul_distrib]
  rw [h1, Finset.prod_const, Finset.card_range,
    ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
  ring

private lemma mul_le_sq_of_add_eq {a b m : ℕ} (h : a + b = 2 * m) : a * b ≤ m * m := by
  have hz : (a : ℤ) + (b : ℤ) = 2 * (m : ℤ) := by exact_mod_cast h
  have hint : (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
  have hgoal : (a : ℤ) * (b : ℤ) ≤ (m : ℤ) * (m : ℤ) := by nlinarith
  exact_mod_cast hgoal

private lemma mul_lt_sq_of_add_eq {a b m : ℕ} (h : a + b = 2 * m) (hne : a ≠ b) :
    a * b < m * m := by
  have hz : (a : ℤ) + (b : ℤ) = 2 * (m : ℤ) := by exact_mod_cast h
  have hne' : (a : ℤ) ≠ (b : ℤ) := by exact_mod_cast hne
  have hint : (0 : ℤ) < ((a : ℤ) - (b : ℤ)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hne')
  have hgoal : (a : ℤ) * (b : ℤ) < (m : ℤ) * (m : ℤ) := by nlinarith
  exact_mod_cast hgoal

private theorem prod_lt_center_pow (r k : ℕ) (hk : 2 ≤ k) (hkr : k ≤ r) :
    (Finset.range k).prod (fun i => 2 * (r - i)) < (2 * r + 1 - k) ^ k := by
  set m : ℕ := 2 * r + 1 - k with hm
  set S : ℕ := (Finset.range k).prod (fun i => 2 * (r - i)) with hS
  have hSS : S * S =
      ∏ i ∈ Finset.range k, 2 * (r - i) * (2 * (r - (k - 1 - i))) := by
    conv_rhs => rw [Finset.prod_mul_distrib]
    rw [hS, Finset.prod_range_reflect (fun i => 2 * (r - i)) k]
  have key : ∀ i ∈ Finset.range k,
      2 * (r - i) * (2 * (r - (k - 1 - i))) ≤ m * m := by
    intro i hi
    have hi' : i < k := Finset.mem_range.mp hi
    have hadd : 2 * (r - i) + 2 * (r - (k - 1 - i)) = 2 * m := by omega
    exact mul_le_sq_of_add_eq hadd
  have key0 : 2 * (r - 0) * (2 * (r - (k - 1 - 0))) < m * m := by
    have hadd : 2 * (r - 0) + 2 * (r - (k - 1 - 0)) = 2 * m := by omega
    have hne : 2 * (r - 0) ≠ 2 * (r - (k - 1 - 0)) := by omega
    exact mul_lt_sq_of_add_eq hadd hne
  have hprod_lt : (∏ i ∈ Finset.range k,
      2 * (r - i) * (2 * (r - (k - 1 - i)))) < (m * m) ^ k := by
    have hconst : (∏ i ∈ Finset.range k, m * m) = (m * m) ^ k := by
      simp [Finset.prod_const]
    rw [← hconst]
    refine Finset.prod_lt_prod ?_ ?_ ?_
    · intro i hi
      have hi' : i < k := Finset.mem_range.mp hi
      exact Nat.mul_pos (by omega) (by omega)
    · intro i hi
      exact key i hi
    · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      show 2 * (r - 0) * (2 * (r - (k - 1 - 0))) < m * m
      exact key0
  have hsq : S * S < (m * m) ^ k := by
    rw [hSS]
    exact hprod_lt
  have hsq2 : S ^ 2 < (m ^ k) ^ 2 := by
    rw [pow_two]
    exact hsq.trans_eq (by rw [mul_pow, pow_two])
  have hSlt : S < m ^ k := lt_of_pow_lt_pow_left' 2 hsq2
  exact hSlt

private lemma pt (r k i : ℕ) (hi : i < k) (hh : 2 * k ≤ r) (hd : k ^ 2 < 4 * r) :
    (2 * r - k) ^ 2 < (2 * (r - i)) * (2 * (r - (k - 1 - i))) := by
  have hir : i ≤ r := by omega
  have hkir : k - 1 - i ≤ r := by omega
  have hik1 : i ≤ k - 1 := by omega
  have hk1 : 1 ≤ k := by omega
  have hk2r : k ≤ 2 * r := by omega
  have key : (((2 * (r - i)) * (2 * (r - (k - 1 - i))) : ℕ) : ℤ) =
      (2 * (r : ℤ) - (k : ℤ)) ^ 2 + (4 * (r : ℤ) - (k : ℤ) ^ 2 + 4 * (i : ℤ) * ((k : ℤ) - 1 - (i : ℤ))) := by
    push_cast [Nat.cast_sub hir, Nat.cast_sub hkir, Nat.cast_sub hik1, Nat.cast_sub hk1]
    ring
  have key2 : (((2 * r - k) ^ 2 : ℕ) : ℤ) = (2 * (r : ℤ) - (k : ℤ)) ^ 2 := by
    push_cast [Nat.cast_sub hk2r]
    ring
  have hi0 : (0 : ℤ) ≤ (i : ℤ) := by positivity
  have hk1i : (0 : ℤ) ≤ (k : ℤ) - 1 - (i : ℤ) := by
    have : (i : ℤ) ≤ (k : ℤ) - 1 := by exact_mod_cast hik1
    linarith
  have hst : (((2 * r - k) ^ 2 : ℕ) : ℤ) < (((2 * (r - i)) * (2 * (r - (k - 1 - i))) : ℕ) : ℤ) := by
    rw [key2, key]
    have h1 : (0 : ℤ) ≤ 4 * ((i : ℤ) * ((k : ℤ) - 1 - (i : ℤ))) := by
      have := mul_nonneg hi0 hk1i
      linarith
    have h2 : (0 : ℤ) < 4 * (r : ℤ) - (k : ℤ) ^ 2 := by
      have : (k : ℤ) ^ 2 < 4 * (r : ℤ) := by exact_mod_cast hd
      linarith
    linarith
  exact_mod_cast hst

private theorem center_pow_lt_prod (r k : ℕ) (hk : 3 ≤ k) (hhalf : 2 * k ≤ r) (hdec : k ^ 2 < 4 * r) :
    (2 * r - k) ^ k < (Finset.range k).prod (fun i => 2 * (r - i)) := by
  have hreflect : (Finset.range k).prod (fun i => 2 * (r - (k - 1 - i)))
      = (Finset.range k).prod (fun i => 2 * (r - i)) :=
    Finset.prod_range_reflect (fun i => 2 * (r - i)) k
  have hsq : (Finset.range k).prod (fun i => (2 * (r - i)) * (2 * (r - (k - 1 - i))))
      = (Finset.range k).prod (fun i => 2 * (r - i)) * (Finset.range k).prod (fun i => 2 * (r - i)) := by
    rw [Finset.prod_mul_distrib, hreflect]
  have hkpos : 0 < k := by omega
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hkpos⟩
  have hg : ((2 * r - k) ^ 2) ^ k
      < (Finset.range k).prod (fun i => (2 * (r - i)) * (2 * (r - (k - 1 - i)))) := by
    have hconst : (Finset.range k).prod (fun _ => (2 * r - k) ^ 2) = ((2 * r - k) ^ 2) ^ k := by
      rw [Finset.prod_const, Finset.card_range]
    rw [← hconst]
    apply Finset.prod_lt_prod_of_nonempty (f := fun _ => (2 * r - k) ^ 2)
      (fun _ _ => pow_pos (by omega) 2)
    · intro i hi
      rw [Finset.mem_range] at hi
      exact pt r k i hi hhalf hdec
    · exact hne
  have hpow : ((2 * r - k) ^ 2) ^ k = ((2 * r - k) ^ k) ^ 2 :=
    pow_right_comm (2 * r - k) 2 k
  have h2 : ((2 * r - k) ^ k) * ((2 * r - k) ^ k)
      < (Finset.range k).prod (fun i => 2 * (r - i)) * (Finset.range k).prod (fun i => 2 * (r - i)) := by
    rw [← hsq, ← pow_two, ← hpow]
    exact hg
  by_contra hcon
  have hcon' : (Finset.range k).prod (fun i => 2 * (r - i)) ≤ (2 * r - k) ^ k := not_lt.mp hcon
  have hle : (Finset.range k).prod (fun i => 2 * (r - i)) * (Finset.range k).prod (fun i => 2 * (r - i))
      ≤ ((2 * r - k) ^ k) * ((2 * r - k) ^ k) := Nat.mul_le_mul hcon' hcon'
  linarith

private theorem window_le (r k : ℕ) (hk : 0 < k) (hkr : k ≤ r) :
    ((2 * r - k + 1) ^ 2 - (k - 1) ^ 2) ^ k ≤ ((Finset.range k).prod (fun i => 2 * (r - i))) ^ 2 := by
  have hb : (Finset.range k).prod (fun i => 2 * (r - i))
      = (Finset.range k).prod (fun i => 2 * (r - (k - 1 - i))) := by
    have h := Finset.prod_range_reflect (fun i => 2 * (r - i)) k
    simpa using h.symm
  have hsq :
      (Finset.range k).prod (fun i => (2 * (r - i)) * (2 * (r - (k - 1 - i))))
        = ((Finset.range k).prod (fun i => 2 * (r - i))) ^ 2 := by
    rw [Finset.prod_mul_distrib, ← hb, sq]
  have hkey : ∀ i ∈ Finset.range k,
      ((2 * r - k + 1) ^ 2 - (k - 1) ^ 2) ≤ (2 * (r - i)) * (2 * (r - (k - 1 - i))) := by
    intro i hi
    have hi' : i < k := Finset.mem_range.mp hi
    rcases le_or_gt (2 * i) (k - 1) with h2 | h2
    · set g := k - 1 - 2 * i with hg
      have hgle : g ≤ k - 1 := by omega
      have hA : 2 * (r - i) = (2 * r - k + 1) + g := by omega
      have hB : 2 * (r - (k - 1 - i)) = (2 * r - k + 1) - g := by omega
      have hprod : (2 * (r - i)) * (2 * (r - (k - 1 - i)))
          = (2 * r - k + 1) ^ 2 - g ^ 2 := by
        rw [hA, hB, sq_tsub_sq]
      calc ((2 * r - k + 1) ^ 2 - (k - 1) ^ 2)
          ≤ (2 * r - k + 1) ^ 2 - g ^ 2 :=
            tsub_le_tsub_left (pow_le_pow_left' hgle 2) _
        _ = (2 * (r - i)) * (2 * (r - (k - 1 - i))) := hprod.symm
    · set g := 2 * i - (k - 1) with hg
      have hgle : g ≤ k - 1 := by omega
      have hA : 2 * (r - i) = (2 * r - k + 1) - g := by omega
      have hB : 2 * (r - (k - 1 - i)) = (2 * r - k + 1) + g := by omega
      have hprod : (2 * (r - i)) * (2 * (r - (k - 1 - i)))
          = (2 * r - k + 1) ^ 2 - g ^ 2 := by
        rw [hA, hB, mul_comm, sq_tsub_sq]
      calc ((2 * r - k + 1) ^ 2 - (k - 1) ^ 2)
          ≤ (2 * r - k + 1) ^ 2 - g ^ 2 :=
            tsub_le_tsub_left (pow_le_pow_left' hgle 2) _
        _ = (2 * (r - i)) * (2 * (r - (k - 1 - i))) := hprod.symm
  calc ((2 * r - k + 1) ^ 2 - (k - 1) ^ 2) ^ k
      = Finset.prod (Finset.range k) (fun _ => ((2 * r - k + 1) ^ 2 - (k - 1) ^ 2)) := by
        rw [Finset.prod_const, Finset.card_range]
    _ ≤ Finset.prod (Finset.range k)
          (fun i => (2 * (r - i)) * (2 * (r - (k - 1 - i)))) :=
        Finset.prod_le_prod' hkey
    _ = ((Finset.range k).prod (fun i => 2 * (r - i))) ^ 2 := hsq

private theorem pow_le_two_pred (m k : ℕ) (hk : 1 ≤ k) (hm : 3 * k ≤ m - 1) :
    m ^ k ≤ 2 * (m - 1) ^ k + 1 := by
  -- Weierstrass-type inequality: (1+x)^j * (1 - j*x) ≤ 1 for x ≥ 0.
  have hkey : ∀ j : ℕ, ∀ x : ℝ, 0 ≤ x → (1 + x) ^ j * (1 - (j : ℝ) * x) ≤ 1 := by
    intro j
    induction j with
    | zero =>
      intro x hx
      simp
    | succ j ih =>
      intro x hx
      have hx1 : (0 : ℝ) ≤ 1 + x := by linarith
      have hjs : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      have hsq : (0 : ℝ) ≤ ((j : ℝ) + 1) * x ^ 2 := by
        have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
        exact mul_nonneg hj (sq_nonneg x)
      have hstep : (1 + x) * (1 - ((j : ℝ) + 1) * x) ≤ 1 - (j : ℝ) * x := by
        nlinarith [hsq]
      have hmono : (1 + x) ^ j * ((1 + x) * (1 - ((j : ℝ) + 1) * x))
          ≤ (1 + x) ^ j * (1 - (j : ℝ) * x) :=
        mul_le_mul_of_nonneg_left hstep (pow_nonneg hx1 j)
      have hih : (1 + x) ^ j * (1 - (j : ℝ) * x) ≤ 1 := ih x hx
      rw [hjs, pow_succ]
      calc (1 + x) ^ j * (1 + x) * (1 - ((j : ℝ) + 1) * x)
          = (1 + x) ^ j * ((1 + x) * (1 - ((j : ℝ) + 1) * x)) := by ring
        _ ≤ 1 := le_trans hmono hih
  have hm1 : 1 ≤ m := by omega
  have h3m : 3 ≤ m - 1 := by omega
  -- Work with n = (m-1 : ℝ).
  set n : ℝ := ((m - 1 : ℕ) : ℝ) with hn
  have hmcast : (m : ℝ) = n + 1 := by
    have hsub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hm1
    rw [hn]
    linarith
  have hnpos : (0 : ℝ) < n := by
    have h3 : (3 : ℝ) ≤ n := by
      rw [hn]
      exact_mod_cast h3m
    linarith
  have h3k : (3 : ℝ) * (k : ℝ) ≤ n := by
    rw [hn]
    have h : ((3 * k : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hm
    push_cast at h
    exact h
  -- Main real inequality: (n+1)^k ≤ 2 n^k.
  have hmain : (n + 1) ^ k ≤ 2 * n ^ k := by
    have hx : (0 : ℝ) ≤ n⁻¹ := inv_nonneg.mpr hnpos.le
    have hP : (1 + n⁻¹) ^ k * (1 - (k : ℝ) * n⁻¹) ≤ 1 := hkey k _ hx
    have hkinv : (k : ℝ) * n⁻¹ ≤ 1 / 3 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hnpos]
      linarith
    have h1 : (2 : ℝ) / 3 ≤ 1 - (k : ℝ) * n⁻¹ := by linarith
    have hy : (0 : ℝ) ≤ 1 + n⁻¹ := by
      have := inv_nonneg.mpr hnpos.le
      linarith
    have h3 : (1 + n⁻¹) ^ k * (2 / 3) ≤ 1 := by
      calc (1 + n⁻¹) ^ k * (2 / 3)
          ≤ (1 + n⁻¹) ^ k * (1 - (k : ℝ) * n⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg hy k)
        _ ≤ 1 := hP
    have h2 : (1 + n⁻¹) ^ k ≤ 2 := by linarith
    have hcalc : (1 + n⁻¹) * n = n + 1 := by
      have hnne : n ≠ 0 := ne_of_gt hnpos
      field_simp
    have hpn : (n + 1) ^ k = (1 + n⁻¹) ^ k * n ^ k := by
      rw [← hcalc, mul_pow]
    calc (n + 1) ^ k = (1 + n⁻¹) ^ k * n ^ k := hpn
      _ ≤ 2 * n ^ k := mul_le_mul_of_nonneg_right h2 (pow_nonneg hnpos.le k)
  have hreal : ((m : ℝ)) ^ k ≤ 2 * n ^ k := by
    rw [hmcast]
    exact hmain
  -- Transfer back to ℕ.
  have hfin : ((m ^ k : ℕ) : ℝ) ≤ ((2 * (m - 1) ^ k + 1 : ℕ) : ℝ) := by
    have hR : ((2 * (m - 1) ^ k + 1 : ℕ) : ℝ) = 2 * n ^ k + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ← hn]
      norm_num
    rw [Nat.cast_pow, hR]
    linarith
  exact_mod_cast hfin

theorem OMA.solution : OMA.R_oeis_a003016_R3.H1 := by
  intro r k t hk hh hdec ht
  have hkr : k ≤ r := by omega
  have hkpos : 0 < k := by omega
  constructor
  · intro hval
    rw [← hval]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hlt := center_pow_lt_prod r k hk hh hdec
      rw [prod_two_choose r k hkpos hkr] at hlt
      omega
    · have hlt := prod_lt_center_pow r k (by omega) hkr
      rw [prod_two_choose r k hkpos hkr] at hlt
      rw [show 2 * r + 1 - k = 2 * r - k + 1 by omega] at hlt
      have hA : 0 < 2 ^ k * k.factorial * r.choose k := by
        have hc := Nat.choose_pos hkr
        positivity
      omega
    · have hle := window_le r k hkpos hkr
      rw [prod_two_choose r k hkpos hkr] at hle
      exact hle
    · intro p hp
      obtain ⟨hpprime, -⟩ := Nat.mem_primeFactors.mp hp
      refine ⟨OMA.R_oeis_a003016_R3.choose_mod_primePower_lt hpprime hkpos hkr, ?_⟩
      rw [Nat.factorization_choose hpprime hkr (Nat.lt_add_one (Nat.log p r))]
  · rintro ⟨h1, -, -, hp⟩
    have hCpos : 0 < r.choose k := Nat.choose_pos hkr
    have hC0 : r.choose k ≠ 0 := hCpos.ne'
    have hdvd : t ∣ r.choose k := by
      have ht0 : t ≠ 0 := by omega
      rw [← Nat.factorization_le_iff_dvd ht0 hC0, Finsupp.le_def]
      intro p
      by_cases hmem : p ∈ t.primeFactors
      · have hpprime := Nat.prime_of_mem_primeFactors hmem
        rw [Nat.factorization_choose hpprime hkr (Nat.lt_add_one (Nat.log p r))]
        exact (hp p hmem).2
      · have hz : t.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hmem
        rw [hz]
        exact Nat.zero_le _
    have hdpm : (2*r-k+1)^k ≤ 2 * (2*r-k)^k + 1 := by
      have h := pow_le_two_pred (2*r-k+1) k (by omega) (by omega : 3 * k ≤ (2*r-k+1) - 1)
      rwa [show 2*r-k+1-1 = 2*r-k by omega] at h
    have hP2 := prod_lt_center_pow r k (by omega) hkr
    rw [prod_two_choose r k hkpos hkr] at hP2
    rw [show 2*r+1-k = 2*r-k+1 by omega] at hP2
    have hB : (2*r-k)^k ≤ 2^k * k.factorial * t - 1 := h1
    have hmain : r.choose k < 2 * t := by
      have hchain : (2^k * k.factorial) * r.choose k < 2 * ((2^k * k.factorial) * t) := by
        have step : 2 * (2*r-k)^k + 1 ≤ 2 * (2^k * k.factorial * t - 1) + 1 := by
          have hmul := Nat.mul_le_mul_left 2 hB
          omega
        have hA2 : 2 * (2^k * k.factorial * t - 1) + 1 = 2 * (2^k * k.factorial * t) - 1 := by
          have hA1 : 1 ≤ 2^k * k.factorial * t := by
            have hA0 : 0 < 2^k * k.factorial * t := by positivity
            omega
          omega
        omega
      have hfac : (0:ℕ) < 2^k * k.factorial := by positivity
      have hfin : (2^k * k.factorial) * r.choose k < (2^k * k.factorial) * (2 * t) := by
        calc (2^k * k.factorial) * r.choose k < 2 * ((2^k * k.factorial) * t) := hchain
          _ = (2^k * k.factorial) * (2 * t) := by ring
      exact (Nat.mul_lt_mul_left hfac).mp hfin
    obtain ⟨m, hmul⟩ := hdvd
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hmul
      exact hC0 hmul
    have hm1 : m = 1 := by
      have ht0 : 0 < t := by omega
      have hmlt : m < 2 := by
        rw [hmul] at hmain
        exact (Nat.mul_lt_mul_left ht0).mp (by omega)
      omega
    rw [hmul, hm1, mul_one]

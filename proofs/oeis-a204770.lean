import OMAStatements.S_oeis_a204770

/-!
# Proof of OEIS A204770: zero terms have natural density 1

We factor the defining polynomial product into Euler's pentagonal product
`∏ (1 - X^k)` and Gauss's triangular product `∏ (1 + X^(3k))(1 - X^(6k))`.
Using Mathlib's `PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq` for the
pentagonal factor and a finite `q`-binomial identity for the triangular factor,
every `n` with `a n ≠ 0` satisfies `24 * n + 10 = x^2 + y^2` for some `x, y : ℕ`.
By `Nat.eq_sq_add_sq_iff`, whenever a prime `p ≡ 3 (mod 4)` exactly divides
`24 * n + 10`, we have `a n = 0`. Finally, an elementary real Euler-product
comparison of `ζ(s)` and `L(s, χ₄)` as `s → 1⁺` shows `∑_{p ≡ 3 (4)} 1/p = ∞`,
so sieving by finitely many primes `p ≡ 3 (mod 4)` (`p ≥ 5`) via CRT forces the
density of nonzero terms to `0`, hence the density of zero terms to `1`.
-/

namespace OMA.OeisA204770Proof

open OMA.S_oeis_a204770 Polynomial

/-! ### Section 1: Euler pentagonal factor -/

private lemma ps_coeff_mul_one_sub_X_pow {r d : ℕ} (h : r < d) (f : PowerSeries ℤ) :
    PowerSeries.coeff r (f * (1 - PowerSeries.X ^ d)) = PowerSeries.coeff r f := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', if_neg (not_le.mpr h), sub_zero]

private lemma ps_coeff_mul_prod_one_sub {r : ℕ} (t : Finset ℕ)
    (ht : ∀ k ∈ t, r < k + 1) (f : PowerSeries ℤ) :
    PowerSeries.coeff r (f * ∏ k ∈ t, (1 - PowerSeries.X ^ (k + 1))) = PowerSeries.coeff r f := by
  induction t using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc, ih (fun k hk => ht k (Finset.mem_insert_of_mem hk))]
    exact ps_coeff_mul_one_sub_X_pow (ht a (Finset.mem_insert_self a t)) f

private lemma coeff_prod_one_sub_eq_pentagonal (n r : ℕ) (hr : r ≤ n) :
    (∏ k ∈ Finset.Icc 1 n, (1 - X ^ k : ℤ[X])).coeff r =
      PowerSeries.coeff r (PowerSeries.pentagonalSeries ℤ) := by
  have hev := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ r
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨s₀, hs₀⟩
  let s : Finset ℕ := s₀ ∪ Finset.range n
  have hs_sub : Finset.range n ⊆ s := Finset.subset_union_right
  have hs_eq : PowerSeries.coeff r (∏ k ∈ s, (1 - PowerSeries.X ^ (k + 1) : PowerSeries ℤ)) =
      PowerSeries.coeff r (PowerSeries.pentagonalSeries ℤ) :=
    hs₀ s Finset.subset_union_left
  rw [← hs_eq]
  have hsplit : s = Finset.range n ∪ (s \ Finset.range n) := (Finset.union_sdiff_of_subset hs_sub).symm
  have hdisj : Disjoint (Finset.range n) (s \ Finset.range n) := Finset.disjoint_sdiff
  rw [hsplit, Finset.prod_union hdisj]
  rw [ps_coeff_mul_prod_one_sub (s \ Finset.range n) (fun k hk => by
    have hk' := (Finset.mem_sdiff.mp hk).2
    rw [Finset.mem_range] at hk'
    omega)]
  rw [← Polynomial.coeff_coe]
  congr 1
  change Polynomial.coeToPowerSeries.ringHom (∏ k ∈ Finset.Icc 1 n, (1 - X ^ k : ℤ[X])) = _
  rw [map_prod]
  refine Finset.prod_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1]
    simp

private lemma pentagonal_sq {r : ℕ} (hr : r ∈ Set.range pentagonal) :
    ∃ x : ℕ, 24 * r + 1 = x ^ 2 := by
  rcases hr with ⟨j, rfl⟩
  have hnonneg : 0 ≤ j * (3 * j - 1) := by
    by_cases hj : j ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos hj (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have heven : 2 ∣ j * (3 * j - 1) := by
    rcases Int.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (3 * (t + t) - 1), by ring⟩
    · exact ⟨(2 * t + 1) * (3 * t + 1), by ring⟩
  have h2r : 2 * ((pentagonal j : ℕ) : ℤ) = j * (3 * j - 1) := by
    rw [pentagonal_def]
    have hdiv_nonneg : 0 ≤ j * (3 * j - 1) / 2 := Int.ediv_nonneg hnonneg (by norm_num)
    rw [Int.toNat_of_nonneg hdiv_nonneg, Int.mul_ediv_cancel' heven]
  refine ⟨(6 * j - 1).natAbs, ?_⟩
  zify
  rw [sq_abs]
  linear_combination 12 * h2r

/-! ### Section 2: Gauss triangular factor via finite q-binomial identity -/

private noncomputable def qBinom : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom n (k + 1) + X ^ (n - k) * qBinom n k

private lemma qBinom_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → qBinom n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => (Nat.not_lt_zero _ h).elim
  | n + 1, k + 1, h => by
    simp only [qBinom, qBinom_eq_zero_of_lt (by omega : n < k + 1),
      qBinom_eq_zero_of_lt (by omega : n < k), mul_zero, add_zero]

private lemma qBinom_self : ∀ n : ℕ, qBinom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [qBinom, qBinom_eq_zero_of_lt (Nat.lt_succ_self n), qBinom_self n]

private lemma qBinom_prod : ∀ {n k : ℕ}, k ≤ n →
    qBinom n k * ∏ j ∈ Finset.Icc 1 k, (1 - X ^ j : ℤ[X]) =
      ∏ j ∈ Finset.Icc 1 k, (1 - X ^ (n - k + j) : ℤ[X])
  | n, 0, _ => by simp [qBinom]
  | 0, k + 1, h => (Nat.not_succ_le_zero k h).elim
  | n + 1, k + 1, hk => by
    by_cases hkn : k = n
    · subst hkn
      simp [qBinom_self]
    · have hk1 : k + 1 ≤ n := by omega
      have hkle : k ≤ n := by omega
      rw [qBinom, add_mul]
      have h1 : qBinom n (k + 1) * ∏ j ∈ Finset.Icc 1 (k + 1), (1 - X ^ j : ℤ[X]) =
          ∏ j ∈ Finset.Icc 1 (k + 1), (1 - X ^ (n - (k + 1) + j) : ℤ[X]) :=
        qBinom_prod hk1
      have h2_split :
          ∏ j ∈ Finset.Icc 1 (k + 1), (1 - X ^ j : ℤ[X]) =
            (∏ j ∈ Finset.Icc 1 k, (1 - X ^ j : ℤ[X])) * (1 - X ^ (k + 1)) := by
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.prod_insert (by simp), mul_comm]
      have h2 :
          X ^ (n - k) * qBinom n k * ∏ j ∈ Finset.Icc 1 (k + 1), (1 - X ^ j : ℤ[X]) =
            X ^ (n - k) * (1 - X ^ (k + 1)) *
              ∏ j ∈ Finset.Icc 1 k, (1 - X ^ (n - k + j) : ℤ[X]) := by
        rw [h2_split]
        calc
          X ^ (n - k) * qBinom n k *
              ((∏ j ∈ Finset.Icc 1 k, (1 - X ^ j : ℤ[X])) * (1 - X ^ (k + 1)))
              = X ^ (n - k) * (1 - X ^ (k + 1)) *
                  (qBinom n k * ∏ j ∈ Finset.Icc 1 k, (1 - X ^ j : ℤ[X])) := by ring
          _ = X ^ (n - k) * (1 - X ^ (k + 1)) *
                ∏ j ∈ Finset.Icc 1 k, (1 - X ^ (n - k + j) : ℤ[X]) := by
              rw [qBinom_prod hkle]
      have h1_split :
          ∏ j ∈ Finset.Icc 1 (k + 1), (1 - X ^ (n - (k + 1) + j) : ℤ[X]) =
            (1 - X ^ (n - k)) * ∏ j ∈ Finset.Icc 1 k, (1 - X ^ (n - k + j) : ℤ[X]) := by
        rw [show Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.prod_insert (by simp)]
        rw [show n - (k + 1) + 1 = n - k by omega]
        congr 1
        refine Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [show n - (k + 1) + j = n - k + (j - 1) by omega]
      have hrhs_split :
          ∏ j ∈ Finset.Icc 1 (k + 1), (1 - X ^ (n + 1 - (k + 1) + j) : ℤ[X]) =
            (1 - X ^ (n + 1)) * ∏ j ∈ Finset.Icc 1 k, (1 - X ^ (n - k + j) : ℤ[X]) := by
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.prod_insert (by simp)]
        rw [show n + 1 - (k + 1) + (k + 1) = n + 1 by omega]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [show n + 1 - (k + 1) + j = n - k + j by omega]
      rw [h1, h2, h1_split, hrhs_split]
      have hpow : (X : ℤ[X]) ^ (n - k) * X ^ (k + 1) = X ^ (n + 1) := by
        rw [← pow_add, show n - k + (k + 1) = n + 1 by omega]
      linear_combination -(∏ j ∈ Finset.Icc 1 k, (1 - X ^ (n - k + j) : ℤ[X])) * hpow

private lemma prod_one_sub_ne_zero (m : ℕ) :
    (∏ j ∈ Finset.Icc 1 m, (1 - X ^ j : ℤ[X])) ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : ℤ[X] => p.eval 0) h
  rw [Polynomial.eval_zero, Polynomial.eval_prod] at h0
  have h1 : ∏ j ∈ Finset.Icc 1 m, (1 - X ^ j : ℤ[X]).eval 0 = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    simp [zero_pow (by omega : j ≠ 0)]
  rw [h1] at h0
  omega

private lemma prod_Icc_shift (a b : ℕ) :
    (∏ j ∈ Finset.Icc 1 a, (1 - X ^ j : ℤ[X])) *
      (∏ j ∈ Finset.Icc 1 b, (1 - X ^ (a + j) : ℤ[X])) =
      ∏ j ∈ Finset.Icc 1 (a + b), (1 - X ^ j : ℤ[X]) := by
  have h2 :
      ∏ j ∈ Finset.Icc 1 b, (1 - X ^ (a + j) : ℤ[X]) =
        ∏ j ∈ Finset.Icc (a + 1) (a + b), (1 - X ^ j : ℤ[X]) := by
    refine Finset.prod_bij (fun j _ => a + j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ heq; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [h2, ← Finset.prod_union]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2
    omega

private lemma qBinom_symm {n k : ℕ} (hk : k ≤ n) : qBinom n (n - k) = qBinom n k := by
  let P₁ : ℤ[X] := ∏ j ∈ Finset.Icc 1 k, (1 - X ^ j : ℤ[X])
  let P₂ : ℤ[X] := ∏ j ∈ Finset.Icc 1 (n - k), (1 - X ^ j : ℤ[X])
  have hne : P₁ * P₂ ≠ 0 := mul_ne_zero (prod_one_sub_ne_zero k) (prod_one_sub_ne_zero (n - k))
  apply mul_right_cancel₀ hne
  have hL : qBinom n (n - k) * (P₁ * P₂) = ∏ j ∈ Finset.Icc 1 n, (1 - X ^ j : ℤ[X]) := by
    calc
      qBinom n (n - k) * (P₁ * P₂) = P₁ * (qBinom n (n - k) * P₂) := by ring
      _ = P₁ * ∏ j ∈ Finset.Icc 1 (n - k), (1 - X ^ (n - (n - k) + j) : ℤ[X]) := by
            rw [qBinom_prod (Nat.sub_le n k)]
      _ = P₁ * ∏ j ∈ Finset.Icc 1 (n - k), (1 - X ^ (k + j) : ℤ[X]) := by
            rw [Nat.sub_sub_self hk]
      _ = ∏ j ∈ Finset.Icc 1 (k + (n - k)), (1 - X ^ j : ℤ[X]) := prod_Icc_shift k (n - k)
      _ = ∏ j ∈ Finset.Icc 1 n, (1 - X ^ j : ℤ[X]) := by rw [Nat.add_sub_of_le hk]
  have hR : qBinom n k * (P₁ * P₂) = ∏ j ∈ Finset.Icc 1 n, (1 - X ^ j : ℤ[X]) := by
    calc
      qBinom n k * (P₁ * P₂) = P₂ * (qBinom n k * P₁) := by ring
      _ = P₂ * ∏ j ∈ Finset.Icc 1 k, (1 - X ^ (n - k + j) : ℤ[X]) := by rw [qBinom_prod hk]
      _ = ∏ j ∈ Finset.Icc 1 ((n - k) + k), (1 - X ^ j : ℤ[X]) := prod_Icc_shift (n - k) k
      _ = ∏ j ∈ Finset.Icc 1 n, (1 - X ^ j : ℤ[X]) := by rw [Nat.sub_add_cancel hk]
  rw [hL, hR]

private lemma qBinom_expansion_homog (n : ℕ) (a b : ℤ[X]) :
    ∏ j ∈ Finset.range n, (a + b * X ^ j) =
      ∑ k ∈ Finset.range (n + 1), qBinom n k * X ^ (k * (k - 1) / 2) * a ^ (n - k) * b ^ k := by
  induction n with
  | zero => simp [qBinom]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, mul_comm _ (a + b * X ^ n), add_mul,
      Finset.mul_sum, Finset.mul_sum]
    have hsplit_lhs :
        ∑ k ∈ Finset.range (n + 1),
          a * (qBinom n k * X ^ (k * (k - 1) / 2) * a ^ (n - k) * b ^ k) =
          a ^ (n + 1) +
            ∑ k ∈ Finset.range n,
              qBinom n (k + 1) * X ^ ((k + 1) * k / 2) * a ^ (n - k) * b ^ (k + 1) := by
      rw [Finset.sum_range_succ']
      simp only [qBinom, Nat.zero_mul, Nat.zero_div, pow_zero, Nat.sub_zero, one_mul, mul_one,
        add_comm]
      congr 1
      · rw [pow_succ']
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hsub : n - (k + 1) + 1 = n - k := by omega
        calc
          a * (qBinom n (k + 1) * X ^ ((k + 1) * (k + 1 - 1) / 2) * a ^ (n - (k + 1)) *
                b ^ (k + 1))
              = qBinom n (k + 1) * X ^ ((k + 1) * k / 2) * (a ^ (n - (k + 1)) * a) * b ^ (k + 1) := by
                simp only [Nat.add_sub_cancel]; ring
          _ = qBinom n (k + 1) * X ^ ((k + 1) * k / 2) * a ^ (n - k) * b ^ (k + 1) := by
                rw [← pow_succ, hsub]
    have hsplit_rhs :
        ∑ k ∈ Finset.range (n + 1),
          b * X ^ n * (qBinom n k * X ^ (k * (k - 1) / 2) * a ^ (n - k) * b ^ k) =
          (∑ k ∈ Finset.range n,
              X ^ (n - k) * qBinom n k * X ^ ((k + 1) * k / 2) * a ^ (n - k) * b ^ (k + 1)) +
            X ^ ((n + 1) * n / 2) * b ^ (n + 1) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hexp : n + k * (k - 1) / 2 = (n - k) + (k + 1) * k / 2 := by
          have hk_even : 2 ∣ k * (k - 1) := by
            rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (t + t - 1), by ring⟩
            · exact ⟨(2 * t + 1) * t, by simp; ring⟩
          have hk1_even : 2 ∣ (k + 1) * k := by
            rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨(t + t + 1) * t, by ring⟩
            · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
          have h2 : 2 * (n + k * (k - 1) / 2) = 2 * ((n - k) + (k + 1) * k / 2) := by
            rw [mul_add, mul_add, Nat.mul_div_cancel' hk_even, Nat.mul_div_cancel' hk1_even]
            cases k with
            | zero => simp
            | succ m =>
              simp only [Nat.add_sub_cancel]
              zify [show m + 1 ≤ n by omega]
              ring
          omega
        calc
          b * X ^ n * (qBinom n k * X ^ (k * (k - 1) / 2) * a ^ (n - k) * b ^ k)
              = qBinom n k * (X ^ n * X ^ (k * (k - 1) / 2)) * a ^ (n - k) * (b ^ k * b) := by ring
          _ = qBinom n k * X ^ (n + k * (k - 1) / 2) * a ^ (n - k) * b ^ (k + 1) := by
                rw [← pow_add, ← pow_succ]
          _ = qBinom n k * (X ^ (n - k) * X ^ ((k + 1) * k / 2)) * a ^ (n - k) * b ^ (k + 1) := by
                rw [hexp, pow_add]
          _ = X ^ (n - k) * qBinom n k * X ^ ((k + 1) * k / 2) * a ^ (n - k) * b ^ (k + 1) := by ring
      · rw [qBinom_self, Nat.sub_self, pow_zero, one_mul, mul_one]
        have hexp : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
          have hn_even : 2 ∣ n * (n - 1) := by
            rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (t + t - 1), by ring⟩
            · exact ⟨(2 * t + 1) * t, by simp; ring⟩
          have hn1_even : 2 ∣ (n + 1) * n := by
            rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨(t + t + 1) * t, by ring⟩
            · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
          have h2 : 2 * (n + n * (n - 1) / 2) = 2 * ((n + 1) * n / 2) := by
            rw [mul_add, Nat.mul_div_cancel' hn_even, Nat.mul_div_cancel' hn1_even]
            cases n with
            | zero => simp
            | succ m => simp only [Nat.add_sub_cancel]; ring
          omega
        calc
          b * X ^ n * (X ^ (n * (n - 1) / 2) * b ^ n)
              = (X ^ n * X ^ (n * (n - 1) / 2)) * (b ^ n * b) := by ring
          _ = X ^ ((n + 1) * n / 2) * b ^ (n + 1) := by rw [← pow_add, hexp, ← pow_succ]
    rw [hsplit_lhs, hsplit_rhs]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [qBinom, Nat.zero_mul, Nat.zero_div, pow_zero, Nat.sub_zero, one_mul, mul_one,
      Nat.sub_self, qBinom_self, Nat.add_sub_cancel, qBinom_eq_zero_of_lt (Nat.lt_succ_self n),
      zero_add]
    have hmid :
        (∑ k ∈ Finset.range n,
            qBinom n (k + 1) * X ^ ((k + 1) * k / 2) * a ^ (n - k) * b ^ (k + 1)) +
          (∑ k ∈ Finset.range n,
            X ^ (n - k) * qBinom n k * X ^ ((k + 1) * k / 2) * a ^ (n - k) * b ^ (k + 1)) =
          ∑ k ∈ Finset.range n,
            (qBinom n (k + 1) + X ^ (n - k) * qBinom n k) *
              X ^ ((k + 1) * k / 2) * a ^ (n - k) * b ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hmid' :
        ∑ k ∈ Finset.range n,
            (qBinom n (k + 1) + X ^ (n - k) * qBinom n k) *
              X ^ ((k + 1) * k / 2) * a ^ (n - k) * b ^ (k + 1) =
          ∑ k ∈ Finset.range n,
            (qBinom n (k + 1) + X ^ (n - k) * qBinom n k) *
              X ^ ((k + 1) * k / 2) * a ^ (n + 1 - (k + 1)) * b ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ => by rw [Nat.succ_sub_succ_eq_sub]
    linear_combination hmid + hmid'

private def triShift (N k : ℕ) : ℕ :=
  if N ≤ k then (k - N) * (k - N + 1) / 2 else (N - k) * (N - k - 1) / 2

private lemma triShift_is_tri (N k : ℕ) : ∃ m : ℕ, triShift N k = m * (m + 1) / 2 := by
  unfold triShift
  split_ifs with h
  · exact ⟨k - N, rfl⟩
  · refine ⟨N - k - 1, ?_⟩
    rw [show N - k - 1 + 1 = N - k by omega, mul_comm]

private lemma triShift_add_min_ge {N k : ℕ} (hk : k ≤ 2 * N) :
    N ≤ triShift N k + (min k (2 * N - k) + 1) := by
  unfold triShift
  split_ifs with h
  · have hmin : min k (2 * N - k) = 2 * N - k := min_eq_right (by omega)
    rw [hmin]
    set d := k - N
    have hd : d ≤ (d * (d + 1)) / 2 + 1 := by
      cases d with
      | zero => omega
      | succ m =>
        have hle : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by nlinarith
        omega
    omega
  · have hmin : min k (2 * N - k) = k := min_eq_left (by omega)
    rw [hmin]
    set d := N - k
    have hd1 : 1 ≤ d := by omega
    have hd : d ≤ (d * (d - 1)) / 2 + 1 := by
      rcases d with _ | _ | m
      · omega
      · omega
      · have hle : 2 * (m + 1) ≤ (m + 1 + 1) * (m + 1 + 1 - 1) := by
          simp only [Nat.add_sub_cancel]
          nlinarith
        omega
    omega

private lemma coeff_mul_one_sub_X_pow_poly {r d : ℕ} (h : r < d) (p : ℤ[X]) :
    (p * (1 - X ^ d : ℤ[X])).coeff r = p.coeff r := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow',
    if_neg (not_le.mpr h), sub_zero]

private lemma coeff_mul_prod_one_sub_poly {r : ℕ} (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ j ∈ s, r < f j) (p : ℤ[X]) :
    (p * ∏ j ∈ s, (1 - X ^ (f j) : ℤ[X])).coeff r = p.coeff r := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc, ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))]
    exact coeff_mul_one_sub_X_pow_poly (hs a (Finset.mem_insert_self a s)) p

set_option maxHeartbeats 800000 in
private lemma gauss_triangular_coeff (n t : ℕ) (ht : t ≤ n) :
    (∏ j ∈ Finset.Icc 1 n, ((1 + X ^ j) * (1 - X ^ (2 * j)) : ℤ[X])).coeff t ≠ 0 →
      ∃ m : ℕ, t = m * (m + 1) / 2 := by
  intro hne
  let N := n + 1
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le n)
  have hltN : t < N := by omega
  have hexp_hom := qBinom_expansion_homog (2 * N) (X ^ (N - 1)) 1
  -- Evaluate LHS of hexp_hom
  have hLHS :
      ∏ j ∈ Finset.range (2 * N), ((X ^ (N - 1) : ℤ[X]) + 1 * X ^ j) =
        X ^ (3 * N * (N - 1) / 2) *
          (2 * (∏ j ∈ Finset.Icc 1 (N - 1), (1 + X ^ j : ℤ[X])) *
            (∏ j ∈ Finset.Icc 1 N, (1 + X ^ j : ℤ[X]))) := by
    have hsplit :
        Finset.range (2 * N) = Finset.range N ∪ (Finset.range N).image (fun j => N + j) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hj
        by_cases h : j < N
        · exact Or.inl h
        · exact Or.inr ⟨j - N, by omega, by omega⟩
      · rintro (h | ⟨i, hi, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range N) ((Finset.range N).image (fun j => N + j)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_image] at hj1 hj2
      rcases hj2 with ⟨i, _, rfl⟩
      omega
    rw [hsplit, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => by omega)]
    have hpart1 :
        ∏ j ∈ Finset.range N, ((X ^ (N - 1) : ℤ[X]) + 1 * X ^ j) =
          X ^ (N * (N - 1) / 2) * (2 * ∏ j ∈ Finset.Icc 1 (N - 1), (1 + X ^ j : ℤ[X])) := by
      have hfactor :
          ∏ j ∈ Finset.range N, ((X ^ (N - 1) : ℤ[X]) + 1 * X ^ j) =
            ∏ j ∈ Finset.range N, (X ^ j * (1 + X ^ (N - 1 - j))) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [one_mul, mul_add, mul_one, ← pow_add, show j + (N - 1 - j) = N - 1 by omega, add_comm]
      rw [hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
      congr 1
      have hsplit0 : Finset.range N = insert (N - 1) (Finset.range (N - 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hsplit0, Finset.prod_insert (by simp)]
      rw [Nat.sub_self, pow_zero]
      have htwo : (1 + 1 : ℤ[X]) = 2 := by norm_num
      rw [htwo]
      congr 1
      refine Finset.prod_bij (fun j _ => N - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨N - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hpart2 :
        ∏ j ∈ Finset.range N, ((X ^ (N - 1) : ℤ[X]) + 1 * X ^ (N + j)) =
          X ^ (N * (N - 1)) * ∏ j ∈ Finset.Icc 1 N, (1 + X ^ j : ℤ[X]) := by
      have hfactor :
          ∏ j ∈ Finset.range N, ((X ^ (N - 1) : ℤ[X]) + 1 * X ^ (N + j)) =
            ∏ j ∈ Finset.range N, (X ^ (N - 1) * (1 + X ^ (j + 1))) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [one_mul, mul_add, mul_one, ← pow_add, show (N - 1) + (j + 1) = N + j by omega]
      rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul,
        mul_comm (N - 1) N]
      congr 1
      refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ heq; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hpart1, hpart2]
    have hexp : N * (N - 1) / 2 + N * (N - 1) = 3 * N * (N - 1) / 2 := by
      have hev : 2 ∣ N * (N - 1) := by
        rcases Nat.even_or_odd N with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact ⟨u * (u + u - 1), by rw [hu]; ring⟩
        · exact ⟨(2 * u + 1) * u, by rw [hu]; simp; ring⟩
      have h3ev : 2 ∣ 3 * N * (N - 1) := by
        rcases hev with ⟨m, hm⟩
        exact ⟨3 * m, by rw [mul_assoc, hm]; ring⟩
      have h2 : 2 * (N * (N - 1) / 2 + N * (N - 1)) = 2 * (3 * N * (N - 1) / 2) := by
        rw [mul_add, Nat.mul_div_cancel' hev, Nat.mul_div_cancel' h3ev]
        ring
      omega
    calc
      X ^ (N * (N - 1) / 2) * (2 * ∏ j ∈ Finset.Icc 1 (N - 1), (1 + X ^ j : ℤ[X])) *
          (X ^ (N * (N - 1)) * ∏ j ∈ Finset.Icc 1 N, (1 + X ^ j : ℤ[X]))
          = (X ^ (N * (N - 1) / 2) * X ^ (N * (N - 1))) *
              (2 * (∏ j ∈ Finset.Icc 1 (N - 1), (1 + X ^ j : ℤ[X])) *
                (∏ j ∈ Finset.Icc 1 N, (1 + X ^ j : ℤ[X]))) := by ring
      _ = X ^ (3 * N * (N - 1) / 2) *
            (2 * (∏ j ∈ Finset.Icc 1 (N - 1), (1 + X ^ j : ℤ[X])) *
              (∏ j ∈ Finset.Icc 1 N, (1 + X ^ j : ℤ[X]))) := by rw [← pow_add, hexp]
  -- Evaluate RHS of hexp_hom
  have hRHS :
      ∑ k ∈ Finset.range (2 * N + 1),
          qBinom (2 * N) k * X ^ (k * (k - 1) / 2) * (X ^ (N - 1)) ^ (2 * N - k) * 1 ^ k =
        X ^ (3 * N * (N - 1) / 2) *
          ∑ k ∈ Finset.range (2 * N + 1), qBinom (2 * N) k * X ^ (triShift N k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [one_pow, mul_one, ← pow_mul, mul_assoc (qBinom (2 * N) k), ← pow_add]
    have hexp :
        k * (k - 1) / 2 + (N - 1) * (2 * N - k) = 3 * N * (N - 1) / 2 + triShift N k := by
      have hk_ev : 2 ∣ k * (k - 1) := by
        rcases Nat.even_or_odd k with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · exact ⟨u * (u + u - 1), by ring⟩
        · exact ⟨(2 * u + 1) * u, by simp; ring⟩
      have hN_ev : 2 ∣ 3 * N * (N - 1) := by
        rcases Nat.even_or_odd N with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact ⟨3 * u * (u + u - 1), by rw [hu]; ring⟩
        · exact ⟨3 * (2 * u + 1) * u, by rw [hu]; simp; ring⟩
      have htri_ev : 2 ∣ (if N ≤ k then (k - N) * (k - N + 1) else (N - k) * (N - k - 1)) := by
        split_ifs with h
        · rcases Nat.even_or_odd (k - N) with ⟨u, hu⟩ | ⟨u, hu⟩
          · exact ⟨u * (k - N + 1), by rw [hu]; ring⟩
          · exact ⟨(k - N) * (u + 1), by rw [hu]; ring⟩
        · rcases Nat.even_or_odd (N - k) with ⟨u, hu⟩ | ⟨u, hu⟩
          · exact ⟨u * (N - k - 1), by rw [hu]; ring⟩
          · exact ⟨(N - k) * u, by rw [hu]; simp; ring⟩
      have h2 :
          2 * (k * (k - 1) / 2 + (N - 1) * (2 * N - k)) =
            2 * (3 * N * (N - 1) / 2 + triShift N k) := by
        rw [mul_add 2 (k * (k - 1) / 2), mul_add 2 (3 * N * (N - 1) / 2),
          Nat.mul_div_cancel' hk_ev, Nat.mul_div_cancel' hN_ev]
        unfold triShift
        split_ifs with h
        · have hev : 2 ∣ (k - N) * (k - N + 1) := by simpa [h] using htri_ev
          rw [Nat.mul_div_cancel' hev]
          have h1 : 1 ≤ k := by omega
          zify [h1, hN, h, show k ≤ 2 * N by omega]
          ring
        · have hev : 2 ∣ (N - k) * (N - k - 1) := by simpa [h] using htri_ev
          rw [Nat.mul_div_cancel' hev]
          cases k with
          | zero =>
            simp only [Nat.zero_mul, Nat.sub_zero, zero_add]
            zify [hN]
            ring
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have h1 : 1 ≤ N - (m + 1) := by omega
            zify [hN, h1, show m + 1 ≤ N by omega, show m + 1 ≤ 2 * N by omega]
            ring
      omega
    rw [hexp, pow_add]
    ring
  rw [hLHS, hRHS] at hexp_hom
  have hXne : (X : ℤ[X]) ^ (3 * N * (N - 1) / 2) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hid := mul_left_cancel₀ hXne hexp_hom
  -- Multiply both sides by ∏_{j=1}^N (1 - X^j)
  have hid_mul := congrArg (· * ∏ j ∈ Finset.Icc 1 N, (1 - X ^ j : ℤ[X])) hid
  have hL_coeff :
      (2 * (∏ j ∈ Finset.Icc 1 (N - 1), (1 + X ^ j : ℤ[X])) *
        (∏ j ∈ Finset.Icc 1 N, (1 + X ^ j : ℤ[X])) *
        (∏ j ∈ Finset.Icc 1 N, (1 - X ^ j : ℤ[X]))).coeff t =
        2 * (∏ j ∈ Finset.Icc 1 n, ((1 + X ^ j) * (1 - X ^ (2 * j)) : ℤ[X])).coeff t := by
    have hcomb :
        (∏ j ∈ Finset.Icc 1 N, (1 + X ^ j : ℤ[X])) * (∏ j ∈ Finset.Icc 1 N, (1 - X ^ j : ℤ[X])) =
          ∏ j ∈ Finset.Icc 1 N, (1 - X ^ (2 * j) : ℤ[X]) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [two_mul, pow_add]
      ring
    have hsplitN :
        ∏ j ∈ Finset.Icc 1 N, (1 - X ^ (2 * j) : ℤ[X]) =
          (∏ j ∈ Finset.Icc 1 n, (1 - X ^ (2 * j) : ℤ[X])) * (1 - X ^ (2 * N)) := by
      rw [show Finset.Icc 1 N = insert N (Finset.Icc 1 n) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, N]; omega]
      rw [Finset.prod_insert (by simp [N]), mul_comm]
    have hN1 : N - 1 = n := by omega
    calc
      (2 * (∏ j ∈ Finset.Icc 1 (N - 1), (1 + X ^ j : ℤ[X])) *
          (∏ j ∈ Finset.Icc 1 N, (1 + X ^ j : ℤ[X])) *
          (∏ j ∈ Finset.Icc 1 N, (1 - X ^ j : ℤ[X]))).coeff t
          = (2 * (∏ j ∈ Finset.Icc 1 n, (1 + X ^ j : ℤ[X])) *
              ((∏ j ∈ Finset.Icc 1 n, (1 - X ^ (2 * j) : ℤ[X])) * (1 - X ^ (2 * N)))).coeff t := by
            rw [hN1, mul_assoc (2 * ∏ j ∈ Finset.Icc 1 n, (1 + X ^ j : ℤ[X])), hcomb, hsplitN]
      _ = ((2 * (∏ j ∈ Finset.Icc 1 n, ((1 + X ^ j) * (1 - X ^ (2 * j)) : ℤ[X]))) *
              (1 - X ^ (2 * N))).coeff t := by
            rw [Finset.prod_mul_distrib, ← mul_assoc, mul_assoc (2 : ℤ[X])]
      _ = (2 * (∏ j ∈ Finset.Icc 1 n, ((1 + X ^ j) * (1 - X ^ (2 * j)) : ℤ[X]))).coeff t :=
            coeff_mul_one_sub_X_pow_poly (by omega) _
      _ = 2 * (∏ j ∈ Finset.Icc 1 n, ((1 + X ^ j) * (1 - X ^ (2 * j)) : ℤ[X])).coeff t := by
            rw [show (2 : ℤ[X]) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul]
  have hR_coeff :
      ((∑ k ∈ Finset.range (2 * N + 1), qBinom (2 * N) k * X ^ (triShift N k)) *
        (∏ j ∈ Finset.Icc 1 N, (1 - X ^ j : ℤ[X]))).coeff t =
        ∑ k ∈ Finset.range (2 * N + 1), ((X ^ (triShift N k) : ℤ[X]).coeff t) := by
    rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hk2N : k ≤ 2 * N := by omega
    let m := min k (2 * N - k)
    have hm_le : m ≤ N := by omega
    have hq_eq : qBinom (2 * N) k = qBinom (2 * N) m := by
      dsimp [m]
      by_cases h : k ≤ 2 * N - k
      · rw [min_eq_left h]
      · rw [min_eq_right (by omega), qBinom_symm hk2N]
    have hsplit_P :
        ∏ j ∈ Finset.Icc 1 N, (1 - X ^ j : ℤ[X]) =
          (∏ j ∈ Finset.Icc 1 m, (1 - X ^ j : ℤ[X])) *
            (∏ j ∈ Finset.Icc (m + 1) N, (1 - X ^ j : ℤ[X])) := by
      rw [← Finset.prod_union]
      · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      · rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hterm :
        qBinom (2 * N) k * X ^ (triShift N k) * (∏ j ∈ Finset.Icc 1 N, (1 - X ^ j : ℤ[X])) =
          (X ^ (triShift N k) * ∏ j ∈ Finset.Icc 1 m, (1 - X ^ (2 * N - m + j) : ℤ[X])) *
            ∏ j ∈ Finset.Icc (m + 1) N, (1 - X ^ j : ℤ[X]) := by
      rw [hq_eq, hsplit_P]
      calc
        qBinom (2 * N) m * X ^ (triShift N k) *
            ((∏ j ∈ Finset.Icc 1 m, (1 - X ^ j : ℤ[X])) *
              (∏ j ∈ Finset.Icc (m + 1) N, (1 - X ^ j : ℤ[X])))
            = X ^ (triShift N k) *
                (qBinom (2 * N) m * ∏ j ∈ Finset.Icc 1 m, (1 - X ^ j : ℤ[X])) *
                ∏ j ∈ Finset.Icc (m + 1) N, (1 - X ^ j : ℤ[X]) := by ring
        _ = (X ^ (triShift N k) * ∏ j ∈ Finset.Icc 1 m, (1 - X ^ (2 * N - m + j) : ℤ[X])) *
              ∏ j ∈ Finset.Icc (m + 1) N, (1 - X ^ j : ℤ[X]) := by
            rw [qBinom_prod (by omega : m ≤ 2 * N)]
    rw [hterm]
    by_cases htri_le : triShift N k ≤ t
    · have hbound : N ≤ triShift N k + (m + 1) := triShift_add_min_ge hk2N
      have hdiff_lt : t - triShift N k < m + 1 := by omega
      have hshift_coeff :
          ∀ p : ℤ[X], (X ^ (triShift N k) * p).coeff t = p.coeff (t - triShift N k) := fun p => by
        rw [Polynomial.coeff_X_pow_mul', if_pos htri_le]
      rw [mul_assoc, hshift_coeff,
        coeff_mul_prod_one_sub_poly (r := t - triShift N k) (Finset.Icc (m + 1) N) (fun j => j)
          (fun j hj => by rw [Finset.mem_Icc] at hj; omega),
        show (∏ j ∈ Finset.Icc 1 m, (1 - X ^ (2 * N - m + j) : ℤ[X])) =
            1 * ∏ j ∈ Finset.Icc 1 m, (1 - X ^ (2 * N - m + j) : ℤ[X]) from (one_mul _).symm,
        coeff_mul_prod_one_sub_poly (r := t - triShift N k) (Finset.Icc 1 m) (fun j => 2 * N - m + j)
          (fun j hj => by rw [Finset.mem_Icc] at hj; omega)]
      rw [← hshift_coeff 1, mul_one]
    · have hgt : t < triShift N k := by omega
      rw [mul_assoc, Polynomial.coeff_X_pow_mul', if_neg htri_le, Polynomial.coeff_X_pow,
        if_neg (by omega)]
  have heq_t := congrArg (fun p : ℤ[X] => p.coeff t) hid_mul
  rw [hL_coeff, hR_coeff] at heq_t
  have hsum_ne : ∑ k ∈ Finset.range (2 * N + 1), ((X ^ (triShift N k) : ℤ[X]).coeff t) ≠ 0 := by
    rw [← heq_t]
    exact mul_ne_zero (by norm_num) hne
  obtain ⟨k, _, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  rw [Polynomial.coeff_X_pow] at hk_ne
  have hkt : triShift N k = t := by
    by_contra h
    exact hk_ne (if_neg (Ne.symm h))
  rw [← hkt]
  exact triShift_is_tri N k

/-! ### Section 3: Sum of two squares obstruction -/

private lemma coeff_comp_X_pow (p : ℤ[X]) (d s : ℕ) (hd : 0 < d) :
    (p.comp (X ^ d)).coeff s = if d ∣ s then p.coeff (s / d) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n c =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases hdiv : d ∣ s
    · rw [if_pos hdiv]
      rcases hdiv with ⟨q, rfl⟩
      rw [Nat.mul_div_cancel_left q hd]
      by_cases hnq : n = q
      · subst hnq; simp
      · have hne : d * n ≠ d * q := fun heq => hnq (Nat.eq_of_mul_eq_mul_left hd heq)
        rw [if_neg hne.symm, if_neg hnq, mul_zero]
    · rw [if_neg hdiv]
      have hne : s ≠ d * n := fun h => hdiv ⟨n, h⟩
      rw [if_neg hne, mul_zero]

private lemma a_ne_zero_imp_sum_two_sq {n : ℕ} (ha : a n ≠ 0) :
    ∃ x y : ℕ, 24 * n + 10 = x ^ 2 + y ^ 2 := by
  unfold a at ha
  have hprod_split :
      ∏ k ∈ Finset.Icc 1 n, ((1 - X ^ k) * (1 + X ^ (3 * k)) * (1 - X ^ (6 * k)) : ℤ[X]) =
        (∏ k ∈ Finset.Icc 1 n, (1 - X ^ k : ℤ[X])) *
          ((∏ k ∈ Finset.Icc 1 n, ((1 + X ^ k) * (1 - X ^ (2 * k)) : ℤ[X])).comp (X ^ 3)) := by
    have hcomp :
        (∏ k ∈ Finset.Icc 1 n, ((1 + X ^ k) * (1 - X ^ (2 * k)) : ℤ[X])).comp (X ^ 3) =
          ∏ k ∈ Finset.Icc 1 n, ((1 + X ^ (3 * k)) * (1 - X ^ (6 * k)) : ℤ[X]) := by
      rw [Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
        Polynomial.one_comp, Polynomial.X_pow_comp, ← pow_mul, show 3 * (2 * k) = 6 * k by omega]
    rw [hcomp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => by ring
  rw [hprod_split, Polynomial.coeff_mul] at ha
  obtain ⟨⟨r, s⟩, hrs, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hrs
  dsimp only at hrs hterm_ne
  have hr_ne : (∏ k ∈ Finset.Icc 1 n, (1 - X ^ k : ℤ[X])).coeff r ≠ 0 :=
    left_ne_zero_of_mul hterm_ne
  have hs_ne :
      ((∏ k ∈ Finset.Icc 1 n, ((1 + X ^ k) * (1 - X ^ (2 * k)) : ℤ[X])).comp (X ^ 3)).coeff s ≠ 0 :=
    right_ne_zero_of_mul hterm_ne
  rw [coeff_prod_one_sub_eq_pentagonal n r (by omega)] at hr_ne
  have hr_mem : r ∈ Set.range pentagonal := by
    by_contra hnot
    exact hr_ne (PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hnot)
  obtain ⟨x, hx⟩ := pentagonal_sq hr_mem
  rw [coeff_comp_X_pow _ 3 s (by omega)] at hs_ne
  have h3s : 3 ∣ s := by
    by_contra hnot
    exact hs_ne (if_neg hnot)
  rw [if_pos h3s] at hs_ne
  rcases h3s with ⟨t, rfl⟩
  rw [Nat.mul_div_cancel_left t (by omega)] at hs_ne
  obtain ⟨m, hm⟩ := gauss_triangular_coeff n t (by omega) hs_ne
  have h2t : 2 * t = m * (m + 1) := by
    rw [hm]
    have hev : 2 ∣ m * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact ⟨u * (u + u + 1), by ring⟩
      · exact ⟨(2 * u + 1) * (u + 1), by ring⟩
    exact Nat.mul_div_cancel' hev
  refine ⟨x, 6 * m + 3, ?_⟩
  have hy : 24 * (3 * t) + 9 = (6 * m + 3) ^ 2 := by linarith [h2t]
  omega

private lemma a_eq_zero_of_exact_prime_dvd {n p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (h1 : p ∣ 24 * n + 10) (h2 : ¬ p ^ 2 ∣ 24 * n + 10) : a n = 0 := by
  by_contra hne
  have hsq := a_ne_zero_imp_sum_two_sq hne
  have hmem : p ∈ (24 * n + 10).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, h1, by omega⟩
  have heven : Even (padicValNat p (24 * n + 10)) :=
    (Nat.eq_sq_add_sq_iff.mp hsq) p hmem hp4
  have : Fact p.Prime := ⟨hp⟩
  have hge1 : 1 ≤ padicValNat p (24 * n + 10) := by
    rw [← padicValNat_dvd_iff_le (by omega)]
    simpa using h1
  have hlt2 : ¬ 2 ≤ padicValNat p (24 * n + 10) := by
    rw [← padicValNat_dvd_iff_le (by omega)]
    exact h2
  have hval : padicValNat p (24 * n + 10) = 1 := by omega
  rw [hval] at heven
  rcases heven with ⟨k, hk⟩
  omega

/-! ### Section 4: Divergence of ∑_{p ≡ 3 (mod 4)} 1/p via real Euler products -/

private noncomputable def chi4 : ℕ →*₀ ℝ where
  toFun n := if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1
  map_zero' := by simp
  map_one' := by norm_num
  map_mul' a b := by
    have hmod4 : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
    have hmod2 : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Nat.mul_mod a b 2
    have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    have hb4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases ha4 with ha | ha | ha | ha <;> rcases hb4 with hb | hb | hb | hb <;>
      simp [hmod4, hmod2, ha, hb, show a % 2 = (a % 4) % 2 by omega,
        show b % 2 = (b % 4) % 2 by omega]

private noncomputable def zetaRealHom (s : ℝ) (hs : s ≠ 0) : ℕ →*₀ ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_zero' := by simp [Real.zero_rpow (neg_ne_zero.mpr hs)]
  map_one' := by simp
  map_mul' a b := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]

private noncomputable def l4RealHom (s : ℝ) : ℕ →*₀ ℝ where
  toFun n := chi4 n * (n : ℝ) ^ (-s)
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    ring

private lemma summable_zetaRealHom {s : ℝ} (hs : 1 < s) :
    Summable (fun n => ‖zetaRealHom s (by linarith) n‖) := by
  have h := Real.summable_nat_rpow_inv.mpr hs
  refine h.congr fun n => ?_
  change ((n : ℝ) ^ s)⁻¹ = ‖(n : ℝ) ^ (-s)‖
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-s)),
    Real.rpow_neg (Nat.cast_nonneg n)]

private lemma summable_l4RealHom {s : ℝ} (hs : 1 < s) :
    Summable (fun n => ‖l4RealHom s n‖) := by
  refine (summable_zetaRealHom hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  simp only [l4RealHom, zetaRealHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, norm_mul]
  have hchi : ‖chi4 n‖ ≤ 1 := by
    dsimp [chi4]
    split_ifs <;> norm_num
  exact mul_le_of_le_one_left (norm_nonneg _) hchi

private lemma l4Real_bounds {s : ℝ} (hs : 1 < s) :
    (2 / 3 : ℝ) ≤ (∑' n, l4RealHom s n) ∧
      (∑' n, l4RealHom s n) ≤ 1 := by
  let f := l4RealHom s
  have hsum : Summable f := (summable_l4RealHom hs).of_norm
  have hanti : ∀ {a b : ℕ}, 0 < a → a ≤ b → ((b : ℝ) ^ (-s)) ≤ ((a : ℝ) ^ (-s)) := by
    intro a b ha hab
    rw [Real.rpow_neg (Nat.cast_nonneg a), Real.rpow_neg (Nat.cast_nonneg b)]
    have haR : (0 : ℝ) < (a : ℝ) ^ s := Real.rpow_pos_of_pos (by exact_mod_cast ha) s
    have hle : (a : ℝ) ^ s ≤ (b : ℝ) ^ s :=
      Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast hab) (by linarith)
    exact inv_anti₀ haR hle
  have hf4 : ∀ k : ℕ,
      f (4 * k) = 0 ∧ f (4 * k + 1) = ((4 * k + 1 : ℕ) : ℝ) ^ (-s) ∧
      f (4 * k + 2) = 0 ∧ f (4 * k + 3) = -((4 * k + 3 : ℕ) : ℝ) ^ (-s) := by
    intro k
    have h0 : chi4 (4 * k) = 0 := by dsimp [chi4]; rw [if_pos (by omega)]
    have h1 : chi4 (4 * k + 1) = 1 := by
      dsimp [chi4]; rw [if_neg (by omega), if_pos (by omega)]
    have h2 : chi4 (4 * k + 2) = 0 := by dsimp [chi4]; rw [if_pos (by omega)]
    have h3 : chi4 (4 * k + 3) = -1 := by
      dsimp [chi4]; rw [if_neg (by omega), if_neg (by omega)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [f, l4RealHom, h0, h1, h2, h3]
  have hpartial_lo : ∀ M : ℕ, 1 ≤ M → (2 / 3 : ℝ) ≤ ∑ n ∈ Finset.range (4 * M), f n := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have h4 : ∑ n ∈ Finset.range 4, f n = f 0 + f 1 + f 2 + f 3 := by
        simp [Finset.sum_range_succ]
      rw [show 4 * 1 = 4 by omega, h4]
      have h0 := hf4 0
      simp only [mul_zero, zero_add] at h0
      rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
      have h3le : ((3 : ℕ) : ℝ) ^ (-s) ≤ (1 / 3 : ℝ) := by
        rw [Real.rpow_neg (by positivity), one_div]
        refine inv_anti₀ (by positivity) ?_
        calc
          (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
          _ ≤ (3 : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.le
      simp only [Nat.cast_one, Real.one_rpow, zero_add, add_zero]
      linarith
    | succ M _ ih =>
      have hstep :
          ∑ n ∈ Finset.range (4 * (M + 1)), f n =
            (∑ n ∈ Finset.range (4 * M), f n) +
              (f (4 * M) + f (4 * M + 1) + f (4 * M + 2) + f (4 * M + 3)) := by
        rw [show 4 * (M + 1) = 4 * M + 4 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      rw [hstep]
      have hk := hf4 M
      rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
      have hnonneg : 0 ≤ ((4 * M + 1 : ℕ) : ℝ) ^ (-s) - ((4 * M + 3 : ℕ) : ℝ) ^ (-s) :=
        sub_nonneg.mpr (hanti (by omega) (by omega))
      linarith
  have hpartial_hi : ∀ M : ℕ, ∑ n ∈ Finset.range (4 * M + 2), f n ≤ 1 := by
    intro M
    induction M with
    | zero =>
      have h2 : ∑ n ∈ Finset.range 2, f n = f 0 + f 1 := by simp [Finset.sum_range_succ]
      rw [show 4 * 0 + 2 = 2 by omega, h2]
      have h0 := hf4 0
      simp only [mul_zero, zero_add] at h0
      rw [h0.1, h0.2.1]
      simp
    | succ M ih =>
      have hstep :
          ∑ n ∈ Finset.range (4 * (M + 1) + 2), f n =
            (∑ n ∈ Finset.range (4 * M + 2), f n) +
              (f (4 * M + 2) + f (4 * M + 3) + f (4 * (M + 1)) + f (4 * (M + 1) + 1)) := by
        rw [show 4 * (M + 1) + 2 = (4 * M + 2) + 4 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          show 4 * M + 2 + 1 = 4 * M + 3 by omega,
          show 4 * M + 2 + 2 = 4 * (M + 1) by omega,
          show 4 * M + 2 + 3 = 4 * (M + 1) + 1 by omega]
        ring
      rw [hstep]
      have hk := hf4 M
      have hk1 := hf4 (M + 1)
      rw [hk.2.2.1, hk.2.2.2, hk1.1, hk1.2.1]
      have hle : ((4 * (M + 1) + 1 : ℕ) : ℝ) ^ (-s) ≤ ((4 * M + 3 : ℕ) : ℝ) ^ (-s) :=
        hanti (by omega) (by omega)
      linarith
  have htend := hsum.hasSum.tendsto_sum_nat
  constructor
  · have htend1 := htend.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun m hm => by omega⟩ :
      Filter.Tendsto (fun M => 4 * M) Filter.atTop Filter.atTop)
    exact ge_of_tendsto htend1 (Filter.eventually_atTop.mpr ⟨1, hpartial_lo⟩)
  · have htend2 := htend.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩ :
      Filter.Tendsto (fun M => 4 * M + 2) Filter.atTop Filter.atTop)
    exact le_of_tendsto htend2 (Filter.eventually_atTop.mpr ⟨0, fun M _ => hpartial_hi M⟩)

private lemma not_summable_inv_primes_mod_four_eq_three :
    ¬ Summable (fun p : ℕ => if p.Prime ∧ p % 4 = 3 then (1 / (p : ℝ)) else 0) := by
  intro hsum_p
  let C : ℝ := ∑' p : ℕ, if p.Prime ∧ p % 4 = 3 then (1 / (p : ℝ)) else 0
  have hnonneg_p : ∀ p : ℕ, 0 ≤ if p.Prime ∧ p % 4 = 3 then (1 / (p : ℝ)) else 0 := by
    intro p; split_ifs <;> positivity
  have hzeta_bd : ∀ (s : ℝ) (hs : 1 < s),
      ∑' n, zetaRealHom s (by linarith) n ≤ 2 * Real.exp (3 * C) := by
    intro s hs
    have hs0 : s ≠ 0 := by linarith
    have hE1 := EulerProduct.eulerProduct_completely_multiplicative (summable_zetaRealHom hs)
    have hE2 := EulerProduct.eulerProduct_completely_multiplicative (summable_l4RealHom hs)
    have hL_bd := l4Real_bounds hs
    have hL_pos : 0 < ∑' n, l4RealHom s n := by linarith
    have hratio_tend :
        Filter.Tendsto
          (fun N : ℕ => (∏ p ∈ N.primesBelow, (1 - zetaRealHom s hs0 p)⁻¹) /
            (∏ p ∈ N.primesBelow, (1 - l4RealHom s p)⁻¹))
          Filter.atTop
          (nhds ((∑' n, zetaRealHom s hs0 n) / (∑' n, l4RealHom s n))) :=
      hE1.div hE2 hL_pos.ne'
    have hratio_le : ∀ N : ℕ,
        (∏ p ∈ N.primesBelow, (1 - zetaRealHom s hs0 p)⁻¹) /
          (∏ p ∈ N.primesBelow, (1 - l4RealHom s p)⁻¹) ≤ 2 * Real.exp (3 * C) := by
      intro N
      rw [← Finset.prod_div_distrib]
      have hterm_le : ∀ p ∈ N.primesBelow,
          (1 - zetaRealHom s hs0 p)⁻¹ / (1 - l4RealHom s p)⁻¹ ≤
            (if p = 2 then (2 : ℝ) else 1) *
              Real.exp (3 * (if p.Prime ∧ p % 4 = 3 then (1 / (p : ℝ)) else 0)) := by
        intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp
        have hp_ge2 : 2 ≤ p := hp_prime.two_le
        have hps_pos : 0 < (p : ℝ) ^ (-s) :=
          Real.rpow_pos_of_pos (by exact_mod_cast hp_prime.pos) (-s)
        have hps_le_inv : (p : ℝ) ^ (-s) ≤ 1 / (p : ℝ) := by
          rw [Real.rpow_neg (Nat.cast_nonneg p), one_div]
          refine inv_anti₀ (by exact_mod_cast hp_prime.pos) ?_
          calc
            (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (p : ℝ) ^ s :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_prime.one_lt.le) hs.le
        have h1sub_pos : 0 < 1 - (p : ℝ) ^ (-s) := by
          have : (1 / (p : ℝ)) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp_ge2)
          linarith
        rcases hp_prime.eq_two_or_odd with rfl | hodd
        · have hchi2 : chi4 2 = 0 := by simp [chi4]
          simp only [zetaRealHom, l4RealHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hchi2,
            zero_mul, sub_zero, inv_one, div_one, ↓reduceIte, show ¬ (Nat.Prime 2 ∧ 2 % 4 = 3) by omega,
            mul_zero, Real.exp_zero, mul_one]
          have hhalf : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-s) := by
            have : (2 : ℝ) ^ (-s) ≤ 1 / 2 := by simpa using hps_le_inv
            linarith
          rw [inv_le_comm₀ h1sub_pos (by norm_num)]
          norm_num
          exact hhalf
        · have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
          have hp2 : p ≠ 2 := by omega
          rcases hp4 with hp1 | hp3
          · have hchi1 : chi4 p = 1 := by
              dsimp [chi4]; rw [if_neg (by omega), if_pos hp1]
            simp only [zetaRealHom, l4RealHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hchi1,
              one_mul, hp2, ↓reduceIte, show ¬ (p.Prime ∧ p % 4 = 3) by omega, mul_zero,
              Real.exp_zero, mul_one]
            rw [div_self (inv_ne_zero h1sub_pos.ne')]
          · have hchi3 : chi4 p = -1 := by
              dsimp [chi4]; rw [if_neg (by omega), if_neg (by omega)]
            simp only [zetaRealHom, l4RealHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hchi3,
              neg_one_mul, sub_neg_eq_add, hp2, ↓reduceIte, hp_prime, hp3, and_self, one_mul]
            rw [div_inv_eq_mul, inv_mul_eq_div]
            have hp3_ge : 3 ≤ p := by omega
            have hx_le : (p : ℝ) ^ (-s) ≤ 1 / 3 :=
              hps_le_inv.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp3_ge))
            have hlin : (1 + (p : ℝ) ^ (-s)) / (1 - (p : ℝ) ^ (-s)) ≤ 1 + 3 * (p : ℝ) ^ (-s) := by
              rw [div_le_iff₀ h1sub_pos]
              nlinarith
            have hlin2 : 1 + 3 * (p : ℝ) ^ (-s) ≤ 1 + 3 * (1 / (p : ℝ)) := by linarith
            exact (hlin.trans hlin2).trans (by
              simpa [add_comm] using Real.add_one_le_exp (3 * (1 / (p : ℝ))))
      have hterm_nonneg : ∀ p ∈ N.primesBelow,
          0 ≤ (1 - zetaRealHom s hs0 p)⁻¹ / (1 - l4RealHom s p)⁻¹ := by
        intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp
        have hps_le : (p : ℝ) ^ (-s) ≤ 1 / 2 := by
          rw [Real.rpow_neg (Nat.cast_nonneg p), one_div]
          refine inv_anti₀ (by norm_num) ?_
          calc
            (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
            _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (p : ℝ) ^ s :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_prime.one_lt.le) hs.le
        have h1 : 0 < 1 - zetaRealHom s hs0 p := by
          simp only [zetaRealHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]; linarith
        have h2 : 0 < 1 - l4RealHom s p := by
          simp only [l4RealHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
          have hchi : chi4 p ≤ 1 := by dsimp [chi4]; split_ifs <;> norm_num
          have hnonneg : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg p) (-s)
          nlinarith
        exact div_nonneg (inv_nonneg.mpr h1.le) (inv_nonneg.mpr h2.le)
      calc
        ∏ p ∈ N.primesBelow, (1 - zetaRealHom s hs0 p)⁻¹ / (1 - l4RealHom s p)⁻¹
            ≤ ∏ p ∈ N.primesBelow,
                ((if p = 2 then (2 : ℝ) else 1) *
                  Real.exp (3 * (if p.Prime ∧ p % 4 = 3 then (1 / (p : ℝ)) else 0))) :=
              Finset.prod_le_prod hterm_nonneg hterm_le
        _ = (∏ p ∈ N.primesBelow, (if p = 2 then (2 : ℝ) else 1)) *
              Real.exp (3 * ∑ p ∈ N.primesBelow,
                if p.Prime ∧ p % 4 = 3 then (1 / (p : ℝ)) else 0) := by
              rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
        _ ≤ 2 * Real.exp (3 * C) := by
              have h2prod : ∏ p ∈ N.primesBelow, (if p = 2 then (2 : ℝ) else 1) ≤ 2 := by
                by_cases h2 : 2 ∈ N.primesBelow
                · rw [Finset.prod_ite_eq' N.primesBelow 2 (fun _ => (2 : ℝ)), if_pos h2]
                · rw [Finset.prod_ite_eq' N.primesBelow 2 (fun _ => (2 : ℝ)), if_neg h2]
                  norm_num
              have hsum_le :
                  ∑ p ∈ N.primesBelow, (if p.Prime ∧ p % 4 = 3 then (1 / (p : ℝ)) else 0) ≤ C :=
                hsum_p.sum_le_tsum N.primesBelow (fun p _ => hnonneg_p p)
              have hexp_le :
                  Real.exp (3 * ∑ p ∈ N.primesBelow,
                    if p.Prime ∧ p % 4 = 3 then (1 / (p : ℝ)) else 0) ≤ Real.exp (3 * C) :=
                Real.exp_le_exp.mpr (by linarith)
              have hprod_nonneg : 0 ≤ ∏ p ∈ N.primesBelow, (if p = 2 then (2 : ℝ) else 1) :=
                Finset.prod_nonneg fun p _ => by split_ifs <;> norm_num
              exact mul_le_mul h2prod hexp_le (Real.exp_pos _).le (by norm_num)
    have hdiv_le : (∑' n, zetaRealHom s hs0 n) / (∑' n, l4RealHom s n) ≤ 2 * Real.exp (3 * C) :=
      le_of_tendsto hratio_tend (Filter.eventually_atTop.mpr ⟨0, fun N _ => hratio_le N⟩)
    have hmul_le := (div_le_iff₀ hL_pos).mp hdiv_le
    have hL_le1 : ∑' n, l4RealHom s n ≤ 1 := hL_bd.2
    nlinarith [Real.exp_pos (3 * C)]
  -- Deduce bounded partial sums of harmonic series, contradiction
  have hharm_bd : ∀ K : ℕ, ∑ n ∈ Finset.range K, (1 / (n : ℝ)) ≤ 2 * Real.exp (3 * C) := by
    intro K
    have htend_s :
        Filter.Tendsto (fun m : ℕ => ∑ n ∈ Finset.range K, zetaRealHom (1 + 1 / ((m : ℝ) + 1))
            (by positivity) n)
          Filter.atTop
          (nhds (∑ n ∈ Finset.range K, (1 / (n : ℝ)))) := by
      refine tendsto_finsetSum (Finset.range K) fun n _ => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [zetaRealHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, Nat.cast_zero, div_zero]
        refine tendsto_const_nhds.congr fun m => ?_
        have hneg : -(1 + 1 / ((m : ℝ) + 1)) ≠ 0 := by
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
        rw [Real.zero_rpow hneg]
      · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have htend_exp :
            Filter.Tendsto (fun m : ℕ => -(1 + 1 / ((m : ℝ) + 1))) Filter.atTop (nhds (-1)) := by
          have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using (tendsto_const_nhds.add h0).neg
        have h := (Real.continuousAt_const_rpow hpos.ne' (b := (-1 : ℝ))).tendsto.comp htend_exp
        simpa [zetaRealHom, Real.rpow_neg_one, one_div, Function.comp_def] using h
    refine le_of_tendsto htend_s (Filter.eventually_atTop.mpr ⟨0, fun m _ => ?_⟩)
    have hs : 1 < 1 + 1 / ((m : ℝ) + 1) := lt_add_of_pos_right 1 (by positivity)
    have hsum_z : Summable (zetaRealHom (1 + 1 / ((m : ℝ) + 1)) (by linarith)) :=
      (summable_zetaRealHom hs).of_norm
    have hle1 :
        ∑ n ∈ Finset.range K, zetaRealHom (1 + 1 / ((m : ℝ) + 1)) (by linarith) n ≤
          ∑' n, zetaRealHom (1 + 1 / ((m : ℝ) + 1)) (by linarith) n :=
      hsum_z.sum_le_tsum (Finset.range K) (fun n _ => by
        simp only [zetaRealHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
        exact Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact hle1.trans (hzeta_bd _ hs)
  exact Real.not_summable_one_div_natCast
    (summable_of_sum_range_le (fun n => by positivity) hharm_bd)

private lemma exists_finset_primes_sum_gt (B : ℝ) :
    ∃ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ p % 4 = 3 ∧ 5 ≤ p) ∧
      B < ∑ p ∈ F, (1 / (p : ℝ)) := by
  by_contra hall
  push Not at hall
  have hbd : ∀ N : ℕ,
      ∑ p ∈ Finset.range N, (if p.Prime ∧ p % 4 = 3 then (1 / (p : ℝ)) else 0) ≤
        B + 1 := by
    intro N
    let F := (Finset.range N).filter (fun p => p.Prime ∧ p % 4 = 3 ∧ 5 ≤ p)
    have hF_prop : ∀ p ∈ F, p.Prime ∧ p % 4 = 3 ∧ 5 ≤ p := fun p hp =>
      (Finset.mem_filter.mp hp).2
    have hF_le : ∑ p ∈ F, (1 / (p : ℝ)) ≤ B := hall F hF_prop
    have hsplit :
        ∑ p ∈ Finset.range N, (if p.Prime ∧ p % 4 = 3 then (1 / (p : ℝ)) else 0) ≤
          (∑ p ∈ F, (1 / (p : ℝ))) + 1 / (3 : ℝ) := by
      have h1 :
          ∑ p ∈ Finset.range N, (if p.Prime ∧ p % 4 = 3 then (1 / (p : ℝ)) else 0) =
            ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p % 4 = 3), (1 / (p : ℝ)) := by
        rw [Finset.sum_filter]
      rw [h1]
      have hsub :
          (Finset.range N).filter (fun p => p.Prime ∧ p % 4 = 3) ⊆ insert 3 F := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp
        by_cases hp3 : p = 3
        · subst hp3; exact Finset.mem_insert_self 3 F
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1,
            hp.2.1, hp.2.2, by omega⟩)
      have h3not : 3 ∉ F := by
        intro h3
        have := (hF_prop 3 h3).2.2
        omega
      calc
        ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p % 4 = 3), (1 / (p : ℝ))
            ≤ ∑ p ∈ insert 3 F, (1 / (p : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (∑ p ∈ F, (1 / (p : ℝ))) + 1 / (3 : ℝ) := by
              rw [Finset.sum_insert h3not, add_comm, Nat.cast_ofNat]
    linarith
  exact not_summable_inv_primes_mod_four_eq_three
    (summable_of_sum_range_le (fun p => by split_ifs <;> positivity) hbd)

/-! ### Section 5: Finite-prime CRT sieve and density 1 -/

private def BadAt (p n : ℕ) : Prop :=
  ¬ (p ∣ 24 * n + 10 ∧ ¬ p ^ 2 ∣ 24 * n + 10)

private instance (p n : ℕ) : Decidable (BadAt p n) := by
  unfold BadAt
  infer_instance

private lemma badAt_of_modEq {p m n : ℕ} (h : m ≡ n [MOD p ^ 2]) :
    BadAt p m ↔ BadAt p n := by
  have hlin : 24 * m + 10 ≡ 24 * n + 10 [MOD p ^ 2] := (h.mul_left 24).add_right 10
  have hlin1 : 24 * m + 10 ≡ 24 * n + 10 [MOD p] := hlin.of_dvd (dvd_pow_self p (by omega))
  unfold BadAt
  rw [Nat.ModEq.dvd_iff hlin1 (dvd_refl p), Nat.ModEq.dvd_iff hlin (dvd_refl (p ^ 2))]

private lemma card_badAt_single {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((Finset.range (p ^ 2)).filter (BadAt p)).card = p ^ 2 - (p - 1) := by
  have hp2_pos : 0 < p ^ 2 := by nlinarith
  have : NeZero (p ^ 2) := ⟨hp2_pos.ne'⟩
  have hcop24 : Nat.Coprime 24 (p ^ 2) := by
    have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hp24 : Nat.Coprime 24 p := by
      rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num]
      exact ((hp.coprime_iff_not_dvd.mpr h2).symm.pow_left 3).mul_left
        (hp.coprime_iff_not_dvd.mpr h3).symm
    exact hp24.pow_right 2
  let u24 : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime 24 hcop24
  let aff : ZMod (p ^ 2) ≃ ZMod (p ^ 2) :=
    { toFun := fun z => (u24 : ZMod (p ^ 2)) * z + 10
      invFun := fun z => ((u24⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * (z - 10)
      left_inv := fun z => by
        dsimp only
        rw [add_sub_cancel_right, ← mul_assoc]
        have h1 : ((u24⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * (u24 : ZMod (p ^ 2)) = 1 := by
          exact_mod_cast Units.inv_mul u24
        rw [h1, one_mul]
      right_inv := fun z => by
        dsimp only
        rw [← mul_assoc]
        have h1 : (u24 : ZMod (p ^ 2)) * ((u24⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = 1 := by
          exact_mod_cast Units.mul_inv u24
        rw [h1, one_mul, sub_add_cancel] }
  have haff_apply : ∀ z : ZMod (p ^ 2), aff z = (24 : ZMod (p ^ 2)) * z + 10 := fun _ => rfl
  -- Count the complement (those with p ∣ 24*r + 10 ∧ ¬ p^2 ∣ 24*r + 10)
  let Good := (Finset.range (p ^ 2)).filter (fun r => p ∣ 24 * r + 10 ∧ ¬ p ^ 2 ∣ 24 * r + 10)
  have hcompl : ((Finset.range (p ^ 2)).filter (BadAt p)).card + Good.card = p ^ 2 := by
    have hcard := Finset.card_filter_add_card_filter_not (s := Finset.range (p ^ 2))
      (fun r => p ∣ 24 * r + 10 ∧ ¬ p ^ 2 ∣ 24 * r + 10)
    rw [Finset.card_range, add_comm] at hcard
    exact hcard
  have hGood_card : Good.card = p - 1 := by
    let Y := Finset.univ.filter (fun y : ZMod (p ^ 2) => p ∣ y.val ∧ y ≠ 0)
    have hGY : Good.card = Y.card := by
      refine Finset.card_bij (fun r _ => aff (r : ZMod (p ^ 2))) ?_ ?_ ?_
      · intro r hr
        simp only [Good, Finset.mem_filter, Finset.mem_range] at hr
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
        have hval : aff (r : ZMod (p ^ 2)) = ((24 * r + 10 : ℕ) : ZMod (p ^ 2)) := by
          rw [haff_apply]; push_cast; rfl
        rw [hval]
        refine ⟨?_, ?_⟩
        · have hmod : (((24 * r + 10 : ℕ) : ZMod (p ^ 2)).val) ≡ 24 * r + 10 [MOD p ^ 2] := by
            rw [ZMod.val_natCast]
            exact Nat.mod_modEq (24 * r + 10) (p ^ 2)
          exact (Nat.ModEq.dvd_iff (hmod.of_dvd (dvd_pow_self p (by omega))) (dvd_refl p)).mpr hr.2.1
        · rw [ne_eq, ZMod.natCast_eq_zero_iff]
          exact hr.2.2
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Good, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
        have hcast := aff.injective heq
        have hval := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt hr₁.1, ZMod.val_natCast_of_lt hr₂.1] at hval
      · intro y hy
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        let r := (aff.symm y).val
        have hr_lt : r < p ^ 2 := ZMod.val_lt _
        have haff_r : aff (r : ZMod (p ^ 2)) = y := by
          dsimp [r]; rw [ZMod.natCast_zmod_val, Equiv.apply_symm_apply]
        have hy_cast : ((24 * r + 10 : ℕ) : ZMod (p ^ 2)) = y := by
          rw [← haff_r, haff_apply]; push_cast; rfl
        refine ⟨r, ?_, haff_r⟩
        simp only [Good, Finset.mem_filter, Finset.mem_range]
        refine ⟨hr_lt, ?_, ?_⟩
        · have hmod : y.val ≡ 24 * r + 10 [MOD p ^ 2] := by
            rw [← hy_cast, ZMod.val_natCast]
            exact Nat.mod_modEq _ _
          exact (Nat.ModEq.dvd_iff (hmod.of_dvd (dvd_pow_self p (by omega))) (dvd_refl p)).mp hy.1
        · rw [← ZMod.natCast_eq_zero_iff, hy_cast]
          exact hy.2
    have hY_card : Y.card = p - 1 := by
      symm
      rw [← Finset.card_range (p - 1)]
      refine Finset.card_bij (fun j _ => (((j + 1) * p : ℕ) : ZMod (p ^ 2))) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : (j + 1) * p < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
        rw [ZMod.val_natCast_of_lt hlt]
        refine ⟨dvd_mul_left p (j + 1), ?_⟩
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have hle := Nat.le_of_dvd (by positivity) hdvd
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_range] at hj₁ hj₂
        have hlt1 : (j₁ + 1) * p < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
        have hlt2 : (j₂ + 1) * p < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
        have := Nat.eq_of_mul_eq_mul_right hp.pos hval
        omega
      · intro y hy
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rcases hy.1 with ⟨q, hq⟩
        have hq_pos : 0 < q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          subst hq0
          simp only [mul_zero] at hq
          apply hy.2
          rw [← ZMod.natCast_zmod_val y, hq, Nat.cast_zero]
        have hq_lt : q < p := by
          have hlt := ZMod.val_lt y
          rw [hq, sq] at hlt
          exact Nat.lt_of_mul_lt_mul_left hlt
        refine ⟨q - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [show q - 1 + 1 = q by omega, mul_comm, ← hq, ZMod.natCast_zmod_val]
    rw [hGY, hY_card]
  omega

private lemma card_badAt_prod (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ p % 4 = 3 ∧ 5 ≤ p) :
    ((Finset.range (∏ p ∈ F, p ^ 2)).filter (fun n => ∀ p ∈ F, BadAt p n)).card =
      ∏ p ∈ F, (p ^ 2 - (p - 1)) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p F hpF ih =>
    have hp := hF p (Finset.mem_insert_self p F)
    have hF' : ∀ q ∈ F, q.Prime ∧ q % 4 = 3 ∧ 5 ≤ q :=
      fun q hq => hF q (Finset.mem_insert_of_mem hq)
    let Q := ∏ q ∈ F, q ^ 2
    have hQ_pos : 0 < Q := Finset.prod_pos fun q hq => pow_pos (hF' q hq).1.pos 2
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.1.pos 2
    have hcop : Nat.Coprime (p ^ 2) Q := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hpF (heq ▸ hq)
      exact ((Nat.coprime_primes hp.1 (hF' q hq).1).mpr hne).pow 2 2
    have : NeZero (p ^ 2) := ⟨hp2_pos.ne'⟩
    have : NeZero Q := ⟨hQ_pos.ne'⟩
    have : NeZero (p ^ 2 * Q) := ⟨(mul_pos hp2_pos hQ_pos).ne'⟩
    let e := ZMod.chineseRemainder hcop
    rw [Finset.prod_insert hpF, Finset.prod_insert hpF]
    change ((Finset.range (p ^ 2 * Q)).filter (fun n => ∀ q ∈ insert p F, BadAt q n)).card =
      (p ^ 2 - (p - 1)) * ∏ q ∈ F, (q ^ 2 - (q - 1))
    rw [← card_badAt_single hp.1 hp.2.2, ← ih hF', ← Finset.card_product]
    refine Finset.card_bij (fun n _ => (n % p ^ 2, n % Q)) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt n hp2_pos, ?_⟩, ⟨Nat.mod_lt n hQ_pos, ?_⟩⟩
      · exact (badAt_of_modEq (Nat.mod_modEq n (p ^ 2))).mpr
          (hn.2 p (Finset.mem_insert_self p F))
      · intro q hq
        have hq2_dvd : q ^ 2 ∣ Q := Finset.dvd_prod_of_mem (fun x => x ^ 2) hq
        exact (badAt_of_modEq ((Nat.mod_modEq n Q).of_dvd hq2_dvd)).mpr
          (hn.2 q (Finset.mem_insert_of_mem hq))
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
      have h1 : n₁ % p ^ 2 = n₂ % p ^ 2 := congrArg Prod.fst heq
      have h2 : n₁ % Q = n₂ % Q := congrArg Prod.snd heq
      have he_nat : ∀ k : ℕ, e (k : ZMod (p ^ 2 * Q)) = ((k : ZMod (p ^ 2)), (k : ZMod Q)) := by
        intro k
        rw [map_natCast]
        rfl
      have he1 : e (n₁ : ZMod (p ^ 2 * Q)) = e (n₂ : ZMod (p ^ 2 * Q)) := by
        rw [he_nat n₁, he_nat n₂]
        apply Prod.ext
        · rw [ZMod.natCast_eq_natCast_iff]
          exact h1
        · rw [ZMod.natCast_eq_natCast_iff]
          exact h2
      have hcast := e.injective he1
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hn₁.1, ZMod.val_natCast_of_lt hn₂.1] at hval
    · rintro ⟨r₁, r₂⟩ hr
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hr
      let n := (e.symm ((r₁ : ZMod (p ^ 2)), (r₂ : ZMod Q))).val
      have hn_lt : n < p ^ 2 * Q := ZMod.val_lt _
      have he_n : ((n : ZMod (p ^ 2)), (n : ZMod Q)) = ((r₁ : ZMod (p ^ 2)), (r₂ : ZMod Q)) := by
        have h1 : e (n : ZMod (p ^ 2 * Q)) = ((r₁ : ZMod (p ^ 2)), (r₂ : ZMod Q)) := by
          dsimp [n]
          rw [ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]
        rwa [map_natCast] at h1
      have hmod1 : n % p ^ 2 = r₁ := by
        have h1 : ((n : ℕ) : ZMod (p ^ 2)) = (r₁ : ZMod (p ^ 2)) := congrArg Prod.fst he_n
        have hval := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hr.1.1] at hval
        exact hval
      have hmod2 : n % Q = r₂ := by
        have h2 : ((n : ℕ) : ZMod Q) = (r₂ : ZMod Q) := congrArg Prod.snd he_n
        have hval := congrArg ZMod.val h2
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hr.2.1] at hval
        exact hval
      refine ⟨n, ?_, Prod.ext hmod1 hmod2⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hn_lt, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqF
      · exact (badAt_of_modEq (hmod1 ▸ Nat.mod_modEq n (q ^ 2))).mp hr.1.2
      · have hq2_dvd : q ^ 2 ∣ Q := Finset.dvd_prod_of_mem (fun x => x ^ 2) hqF
        exact (badAt_of_modEq ((hmod2 ▸ Nat.mod_modEq n Q).of_dvd hq2_dvd)).mp (hr.2.2 q hqF)

private lemma periodic_filter_card_le {Q : ℕ} (hQ : 0 < Q) (P : ℕ → Prop) [DecidablePred P]
    (hper : ∀ n, P n ↔ P (n % Q)) (N : ℕ) :
    ((Finset.range N).filter P).card ≤ (N / Q + 1) * ((Finset.range Q).filter P).card := by
  let M := N / Q + 1
  have hN_le : N ≤ M * Q := by
    dsimp [M]
    nlinarith [Nat.div_add_mod N Q, Nat.mod_lt N hQ]
  have hsub : (Finset.range N).filter P ⊆ (Finset.range (M * Q)).filter P :=
    Finset.filter_subset_filter P (Finset.range_mono hN_le)
  have hblocks :
      ((Finset.range (M * Q)).filter P).card =
        (Finset.range M ×ˢ (Finset.range Q).filter P).card := by
    refine Finset.card_bij (fun n _ => (n / Q, n % Q)) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter]
      refine ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt n hQ, (hper n).mp hn.2⟩
    · intro n₁ _ n₂ _ heq
      have h1 : n₁ / Q = n₂ / Q := congrArg Prod.fst heq
      have h2 : n₁ % Q = n₂ % Q := congrArg Prod.snd heq
      have := Nat.div_add_mod n₁ Q
      have := Nat.div_add_mod n₂ Q
      nlinarith
    · rintro ⟨q, r⟩ hqr
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr
      refine ⟨Q * q + r, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by nlinarith, (hper (Q * q + r)).mpr ?_⟩
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqr.2.1]
        exact hqr.2.2
      · apply Prod.ext
        · dsimp only
          rw [Nat.mul_add_div hQ, Nat.div_eq_of_lt hqr.2.1, add_zero]
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqr.2.1]
  rw [Finset.card_product, Finset.card_range] at hblocks
  exact (Finset.card_le_card hsub).trans hblocks.le

end OMA.OeisA204770Proof

open OMA.S_oeis_a204770 OMA.OeisA204770Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a204770.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF, hsum_gt⟩ := exists_finset_primes_sum_gt (2 * Real.log (2 / ε))
  let Q : ℕ := ∏ p ∈ F, p ^ 2
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => pow_pos (hF p hp).1.pos 2
  have hprod_lt :
      ((∏ p ∈ F, (p ^ 2 - (p - 1)) : ℕ) : ℝ) / (Q : ℝ) < ε / 2 := by
    have hdiv :
        ((∏ p ∈ F, (p ^ 2 - (p - 1)) : ℕ) : ℝ) / (Q : ℝ) =
          ∏ p ∈ F, (1 - ((p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) := by
      dsimp [Q]
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp5 : 5 ≤ p := (hF p hp).2.2
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      have hp_le : p - 1 ≤ p ^ 2 := le_trans (Nat.sub_le p 1) (Nat.le_self_pow (by omega) p)
      rw [Nat.cast_sub hp_le, Nat.cast_pow, sub_div, div_self hp_pos.ne']
    rw [hdiv]
    have hle_exp :
        ∏ p ∈ F, (1 - ((p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) ≤
          Real.exp (-(1 / 2) * ∑ p ∈ F, (1 / (p : ℝ))) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_le_prod ?_ ?_
      · intro p hp
        have hp5 : 5 ≤ p := (hF p hp).2.2
        have hle : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ 2 := by
          exact_mod_cast le_trans (Nat.sub_le p 1) (Nat.le_self_pow (by omega) p)
        have hdiv_le : ((p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2) ≤ 1 :=
          (div_le_one (by positivity)).mpr hle
        linarith
      · intro p hp
        have hp5 : 5 ≤ p := (hF p hp).2.2
        have hhalf : 1 / (2 * (p : ℝ)) ≤ ((p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          nlinarith
        have h1 : 1 - ((p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2) ≤ 1 + -(1 / 2) * (1 / (p : ℝ)) := by
          have : -(1 / 2) * (1 / (p : ℝ)) = -(1 / (2 * (p : ℝ))) := by ring
          linarith
        exact h1.trans (by simpa [add_comm] using Real.add_one_le_exp (-(1 / 2) * (1 / (p : ℝ))))
    have hexp_lt : Real.exp (-(1 / 2) * ∑ p ∈ F, (1 / (p : ℝ))) < ε / 2 := by
      have harg : -(1 / 2) * ∑ p ∈ F, (1 / (p : ℝ)) < -Real.log (2 / ε) := by linarith
      calc
        Real.exp (-(1 / 2) * ∑ p ∈ F, (1 / (p : ℝ))) < Real.exp (-Real.log (2 / ε)) :=
          Real.exp_lt_exp.mpr harg
        _ = (Real.exp (Real.log (2 / ε)))⁻¹ := Real.exp_neg _
        _ = (2 / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = ε / 2 := by field_simp
    exact hle_exp.trans_lt hexp_lt
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (Q : ℝ) / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := (le_max_right N₀ 1).trans hN
    exact_mod_cast this
  have hcompl :
      (((Finset.range N).filter (fun n => a n = 0)).card : ℝ) / (N : ℝ) =
        1 - (((Finset.range N).filter (fun n => a n ≠ 0)).card : ℝ) / (N : ℝ) := by
    have hadd :
        ((Finset.range N).filter (fun n => a n = 0)).card +
          ((Finset.range N).filter (fun n => a n ≠ 0)).card = N := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun n => a n = 0)
      simpa [Finset.card_range] using this
    have haddR :
        (((Finset.range N).filter (fun n => a n = 0)).card : ℝ) +
          (((Finset.range N).filter (fun n => a n ≠ 0)).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hadd
    field_simp [hN_pos.ne']
    linarith
  rw [Real.dist_eq, hcompl]
  have hnonneg_nz : 0 ≤ (((Finset.range N).filter (fun n => a n ≠ 0)).card : ℝ) / (N : ℝ) := by
    positivity
  rw [show 1 - (((Finset.range N).filter (fun n => a n ≠ 0)).card : ℝ) / (N : ℝ) - 1 =
      -((((Finset.range N).filter (fun n => a n ≠ 0)).card : ℝ) / (N : ℝ)) by ring,
    abs_neg, abs_of_nonneg hnonneg_nz]
  have hsub :
      (Finset.range N).filter (fun n => a n ≠ 0) ⊆
        (Finset.range N).filter (fun n => ∀ p ∈ F, BadAt p n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    refine ⟨hn.1, fun p hp ⟨h1, h2⟩ => ?_⟩
    exact hn.2 (a_eq_zero_of_exact_prime_dvd (hF p hp).1 (hF p hp).2.1 h1 h2)
  have hper : ∀ n, (∀ p ∈ F, BadAt p n) ↔ (∀ p ∈ F, BadAt p (n % Q)) := by
    intro n
    refine forall₂_congr fun p hp => ?_
    have hp2_dvd : p ^ 2 ∣ Q := Finset.dvd_prod_of_mem (fun x => x ^ 2) hp
    exact badAt_of_modEq ((Nat.mod_modEq n Q).of_dvd hp2_dvd).symm
  have hcard_le :
      ((Finset.range N).filter (fun n => a n ≠ 0)).card ≤
        (N / Q + 1) * ∏ p ∈ F, (p ^ 2 - (p - 1)) := by
    calc
      ((Finset.range N).filter (fun n => a n ≠ 0)).card
          ≤ ((Finset.range N).filter (fun n => ∀ p ∈ F, BadAt p n)).card :=
            Finset.card_le_card hsub
      _ ≤ (N / Q + 1) * ((Finset.range Q).filter (fun n => ∀ p ∈ F, BadAt p n)).card :=
            periodic_filter_card_le hQ_pos _ hper N
      _ = (N / Q + 1) * ∏ p ∈ F, (p ^ 2 - (p - 1)) := by
            rw [card_badAt_prod F hF]
  have hcard_leR :
      (((Finset.range N).filter (fun n => a n ≠ 0)).card : ℝ) ≤
        ((N : ℝ) / (Q : ℝ) + 1) * ((∏ p ∈ F, (p ^ 2 - (p - 1)) : ℕ) : ℝ) := by
    have h1 : (((Finset.range N).filter (fun n => a n ≠ 0)).card : ℝ) ≤
        (((N / Q : ℕ) : ℝ) + 1) * ((∏ p ∈ F, (p ^ 2 - (p - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    have h2 : ((N / Q : ℕ) : ℝ) ≤ (N : ℝ) / (Q : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hQ_pos : (0 : ℝ) < (Q : ℝ))]
      exact_mod_cast Nat.div_mul_le_self N Q
    have h3 : (0 : ℝ) ≤ ((∏ p ∈ F, (p ^ 2 - (p - 1)) : ℕ) : ℝ) := by positivity
    nlinarith
  have hP_le_Q : ((∏ p ∈ F, (p ^ 2 - (p - 1)) : ℕ) : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.sub_le _ _)
  have hQN_lt : (Q : ℝ) / (N : ℝ) < ε / 2 := by
    have hN_gt : 2 * (Q : ℝ) / ε < (N : ℝ) :=
      hN₀.trans_le (by exact_mod_cast (le_max_left N₀ 1).trans hN)
    rw [div_lt_iff₀ hN_pos]
    have hmul := (div_lt_iff₀ hε).mp hN_gt
    linarith
  have hdiv_step :
      (((Finset.range N).filter (fun n => a n ≠ 0)).card : ℝ) / (N : ℝ) ≤
        ((∏ p ∈ F, (p ^ 2 - (p - 1)) : ℕ) : ℝ) / (Q : ℝ) + (Q : ℝ) / (N : ℝ) := by
    rw [div_le_iff₀ hN_pos]
    have hQ_posR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
    have hsimp :
        (((∏ p ∈ F, (p ^ 2 - (p - 1)) : ℕ) : ℝ) / (Q : ℝ) + (Q : ℝ) / (N : ℝ)) * (N : ℝ) =
          ((N : ℝ) / (Q : ℝ)) * ((∏ p ∈ F, (p ^ 2 - (p - 1)) : ℕ) : ℝ) + (Q : ℝ) := by
      field_simp [hQ_posR.ne', hN_pos.ne']
    rw [hsimp]
    linarith
  linarith

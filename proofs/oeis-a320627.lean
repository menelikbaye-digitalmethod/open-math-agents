import OMAStatements.S_oeis_a320627

/-!
# Proof of OEIS A320627: `a(n) % 27 = 1` (even `n > 1`) and `13` (odd `n > 1`)

Using Mattarei's finite binomial identity
`∑_{k=0}^{M-1} C(2k, k) = M * C(2M, M) * ∑_{k=1}^M C(M-1, k-1) * (-3)^(k-1) / (k * C(2k, k))`
together with 3-adic valuation bounds for `k * C(2k, k)` and `∑_{k=1}^s 3^k / (k * C(2k, k))`
derived from the formal power series identity `3 * arcsin y = arcsin(y * (3 - 4*y^2))`
and `3`-adic stability of `C(2 * 3^f, 3^f)` and `C(4 * 3^f, 2 * 3^f) / 3` modulo 27.
-/

open scoped BigOperators
open Finset PowerSeries

namespace OMA.S_oeis_a320627

/-! ## Section 1: Elementary 3-adic divisibility in `ℚ` -/

private def Is3Div (k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), b % 3 ≠ 0 ∧ q * (b : ℚ) = (3 : ℚ) ^ k * (a : ℚ)

private lemma mul_mod_three_ne_zero {b₁ b₂ : ℕ} (h₁ : b₁ % 3 ≠ 0) (h₂ : b₂ % 3 ≠ 0) :
    (b₁ * b₂) % 3 ≠ 0 := by
  have hp : Nat.Prime 3 := by decide
  simp only [ne_eq, ← Nat.dvd_iff_mod_eq_zero] at h₁ h₂ ⊢
  exact mt hp.dvd_mul.mp (not_or.mpr ⟨h₁, h₂⟩)

private lemma is3Div_zero (k : ℕ) : Is3Div k 0 :=
  ⟨0, 1, by decide, by simp⟩

private lemma is3Div_mono {k₁ k₂ : ℕ} {q : ℚ} (h : k₁ ≤ k₂) (hq : Is3Div k₂ q) :
    Is3Div k₁ q := by
  rcases hq with ⟨a, b, hb, hq⟩
  refine ⟨(3 : ℤ) ^ (k₂ - k₁) * a, b, hb, ?_⟩
  rw [hq]
  have hpow : (3 : ℚ) ^ k₂ = (3 : ℚ) ^ k₁ * (3 : ℚ) ^ (k₂ - k₁) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  push_cast [hpow]
  ring

private lemma is3Div_neg {k : ℕ} {q : ℚ} (hq : Is3Div k q) : Is3Div k (-q) := by
  rcases hq with ⟨a, b, hb, hq⟩
  refine ⟨-a, b, hb, ?_⟩
  push_cast
  linarith

private lemma is3Div_add {k : ℕ} {p q : ℚ} (hp : Is3Div k p) (hq : Is3Div k q) :
    Is3Div k (p + q) := by
  rcases hp with ⟨a₁, b₁, hb₁, hp⟩
  rcases hq with ⟨a₂, b₂, hb₂, hq⟩
  refine ⟨a₁ * (b₂ : ℤ) + a₂ * (b₁ : ℤ), b₁ * b₂, mul_mod_three_ne_zero hb₁ hb₂, ?_⟩
  push_cast
  calc
    (p + q) * ((b₁ : ℚ) * (b₂ : ℚ)) = p * (b₁ : ℚ) * (b₂ : ℚ) + q * (b₂ : ℚ) * (b₁ : ℚ) := by
      ring
    _ = (3 : ℚ) ^ k * (a₁ : ℚ) * (b₂ : ℚ) + (3 : ℚ) ^ k * (a₂ : ℚ) * (b₁ : ℚ) := by
      rw [hp, hq]
    _ = (3 : ℚ) ^ k * ((a₁ : ℚ) * (b₂ : ℚ) + (a₂ : ℚ) * (b₁ : ℚ)) := by ring

private lemma is3Div_sub {k : ℕ} {p q : ℚ} (hp : Is3Div k p) (hq : Is3Div k q) :
    Is3Div k (p - q) := by
  rw [sub_eq_add_neg]
  exact is3Div_add hp (is3Div_neg hq)

private lemma is3Div_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (k : ℕ)
    (h : ∀ i ∈ s, Is3Div k (f i)) : Is3Div k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using is3Div_zero k
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact is3Div_add (h a (mem_insert_self a s))
      (ih fun i hi => h i (mem_insert_of_mem hi))

private lemma is3Div_mul {k₁ k₂ : ℕ} {p q : ℚ} (hp : Is3Div k₁ p) (hq : Is3Div k₂ q) :
    Is3Div (k₁ + k₂) (p * q) := by
  rcases hp with ⟨a₁, b₁, hb₁, hp⟩
  rcases hq with ⟨a₂, b₂, hb₂, hq⟩
  refine ⟨a₁ * a₂, b₁ * b₂, mul_mod_three_ne_zero hb₁ hb₂, ?_⟩
  push_cast
  calc
    p * q * ((b₁ : ℚ) * (b₂ : ℚ)) = (p * (b₁ : ℚ)) * (q * (b₂ : ℚ)) := by ring
    _ = ((3 : ℚ) ^ k₁ * (a₁ : ℚ)) * ((3 : ℚ) ^ k₂ * (a₂ : ℚ)) := by rw [hp, hq]
    _ = (3 : ℚ) ^ (k₁ + k₂) * ((a₁ : ℚ) * (a₂ : ℚ)) := by rw [pow_add]; ring

private lemma is3Div_int (z : ℤ) : Is3Div 0 (z : ℚ) :=
  ⟨z, 1, by decide, by simp⟩

private lemma is3Div_nat (n : ℕ) : Is3Div 0 (n : ℚ) :=
  ⟨n, 1, by decide, by simp⟩

private lemma is3Div_three_pow (k : ℕ) : Is3Div k ((3 : ℚ) ^ k) :=
  ⟨1, 1, by decide, by simp⟩

private lemma is3Div_neg_three_pow (k : ℕ) : Is3Div k ((-3 : ℚ) ^ k) := by
  refine ⟨(-1 : ℤ) ^ k, 1, by decide, ?_⟩
  have h : (-3 : ℚ) ^ k = (3 : ℚ) ^ k * (-1 : ℚ) ^ k := by
    rw [← mul_pow]
    ring_nf
  rw [h]
  push_cast
  simp

private lemma is3Div_int_mul_three_pow {k : ℕ} {z : ℤ} (h : (3 : ℤ) ^ k ∣ z) :
    Is3Div k (z : ℚ) := by
  rcases h with ⟨m, rfl⟩
  refine ⟨m, 1, by decide, ?_⟩
  push_cast
  ring

private lemma nat_decomp_three : ∀ d : ℕ, d ≠ 0 → ∃ t u : ℕ, u % 3 ≠ 0 ∧ d = 3 ^ t * u
  | 0, h => absurd rfl h
  | d + 1, hd => by
    by_cases h3 : 3 ∣ d + 1
    · have hq0 : (d + 1) / 3 ≠ 0 := by
        rcases h3 with ⟨q, hq⟩
        omega
      have hlt : (d + 1) / 3 < d + 1 := Nat.div_lt_self (Nat.succ_pos d) (by decide)
      rcases nat_decomp_three ((d + 1) / 3) hq0 with ⟨t, u, hu, hrec⟩
      refine ⟨t + 1, u, hu, ?_⟩
      have hmul : 3 * ((d + 1) / 3) = d + 1 := Nat.mul_div_cancel' h3
      calc
        d + 1 = 3 * ((d + 1) / 3) := hmul.symm
        _ = 3 * (3 ^ t * u) := by rw [hrec]
        _ = 3 ^ (t + 1) * u := by rw [pow_succ']; ring
    · exact ⟨0, d + 1, Nat.dvd_iff_mod_eq_zero.not.mp h3, by ring⟩
termination_by d => d

private lemma is3Div_div_nat {k t : ℕ} {q : ℚ} {d : ℕ}
    (hq : Is3Div (k + t) q) (hd0 : d ≠ 0) (hd : ¬ 3 ^ (t + 1) ∣ d) :
    Is3Div k (q / (d : ℚ)) := by
  rcases nat_decomp_three d hd0 with ⟨m, u, hu, hd_eq⟩
  have hm_le : m ≤ t := by
    by_contra hm_gt
    have hm1 : t + 1 ≤ m := by omega
    exact hd ((Nat.pow_dvd_pow 3 hm1).trans ⟨u, hd_eq⟩)
  have hq' : Is3Div (k + m) q := is3Div_mono (Nat.add_le_add_left hm_le k) hq
  rcases hq' with ⟨a, b, hb, hqb⟩
  refine ⟨a, b * u, mul_mod_three_ne_zero hb hu, ?_⟩
  have hu_ne : (u : ℚ) ≠ 0 := by
    exact_mod_cast (show u ≠ 0 by intro h0; subst h0; simp at hu)
  have hp_ne : (3 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hd_q : (d : ℚ) = (3 : ℚ) ^ m * (u : ℚ) := by exact_mod_cast hd_eq
  calc
    (q / (d : ℚ)) * ((b * u : ℕ) : ℚ)
        = (q * (b : ℚ) * (u : ℚ)) / ((3 : ℚ) ^ m * (u : ℚ)) := by
          rw [hd_q]; push_cast; ring
    _ = (q * (b : ℚ)) / (3 : ℚ) ^ m := mul_div_mul_right (q * (b : ℚ)) ((3 : ℚ) ^ m) hu_ne
    _ = ((3 : ℚ) ^ (k + m) * (a : ℚ)) / (3 : ℚ) ^ m := by rw [hqb]
    _ = (3 : ℚ) ^ k * (a : ℚ) := by
          rw [pow_add, mul_assoc, mul_comm ((3 : ℚ) ^ m) (a : ℚ), ← mul_assoc,
            mul_div_cancel_right₀ _ hp_ne]

private lemma nat_mod_27_of_is3Div {x n r : ℕ} (hr : r < 27)
    (h : Is3Div (n + 3) ((x : ℚ) - (r : ℚ) * (3 : ℚ) ^ n)) :
    x / 3 ^ n % 27 = r := by
  rcases h with ⟨a, b, hb, hq⟩
  have hz : ((x : ℤ) - (r : ℤ) * (3 : ℤ) ^ n) * (b : ℤ) = (3 : ℤ) ^ (n + 3) * a := by
    exact_mod_cast hq
  have hdvd_mul : (3 : ℤ) ^ (n + 3) ∣ ((x : ℤ) - (r : ℤ) * (3 : ℤ) ^ n) * (b : ℤ) :=
    ⟨a, hz⟩
  have hcop3 : Nat.Coprime b 3 := by
    have hp : Nat.Prime 3 := by decide
    exact hp.coprime_iff_not_dvd.mpr (Nat.dvd_iff_mod_eq_zero.not.mpr hb) |>.symm
  have hcop_pow : Nat.Coprime b (3 ^ (n + 3)) := hcop3.pow_right (n + 3)
  have hcop_int : IsCoprime ((3 : ℤ) ^ (n + 3)) (b : ℤ) := by
    simpa using (hcop_pow.symm.isCoprime : IsCoprime ((3 ^ (n + 3) : ℕ) : ℤ) (b : ℤ))
  have hdvd : (3 : ℤ) ^ (n + 3) ∣ (x : ℤ) - (r : ℤ) * (3 : ℤ) ^ n :=
    hcop_int.dvd_of_dvd_mul_right hdvd_mul
  rcases hdvd with ⟨k, hk⟩
  have hx_int : (x : ℤ) = (27 * k + (r : ℤ)) * (3 : ℤ) ^ n := by
    have hpow : (3 : ℤ) ^ (n + 3) = 27 * (3 : ℤ) ^ n := by rw [pow_add]; ring
    calc
      (x : ℤ) = ((x : ℤ) - (r : ℤ) * (3 : ℤ) ^ n) + (r : ℤ) * (3 : ℤ) ^ n := by ring
      _ = (3 : ℤ) ^ (n + 3) * k + (r : ℤ) * (3 : ℤ) ^ n := by rw [hk]
      _ = (27 * k + (r : ℤ)) * (3 : ℤ) ^ n := by rw [hpow]; ring
  have hk_nonneg : 0 ≤ k := by
    by_contra hk_neg
    have hk_le : k ≤ -1 := by omega
    have hpow_pos : (0 : ℤ) < (3 : ℤ) ^ n := pow_pos (by decide) n
    have hneg : (27 * k + (r : ℤ)) * (3 : ℤ) ^ n < 0 := by nlinarith
    omega
  lift k to ℕ using hk_nonneg
  have hx_nat : x = (27 * k + r) * 3 ^ n := by exact_mod_cast hx_int
  rw [hx_nat, Nat.mul_div_left _ (pow_pos (by decide) n), Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt hr]

/-! ## Section 2: 3-adic valuation of `k * C(2k, k)` (Mattarei Lemma 6) -/

private lemma two_mul_add_one_div_le (m d : ℕ) (hd : 0 < d) :
    (2 * m + 1) / d ≤ 2 * (m / d) + 1 := by
  have hlt : m % d < d := Nat.mod_lt m hd
  have hm : m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
  have hbound : 2 * m + 1 < (2 * (m / d) + 2) * d := by
    calc
      2 * m + 1 = 2 * (d * (m / d) + m % d) + 1 := by conv_lhs => rw [hm]
      _ = d * (2 * (m / d)) + 2 * (m % d) + 1 := by ring
      _ < d * (2 * (m / d)) + 2 * d := by omega
      _ = (2 * (m / d) + 2) * d := by ring
  have hdiv : (2 * m + 1) / d < 2 * (m / d) + 2 :=
    (Nat.div_lt_iff_lt_mul hd).mpr hbound
  omega

private lemma mul_choose_mul_factorial_sq (k : ℕ) (hk : 1 ≤ k) :
    k * Nat.choose (2 * k) k * Nat.factorial (k - 1) ^ 2 = 2 * Nat.factorial (2 * k - 1) := by
  have hcho : Nat.choose (2 * k) k * Nat.factorial k * Nat.factorial (2 * k - k) =
      Nat.factorial (2 * k) :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hsub : 2 * k - k = k := by omega
  rw [hsub] at hcho
  have hk_fac : Nat.factorial k = k * Nat.factorial (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.factorial_succ]
  have h2k_fac : Nat.factorial (2 * k) = (2 * k) * Nat.factorial (2 * k - 1) := by
    have h2k_ne : 2 * k ≠ 0 := by omega
    rw [← Nat.mul_factorial_pred h2k_ne]
  have hmul : k * (k * Nat.choose (2 * k) k * Nat.factorial (k - 1) ^ 2) =
      k * (2 * Nat.factorial (2 * k - 1)) := by
    calc
      k * (k * Nat.choose (2 * k) k * Nat.factorial (k - 1) ^ 2)
          = Nat.choose (2 * k) k * (k * Nat.factorial (k - 1)) * (k * Nat.factorial (k - 1)) := by
            ring
      _ = Nat.choose (2 * k) k * Nat.factorial k * Nat.factorial k := by rw [hk_fac]
      _ = Nat.factorial (2 * k) := hcho
      _ = (2 * k) * Nat.factorial (2 * k - 1) := h2k_fac
      _ = k * (2 * Nat.factorial (2 * k - 1)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

private lemma not_pow_three_dvd_mul_choose (k t : ℕ) (hk : 1 ≤ k) (ht : 2 * k - 1 < 3 ^ (t + 1)) :
    ¬ 3 ^ (t + 1) ∣ k * Nat.choose (2 * k) k := by
  intro hdvd
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hne : k * Nat.choose (2 * k) k ≠ 0 :=
    Nat.mul_ne_zero (by omega) (Nat.choose_pos (by omega)).ne'
  have hle_val : t + 1 ≤ padicValNat 3 (k * Nat.choose (2 * k) k) :=
    (padicValNat_dvd_iff_le hne).mp hdvd
  have hfac_eq := mul_choose_mul_factorial_sq k hk
  have hval_eq :
      padicValNat 3 (k * Nat.choose (2 * k) k) + 2 * padicValNat 3 (Nat.factorial (k - 1)) =
        padicValNat 3 (Nat.factorial (2 * k - 1)) := by
    have h1 : padicValNat 3 ((k * Nat.choose (2 * k) k) * Nat.factorial (k - 1) ^ 2) =
        padicValNat 3 (k * Nat.choose (2 * k) k) + 2 * padicValNat 3 (Nat.factorial (k - 1)) := by
      rw [padicValNat.mul hne (pow_ne_zero 2 (Nat.factorial_ne_zero _)),
        padicValNat.pow (Nat.factorial (k - 1)) 2]
    have h2 : padicValNat 3 (2 * Nat.factorial (2 * k - 1)) =
        padicValNat 3 (Nat.factorial (2 * k - 1)) := by
      rw [padicValNat.mul (by decide) (Nat.factorial_ne_zero _)]
      have hval2 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      omega
    linarith [congrArg (padicValNat 3) hfac_eq, h1, h2]
  have hlog2 : Nat.log 3 (2 * k - 1) < t + 1 := by
    by_cases h0 : 2 * k - 1 = 0
    · simp [h0]
    · exact (Nat.log_lt_iff_lt_pow (by decide) h0).mpr ht
  have hlog1 : Nat.log 3 (k - 1) < t + 1 := by
    by_cases h0 : k - 1 = 0
    · simp [h0]
    · exact (Nat.log_lt_iff_lt_pow (by decide) h0).mpr (by omega)
  have hleg2 : padicValNat 3 (Nat.factorial (2 * k - 1)) =
      ∑ i ∈ Ico 1 (t + 1), (2 * k - 1) / 3 ^ i :=
    padicValNat_factorial (p := 3) hlog2
  have hleg1 : padicValNat 3 (Nat.factorial (k - 1)) =
      ∑ i ∈ Ico 1 (t + 1), (k - 1) / 3 ^ i :=
    padicValNat_factorial (p := 3) hlog1
  have hterm : ∀ i ∈ Ico 1 (t + 1), (2 * k - 1) / 3 ^ i ≤ 2 * ((k - 1) / 3 ^ i) + 1 := by
    intro i _
    have h2k1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    rw [h2k1]
    exact two_mul_add_one_div_le (k - 1) (3 ^ i) (pow_pos (by decide) i)
  have hsum_le : ∑ i ∈ Ico 1 (t + 1), (2 * k - 1) / 3 ^ i ≤
      ∑ i ∈ Ico 1 (t + 1), (2 * ((k - 1) / 3 ^ i) + 1) := sum_le_sum hterm
  have hsum_split : ∑ i ∈ Ico 1 (t + 1), (2 * ((k - 1) / 3 ^ i) + 1) =
      2 * (∑ i ∈ Ico 1 (t + 1), (k - 1) / 3 ^ i) + t := by
    rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, smul_eq_mul]
    omega
  omega

/-! ## Section 3: Mattarei's finite binomial identity (Equation 3) -/

private lemma succ_mul_choose_two_succ (n : ℕ) :
    (n + 1) * Nat.choose (2 * n + 2) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
  have h1 : (2 * n + 2) * Nat.choose (2 * n + 1) n = Nat.choose (2 * n + 2) (n + 1) * (n + 1) :=
    Nat.add_one_mul_choose_eq (2 * n + 1) n
  have h2 : Nat.choose (2 * n) n * (2 * n + 1) = Nat.choose (2 * n + 1) n * (2 * n + 1 - n) :=
    Nat.choose_mul_succ_eq (2 * n) n
  have hsub : 2 * n + 1 - n = n + 1 := by omega
  rw [hsub] at h2
  have hn1 : n + 1 ≠ 0 := by omega
  have hmul : (n + 1) * ((n + 1) * Nat.choose (2 * n + 2) (n + 1)) =
      (n + 1) * (2 * (2 * n + 1) * Nat.choose (2 * n) n) := by
    calc
      (n + 1) * ((n + 1) * Nat.choose (2 * n + 2) (n + 1))
          = (n + 1) * (Nat.choose (2 * n + 2) (n + 1) * (n + 1)) := by ring
      _ = (n + 1) * ((2 * n + 2) * Nat.choose (2 * n + 1) n) := by rw [← h1]
      _ = 2 * (n + 1) * (Nat.choose (2 * n + 1) n * (n + 1)) := by ring
      _ = 2 * (n + 1) * (Nat.choose (2 * n) n * (2 * n + 1)) := by rw [h2]
      _ = (n + 1) * (2 * (2 * n + 1) * Nat.choose (2 * n) n) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

private lemma pred_choose_pred_mul (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n + 1) :
    n * Nat.choose (n - 1) (k - 1) = (n + 1 - k) * Nat.choose n (k - 1) := by
  by_cases hkn : k = n + 1
  · subst hkn
    have hlt : n - 1 < n := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  · have hn_eq : n - 1 + 1 = n := by omega
    have h := Nat.choose_mul_succ_eq (n - 1) (k - 1)
    rw [hn_eq] at h
    have hsub : n - (k - 1) = n + 1 - k := by omega
    rw [hsub] at h
    linarith

private lemma choose_right_succ_mul (n k : ℕ) (hk : 1 ≤ k) :
    k * Nat.choose n k = (n + 1 - k) * Nat.choose n (k - 1) := by
  have hk_eq : k - 1 + 1 = k := by omega
  have h := Nat.choose_succ_right_eq n (k - 1)
  rw [hk_eq] at h
  have hsub : n - (k - 1) = n + 1 - k := by omega
  rw [hsub] at h
  linarith

private lemma mattarei_rhs_step (n : ℕ) :
    ((n + 1 : ℕ) : ℚ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) *
        (∑ k ∈ Icc 1 (n + 1),
          (Nat.choose n (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
            ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) -
      (n : ℚ) * (Nat.choose (2 * n) n : ℚ) *
        (∑ k ∈ Icc 1 n,
          (Nat.choose (n - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
            ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) =
      (Nat.choose (2 * n) n : ℚ) := by
  by_cases hn0 : n = 0
  · subst hn0
    norm_num [Icc_self]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let F : ℕ → ℚ := fun k =>
    (Nat.choose n k : ℚ) * (-3 : ℚ) ^ k / (Nat.choose (2 * k) k : ℚ)
  have hF_step : ∀ k ∈ Icc 1 (n + 1),
      F (k - 1) - F k =
        ((3 * n + k + 1 : ℕ) : ℚ) * (Nat.choose n (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
          ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
    intro k hk
    rw [mem_Icc] at hk
    have hk1 : 1 ≤ k := hk.1
    have hk2 : k ≤ n + 1 := hk.2
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc2k_ne : (Nat.choose (2 * k) k : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hc2km_ne : (Nat.choose (2 * (k - 1)) (k - 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hc2k_rel : (k : ℚ) * (Nat.choose (2 * k) k : ℚ) =
        2 * (2 * (k : ℚ) - 1) * (Nat.choose (2 * (k - 1)) (k - 1) : ℚ) := by
      have hnat := succ_mul_choose_two_succ (k - 1)
      have h2k : 2 * (k - 1) + 2 = 2 * k := by omega
      have h2k1 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
      have hk_eq : k - 1 + 1 = k := by omega
      rw [h2k, h2k1, hk_eq] at hnat
      have hq : (k : ℚ) * (Nat.choose (2 * k) k : ℚ) =
          (2 * ((2 * k - 1 : ℕ) : ℚ)) * (Nat.choose (2 * (k - 1)) (k - 1) : ℚ) := by
        exact_mod_cast hnat
      rw [hq]
      have hk1q : (1 : ℚ) ≤ 2 * (k : ℚ) := by
        have : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
        linarith
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
      push_cast
      ring
    have hcn_rel : (k : ℚ) * (Nat.choose n k : ℚ) =
        ((n + 1 - k : ℕ) : ℚ) * (Nat.choose n (k - 1) : ℚ) := by
      exact_mod_cast choose_right_succ_mul n k hk1
    have hsub_nk : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - (k : ℚ) := by
      rw [Nat.cast_sub hk2]
      push_cast
      ring
    have hpow_k : (-3 : ℚ) ^ k = (-3 : ℚ) * (-3 : ℚ) ^ (k - 1) := by
      have hk_eq : k - 1 + 1 = k := by omega
      conv_lhs => rw [← hk_eq, pow_succ']
    dsimp only [F]
    have hF1 : (Nat.choose n (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
          (Nat.choose (2 * (k - 1)) (k - 1) : ℚ) =
        2 * (2 * (k : ℚ) - 1) * (Nat.choose n (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
          ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
      field_simp [hk_ne, hc2k_ne, hc2km_ne]
      calc
        (Nat.choose n (k - 1) : ℚ) * (k : ℚ) * (Nat.choose (2 * k) k : ℚ)
            = (Nat.choose n (k - 1) : ℚ) * ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by ring
        _ = (Nat.choose n (k - 1) : ℚ) *
              (2 * (2 * (k : ℚ) - 1) * (Nat.choose (2 * (k - 1)) (k - 1) : ℚ)) := by
            rw [hc2k_rel]
        _ = (Nat.choose n (k - 1) : ℚ) * (Nat.choose (2 * (k - 1)) (k - 1) : ℚ) *
              2 * (2 * (k : ℚ) - 1) := by ring
    have hF2 : (Nat.choose n k : ℚ) * (-3 : ℚ) ^ k / (Nat.choose (2 * k) k : ℚ) =
        -3 * ((n : ℚ) + 1 - (k : ℚ)) * (Nat.choose n (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
          ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
      have hcn_q : (k : ℚ) * (Nat.choose n k : ℚ) =
          ((n : ℚ) + 1 - (k : ℚ)) * (Nat.choose n (k - 1) : ℚ) := by
        rw [hcn_rel, hsub_nk]
      rw [eq_div_iff (mul_ne_zero hk_ne hc2k_ne), div_mul_eq_mul_div, div_eq_iff hc2k_ne, hpow_k]
      calc
        (Nat.choose n k : ℚ) * (-3 * (-3 : ℚ) ^ (k - 1)) *
              ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))
            = ((k : ℚ) * (Nat.choose n k : ℚ)) * (-3 * (-3 : ℚ) ^ (k - 1)) *
                (Nat.choose (2 * k) k : ℚ) := by ring
        _ = (((n : ℚ) + 1 - (k : ℚ)) * (Nat.choose n (k - 1) : ℚ)) *
              (-3 * (-3 : ℚ) ^ (k - 1)) * (Nat.choose (2 * k) k : ℚ) := by rw [hcn_q]
        _ = -3 * ((n : ℚ) + 1 - (k : ℚ)) * (Nat.choose n (k - 1) : ℚ) *
              (-3 : ℚ) ^ (k - 1) * (Nat.choose (2 * k) k : ℚ) := by ring
    rw [hF1, hF2]
    push_cast
    ring
  have htele : ∑ k ∈ Icc 1 (n + 1), (F (k - 1) - F k) = F 0 - F (n + 1) := by
    have hshift : ∑ k ∈ Icc 1 (n + 1), (F (k - 1) - F k) =
        ∑ k ∈ range (n + 1), (F k - F (k + 1)) := by
      change ∑ k ∈ Ico (0 + 1) (n + 1 + 1), (F (k - 1) - F k) =
        ∑ k ∈ range (n + 1), (F k - F (k + 1))
      rw [← sum_Ico_add' (fun k => F (k - 1) - F k) 0 (n + 1) 1, Nat.Ico_zero_eq_range]
      refine sum_congr rfl fun k _ => by simp
    rw [hshift, sum_range_sub' F (n + 1)]
  have hF0 : F 0 = 1 := by simp [F]
  have hFn1 : F (n + 1) = 0 := by simp [F, Nat.choose_succ_self]
  have hsum_F : ∑ k ∈ Icc 1 (n + 1),
      ((3 * n + k + 1 : ℕ) : ℚ) * (Nat.choose n (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
        ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) = 1 := by
    calc
      _ = ∑ k ∈ Icc 1 (n + 1), (F (k - 1) - F k) := by
          refine sum_congr rfl fun k hk => (hF_step k hk).symm
      _ = 1 := by rw [htele, hF0, hFn1, sub_zero]
  have hLHS_eq :
      ((n + 1 : ℕ) : ℚ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) *
          (∑ k ∈ Icc 1 (n + 1),
            (Nat.choose n (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
              ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) -
        (n : ℚ) * (Nat.choose (2 * n) n : ℚ) *
          (∑ k ∈ Icc 1 n,
            (Nat.choose (n - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
              ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) =
      (Nat.choose (2 * n) n : ℚ) *
        ∑ k ∈ Icc 1 (n + 1),
          ((3 * n + k + 1 : ℕ) : ℚ) * (Nat.choose n (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
            ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
    have hc2n1 : ((n + 1 : ℕ) : ℚ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) =
        2 * (2 * (n : ℚ) + 1) * (Nat.choose (2 * n) n : ℚ) := by
      have h := succ_mul_choose_two_succ n
      have h2n : 2 * (n + 1) = 2 * n + 2 := by ring
      rw [h2n]
      exact_mod_cast h
    have hsum_ext : ∑ k ∈ Icc 1 n,
          (Nat.choose (n - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
            ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) =
        ∑ k ∈ Icc 1 (n + 1),
          (Nat.choose (n - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
            ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
      have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
        ext x
        simp only [mem_insert, mem_Icc]
        omega
      have hnot : n + 1 ∉ Icc 1 n := by
        simp only [mem_Icc]
        omega
      rw [hIcc, sum_insert hnot]
      have hlast : (Nat.choose (n - 1) n : ℚ) = 0 := by
        simp [Nat.choose_eq_zero_of_lt (by omega : n - 1 < n)]
      simp only [Nat.add_sub_cancel, hlast, Nat.cast_zero, zero_mul, zero_div, zero_add]
    rw [hc2n1, hsum_ext, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    have hpred : (n : ℚ) * (Nat.choose (n - 1) (k - 1) : ℚ) =
        ((n : ℚ) + 1 - (k : ℚ)) * (Nat.choose n (k - 1) : ℚ) := by
      have hnat := pred_choose_pred_mul n k hn hk.1 hk.2
      have hq : (n : ℚ) * (Nat.choose (n - 1) (k - 1) : ℚ) =
          ((n + 1 - k : ℕ) : ℚ) * (Nat.choose n (k - 1) : ℚ) := by exact_mod_cast hnat
      rw [hq, Nat.cast_sub hk.2]
      push_cast
      ring
    calc
      2 * (2 * (n : ℚ) + 1) * (Nat.choose (2 * n) n : ℚ) *
            ((Nat.choose n (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
              ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) -
          (n : ℚ) * (Nat.choose (2 * n) n : ℚ) *
            ((Nat.choose (n - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
              ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)))
          = (Nat.choose (2 * n) n : ℚ) *
              ((2 * (2 * (n : ℚ) + 1) * (Nat.choose n (k - 1) : ℚ) -
                (n : ℚ) * (Nat.choose (n - 1) (k - 1) : ℚ)) * (-3 : ℚ) ^ (k - 1) /
                ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) := by ring
      _ = (Nat.choose (2 * n) n : ℚ) *
              (((3 * n + k + 1 : ℕ) : ℚ) * (Nat.choose n (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
                ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) := by
            rw [hpred]
            push_cast
            ring
  rw [hLHS_eq, hsum_F, mul_one]

private lemma mattarei_identity (M : ℕ) :
    (∑ k ∈ range M, (Nat.choose (2 * k) k : ℚ)) =
      (M : ℚ) * (Nat.choose (2 * M) M : ℚ) *
        ∑ k ∈ Icc 1 M,
          (Nat.choose (M - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
            ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
  induction M with
  | zero => simp
  | @succ n ih =>
    rw [sum_range_succ, ih]
    have hstep := mattarei_rhs_step n
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hstep ⊢
    linarith [hstep]

/-! ## Section 4: Mattarei's Lemma 9 via `PowerSeries ℚ` -/

private noncomputable def S_ps : PowerSeries ℚ :=
  mk fun n =>
    if n % 2 = 0 then (Nat.choose n (n / 2) : ℚ) / (4 : ℚ) ^ (n / 2) else 0

private noncomputable def L_ps : PowerSeries ℚ :=
  mk fun n =>
    if n % 2 = 1 then
      (Nat.choose (n - 1) ((n - 1) / 2) : ℚ) / ((4 : ℚ) ^ ((n - 1) / 2) * (n : ℚ))
    else 0

private lemma coeff_S_ps_even (k : ℕ) :
    coeff (2 * k) S_ps = (Nat.choose (2 * k) k : ℚ) / (4 : ℚ) ^ k := by
  simp [S_ps]

private lemma coeff_S_ps_odd (k : ℕ) : coeff (2 * k + 1) S_ps = 0 := by
  simp [S_ps]

private lemma S_ps_ode :
    (1 - X ^ 2) * derivative ℚ S_ps = X * S_ps := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul',
    ← pow_one X, coeff_X_pow_mul']
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by ring
    rw [coeff_derivative, h2k, coeff_S_ps_odd k, zero_mul, zero_sub]
    have hR : (if 1 ≤ 2 * k then coeff (2 * k - 1) S_ps else 0) = 0 := by
      split_ifs with h1
      · rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, coeff_S_ps_odd]
      · rfl
    have hL2 : (if 2 ≤ 2 * k then
        coeff (2 * k - 2) (derivative ℚ S_ps) else 0) = 0 := by
      split_ifs with h2
      · rw [coeff_derivative, show 2 * k - 2 + 1 = 2 * (k - 1) + 1 by omega,
          coeff_S_ps_odd, zero_mul]
      · rfl
    rw [hR, hL2, neg_zero]
  · rw [if_pos (by omega : 1 ≤ 2 * k + 1), show 2 * k + 1 - 1 = 2 * k by omega, coeff_S_ps_even]
    by_cases hk0 : k = 0
    · subst hk0
      simp [coeff_derivative, S_ps]
      norm_num
    · rw [if_pos (by omega : 2 ≤ 2 * k + 1), coeff_derivative,
        coeff_derivative]
      have hsub1 : 2 * k + 1 - 2 = 2 * (k - 1) + 1 := by omega
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hsub1,
        show 2 * (k - 1) + 1 + 1 = 2 * k by omega, coeff_S_ps_even, coeff_S_ps_even]
      have hcho : ((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) =
          2 * (2 * (k : ℚ) + 1) * (Nat.choose (2 * k) k : ℚ) := by
        exact_mod_cast succ_mul_choose_two_succ k
      have hk1 : ((2 * k + 1 : ℕ) : ℚ) + 1 = 2 * ((k + 1 : ℕ) : ℚ) := by push_cast; ring
      have h4 : (4 : ℚ) ^ (k + 1) = 4 * (4 : ℚ) ^ k := pow_succ' 4 k
      rw [hk1, h4]
      field_simp
      have h2k_cast : ((2 * (k - 1) + 1 : ℕ) : ℚ) + 1 = 2 * (k : ℚ) := by
        have hk1_nat : 1 ≤ k := Nat.pos_of_ne_zero hk0
        zify [hk1_nat]
        ring
      rw [h2k_cast]
      linarith [hcho]

private lemma S_ps_sq_mul : S_ps ^ 2 * (1 - X ^ 2) = 1 := by
  apply derivative.ext
  · rw [derivative_one, Derivation.leibniz, derivative_pow, pow_one,
      map_sub, derivative_one, derivative_pow, pow_one, zero_sub,
      derivative_X, mul_one, smul_eq_mul, smul_eq_mul]
    calc
      S_ps ^ 2 * -(2 * X) +
            (1 - X ^ 2) * (2 * S_ps * derivative ℚ S_ps)
          = -2 * X * S_ps ^ 2 +
              2 * S_ps * ((1 - X ^ 2) * derivative ℚ S_ps) := by ring
      _ = -2 * X * S_ps ^ 2 + 2 * S_ps * (X * S_ps) := by rw [S_ps_ode]
      _ = 0 := by ring
  · simp only [map_mul, map_pow, map_sub, map_one, constantCoeff_X,
      ← coeff_zero_eq_constantCoeff, S_ps]
    norm_num

private lemma L_ps_derivative : derivative ℚ L_ps = S_ps := by
  ext n
  rw [coeff_derivative]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk_eq : k + k = 2 * k := by ring
    have hodd : (2 * k + 1) % 2 = 1 := by omega
    rw [hk_eq, coeff_S_ps_even, show 2 * k + 1 = 2 * k + 1 from rfl]
    simp only [L_ps, coeff_mk, hodd, ↓reduceIte, Nat.add_sub_cancel]
    have hdiv : (2 * k) / 2 = k := by omega
    rw [hdiv]
    have hne : (2 * k + 1 : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  · have hev : (2 * k + 1 + 1) % 2 = 0 := by omega
    simp [L_ps, S_ps, hev]

private lemma three_mul_L_ps :
    L_ps.subst (3 * X - 4 * X ^ 3) = 3 * L_ps := by
  let z : PowerSeries ℚ := 3 * X - 4 * X ^ 3
  have hz_cc : constantCoeff z = 0 := by simp [z]
  have hz : HasSubst z := HasSubst.of_constantCoeff_zero' hz_cc
  have hS_sq :
      (S_ps.subst z * (1 - 4 * X ^ 2)) ^ 2 * (1 - X ^ 2) = 1 := by
    have hsub := congrArg (subst z) S_ps_sq_mul
    rw [subst_mul hz, subst_pow hz, subst_sub hz,
      subst_pow hz, subst_X hz] at hsub
    have h1_sub : (1 : PowerSeries ℚ).subst z = 1 := by
      simpa using subst_C (S := ℚ) (a := z) (1 : ℚ)
    rw [h1_sub] at hsub
    have hpoly : 1 - z ^ 2 = (1 - 4 * X ^ 2) ^ 2 * (1 - X ^ 2) := by
      dsimp only [z]; ring
    rw [hpoly] at hsub
    calc
      (S_ps.subst z * (1 - 4 * X ^ 2)) ^ 2 * (1 - X ^ 2)
          = (S_ps.subst z) ^ 2 * ((1 - 4 * X ^ 2) ^ 2 * (1 - X ^ 2)) := by
            ring
      _ = 1 := hsub
  have hdiff_sq :
      ((S_ps.subst z * (1 - 4 * X ^ 2)) ^ 2 - S_ps ^ 2) * (1 - X ^ 2) = 0 := by
    rw [sub_mul, hS_sq, S_ps_sq_mul, sub_self]
  have h1X_ne : (1 - X ^ 2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  have hsq_eq : (S_ps.subst z * (1 - 4 * X ^ 2)) ^ 2 = S_ps ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff_sq).resolve_right h1X_ne)
  have hprod_zero :
      (S_ps.subst z * (1 - 4 * X ^ 2) - S_ps) *
        (S_ps.subst z * (1 - 4 * X ^ 2) + S_ps) = 0 := by
    calc
      (S_ps.subst z * (1 - 4 * X ^ 2) - S_ps) *
          (S_ps.subst z * (1 - 4 * X ^ 2) + S_ps)
          = (S_ps.subst z * (1 - 4 * X ^ 2)) ^ 2 - S_ps ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq_eq
  have hSz : constantCoeff (S_ps.subst z) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_subst' hz]
    have h0 : ∀ d, d ≠ 0 → coeff 0 (z ^ d) = 0 := by
      intro d hd
      rw [coeff_zero_eq_constantCoeff, map_pow, hz_cc, zero_pow hd]
    have hf : finsum (fun d => coeff d S_ps • coeff 0 (z ^ d)) =
        coeff 0 S_ps • coeff 0 (z ^ 0) := by
      apply finsum_eq_single _ 0
      intro d hd
      rw [h0 d hd, smul_zero]
    rw [hf]
    simp [S_ps]
  have hS0 : constantCoeff S_ps = 1 := by
    rw [← coeff_zero_eq_constantCoeff]
    have h0 : coeff (2 * 0) S_ps = (Nat.choose 0 0 : ℚ) / (4 : ℚ) ^ 0 :=
      coeff_S_ps_even 0
    simpa using h0
  have hsum_ne : S_ps.subst z * (1 - 4 * X ^ 2) + S_ps ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp only [map_add, map_mul, map_sub, map_one, map_pow, constantCoeff_X,
      hSz, hS0] at hc
    norm_num at hc
  have hS_eq : S_ps.subst z * (1 - 4 * X ^ 2) = S_ps :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod_zero).resolve_right hsum_ne)
  apply derivative.ext
  · rw [derivative_subst hz, L_ps_derivative]
    have hz_deriv : derivative ℚ z = 3 * (1 - 4 * X ^ 2) := by
      dsimp only [z]
      rw [show (3 : PowerSeries ℚ) * X = C 3 * X from rfl,
        show (4 : PowerSeries ℚ) * X ^ 3 = C 4 * X ^ 3 from rfl]
      simp only [map_sub, Derivation.leibniz, derivative_C,
        derivative_pow, derivative_X, smul_zero, add_zero,
        smul_eq_mul, mul_one]
      have h3c : (C 3 : PowerSeries ℚ) = 3 := rfl
      have h4c : (C 4 : PowerSeries ℚ) = 4 := rfl
      rw [h3c, h4c]
      ring
    rw [hz_deriv]
    have hD3L : derivative ℚ (3 * L_ps) = 3 * S_ps := by
      rw [show (3 : PowerSeries ℚ) = C 3 from rfl,
        Derivation.leibniz, derivative_C, smul_zero, add_zero, L_ps_derivative,
        smul_eq_mul]
    rw [hD3L]
    calc
      S_ps.subst z * (3 * (1 - 4 * X ^ 2))
          = 3 * (S_ps.subst z * (1 - 4 * X ^ 2)) := by ring
      _ = 3 * S_ps := by rw [hS_eq]
  · have hc0 : coeff 0 L_ps = 0 := by simp [L_ps]
    have hLz0 : constantCoeff (L_ps.subst z) = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_subst' hz]
      apply finsum_eq_zero_of_forall_eq_zero
      intro d
      by_cases hd0 : d = 0
      · subst hd0
        rw [hc0, zero_smul]
      · have : coeff 0 (z ^ d) = 0 := by
          rw [coeff_zero_eq_constantCoeff, map_pow, hz_cc, zero_pow hd0]
        rw [this, smul_zero]
    have hL0 : constantCoeff (3 * L_ps) = 0 := by
      rw [← coeff_zero_eq_constantCoeff,
        show (3 : PowerSeries ℚ) = C 3 from rfl, coeff_C_mul, hc0,
        mul_zero]
    rw [hLz0, hL0]

private noncomputable def A_ps : PowerSeries ℚ :=
  2 * X * S_ps * L_ps

private lemma A_ps_ode :
    X * (1 - X ^ 2) * derivative ℚ A_ps =
      A_ps + 2 * X ^ 2 := by
  have hD : derivative ℚ A_ps =
      2 * S_ps * L_ps + 2 * X * derivative ℚ S_ps * L_ps +
        2 * X * S_ps ^ 2 := by
    dsimp only [A_ps]
    rw [Derivation.leibniz, L_ps_derivative, smul_eq_mul]
    rw [(derivative ℚ).leibniz (2 * X) S_ps, smul_eq_mul, smul_eq_mul]
    have h2X : derivative ℚ (2 * X) = 2 := by
      rw [show (2 : PowerSeries ℚ) = C 2 from rfl,
        Derivation.leibniz, derivative_C, derivative_X, smul_zero,
        add_zero, smul_eq_mul, mul_one]
    rw [h2X]
    ring
  rw [hD]
  calc
    X * (1 - X ^ 2) *
        (2 * S_ps * L_ps + 2 * X * derivative ℚ S_ps * L_ps +
          2 * X * S_ps ^ 2)
        = 2 * X * (1 - X ^ 2) * S_ps * L_ps +
            2 * X ^ 2 * ((1 - X ^ 2) * derivative ℚ S_ps) * L_ps +
            2 * X ^ 2 * (S_ps ^ 2 * (1 - X ^ 2)) := by ring
    _ = 2 * X * (1 - X ^ 2) * S_ps * L_ps +
            2 * X ^ 2 * (X * S_ps) * L_ps +
            2 * X ^ 2 * 1 := by rw [S_ps_ode, S_ps_sq_mul]
    _ = 2 * X * S_ps * L_ps + 2 * X ^ 2 := by ring

private lemma coeff_A_ps_zero : coeff 0 A_ps = 0 := by
  simp [A_ps, mul_assoc, coeff_zero_eq_constantCoeff]

private lemma coeff_A_ps_even (k : ℕ) (hk : 1 ≤ k) :
    coeff (2 * k) A_ps = (4 : ℚ) ^ k / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
  induction k with
  | zero => omega
  | @succ k ih =>
    have hcoeff := congrArg (coeff (2 * k + 2)) A_ps_ode
    have hL : coeff (2 * k + 2)
        (X * (1 - X ^ 2) * derivative ℚ A_ps) =
        ((2 * k + 2 : ℕ) : ℚ) * coeff (2 * k + 2) A_ps -
          ((2 * k : ℕ) : ℚ) * coeff (2 * k) A_ps := by
      have hpoly : X * (1 - X ^ 2) * derivative ℚ A_ps =
          X ^ 1 * derivative ℚ A_ps -
            X ^ 3 * derivative ℚ A_ps := by ring
      rw [hpoly, map_sub, coeff_X_pow_mul', coeff_X_pow_mul']
      rw [if_pos (by omega : 1 ≤ 2 * k + 2), coeff_derivative]
      have h2k1 : 2 * k + 2 - 1 = 2 * k + 1 := by omega
      rw [h2k1, show 2 * k + 1 + 1 = 2 * k + 2 by ring]
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_neg (by omega : ¬ 3 ≤ 2 * 0 + 2)]
        push_cast
        ring
      · rw [if_pos (by omega : 3 ≤ 2 * k + 2)]
        have hsub : 2 * k + 2 - 3 = 2 * k - 1 := by omega
        rw [hsub, coeff_derivative]
        have hsub1 : 2 * k - 1 + 1 = 2 * k := by omega
        rw [hsub1, Nat.cast_sub (by omega : 1 ≤ 2 * k)]
        push_cast
        ring
    have hR : coeff (2 * k + 2) (A_ps + 2 * X ^ 2) =
        coeff (2 * k + 2) A_ps + if k = 0 then 2 else 0 := by
      rw [map_add]
      congr 1
      have hm : (2 * X ^ 2 : PowerSeries ℚ) = monomial 2 (2 : ℚ) := by
        rw [monomial_eq_C_mul_X_pow]; rfl
      rw [hm, coeff_monomial]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hne : 2 * k + 2 ≠ 2 := by omega
        simp [hk0, hne]
    rw [hL, hR] at hcoeff
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, Nat.cast_zero, zero_mul, sub_zero] at hcoeff
      have hval : coeff 2 A_ps = 2 := by
        push_cast at hcoeff
        linarith
      norm_num [hval]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      simp only [hk0, ↓reduceIte, add_zero] at hcoeff
      have hk_rec : (2 * (k : ℚ) + 1) * coeff (2 * k + 2) A_ps =
          (2 * (k : ℚ)) * coeff (2 * k) A_ps := by
        push_cast at hcoeff
        linarith
      rw [ih hk1] at hk_rec
      have hcho := succ_mul_choose_two_succ k
      have hcho_q : ((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) =
          2 * (2 * (k : ℚ) + 1) * (Nat.choose (2 * k) k : ℚ) := by
        have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [h2]
        exact_mod_cast hcho
      have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      have hk1_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc2k_ne : (Nat.choose (2 * k) k : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hc2k1_ne : (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have h4_eq : (4 : ℚ) ^ (k + 1) = 4 * (4 : ℚ) ^ k := pow_succ' 4 k
      have hLHS : coeff (2 * (k + 1)) A_ps *
            (((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ)) = (4 : ℚ) ^ (k + 1) := by
        rw [hcho_q, show 2 * (k + 1) = 2 * k + 2 by ring]
        calc
          coeff (2 * k + 2) A_ps *
                (2 * (2 * (k : ℚ) + 1) * (Nat.choose (2 * k) k : ℚ))
              = 2 * (Nat.choose (2 * k) k : ℚ) *
                  ((2 * (k : ℚ) + 1) * coeff (2 * k + 2) A_ps) := by ring
          _ = 2 * (Nat.choose (2 * k) k : ℚ) *
                ((2 * (k : ℚ)) * ((4 : ℚ) ^ k / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)))) := by
              rw [hk_rec]
          _ = 4 * (4 : ℚ) ^ k := by
              field_simp [hk_ne, hc2k_ne]
              ring
          _ = (4 : ℚ) ^ (k + 1) := h4_eq.symm
      rw [eq_div_iff (mul_ne_zero hk1_ne hc2k1_ne)]
      linarith

private lemma L_sum_odd_eq (s : ℕ) (f : ℕ → ℚ) :
    (∑ d ∈ range (2 * s + 1),
      if d % 2 = 1 then
        (Nat.choose (d - 1) ((d - 1) / 2) : ℚ) / ((4 : ℚ) ^ ((d - 1) / 2) * (d : ℚ)) * f d
      else 0) =
    ∑ m ∈ range s,
      (Nat.choose (2 * m) m : ℚ) / ((4 : ℚ) ^ m * ((2 * m + 1 : ℕ) : ℚ)) * f (2 * m + 1) := by
  induction s with
  | zero => simp
  | @succ s' ihs =>
    rw [show 2 * (s' + 1) + 1 = (2 * s' + 1) + 1 + 1 by ring]
    conv_lhs => rw [sum_range_succ, sum_range_succ]
    conv_rhs => rw [sum_range_succ]
    rw [ihs]
    have h1 : (2 * s' + 1) % 2 = 1 := by omega
    have h2 : (2 * s' + 1 + 1) % 2 = 0 := by omega
    have hsub : 2 * s' + 1 - 1 = 2 * s' := by omega
    have hdiv : (2 * s') / 2 = s' := by omega
    simp only [h1, ↓reduceIte, h2, hsub, hdiv]
    push_cast
    ring

private lemma coeff_three_mul_A_ps_eq_fin (s k : ℕ) (hk : k ≤ s) :
    coeff (2 * k) (3 * A_ps) =
      coeff (2 * k)
        (∑ m ∈ range s, ∑ j ∈ range (s + 1), ∑ r ∈ range (2 * m + 2),
          C
            ((Nat.choose (2 * m) m : ℚ) / ((4 : ℚ) ^ m * ((2 * m + 1 : ℕ) : ℚ)) *
              (2 * (Nat.choose (2 * j) j : ℚ) / (4 : ℚ) ^ j) *
              (Nat.choose (2 * m + 1) r : ℚ) * (3 : ℚ) ^ (2 * m + 1 - r) * (-4 : ℚ) ^ r) *
            X ^ (2 * (j + m + 1 + r))) := by
  let z : PowerSeries ℚ := X * (3 - 4 * X ^ 2)
  have hz_eq : z = 3 * X - 4 * X ^ 3 := by dsimp only [z]; ring
  have hz_cc : constantCoeff z = 0 := by simp [z]
  have hz : HasSubst z := HasSubst.of_constantCoeff_zero' hz_cc
  have hA3 : 3 * A_ps = 2 * X * S_ps * (L_ps.subst z) := by
    calc
      3 * A_ps = 2 * X * S_ps * (3 * L_ps) := by dsimp only [A_ps]; ring
      _ = 2 * X * S_ps * (L_ps.subst z) := by
          rw [hz_eq, three_mul_L_ps]
  let S_fin : PowerSeries ℚ := ∑ j ∈ range (s + 1),
    C ((Nat.choose (2 * j) j : ℚ) / (4 : ℚ) ^ j) * X ^ (2 * j)
  let L_fin : PowerSeries ℚ := ∑ m ∈ range s,
    C ((Nat.choose (2 * m) m : ℚ) / ((4 : ℚ) ^ m * ((2 * m + 1 : ℕ) : ℚ))) *
      z ^ (2 * m + 1)
  have hS_agree : ∀ i ≤ 2 * s, coeff i S_ps = coeff i S_fin := by
    intro i hi
    rw [map_sum]
    simp only [coeff_C_mul_X_pow]
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hj_le : j ≤ s := by omega
      have hjj : j + j = 2 * j := by ring
      rw [hjj, coeff_S_ps_even]
      rw [sum_eq_single j]
      · simp
      · intro j' _ hne
        split_ifs with h
        · omega
        · rfl
      · intro hj_not
        exfalso
        exact hj_not (mem_range.mpr (by omega))
    · rw [coeff_S_ps_odd]
      symm
      apply sum_eq_zero
      intro j' _
      split_ifs with h
      · omega
      · rfl
  have hz_pow_zero : ∀ d i, i < d → coeff i (z ^ d) = 0 := by
    intro d i hid
    have hzd : z ^ d = X ^ d * (3 - 4 * X ^ 2) ^ d := by
      dsimp only [z]; rw [mul_pow]
    rw [hzd, coeff_X_pow_mul', if_neg (Nat.not_le.mpr hid)]
  have hL_agree : ∀ i ≤ 2 * s, coeff i (L_ps.subst z) = coeff i L_fin := by
    intro i hi
    rw [coeff_subst' hz]
    have hsupp : ∀ d, d ∉ range (2 * s + 1) →
        coeff d L_ps • coeff i (z ^ d) = 0 := by
      intro d hd
      rw [mem_range, not_lt] at hd
      rw [hz_pow_zero d i (by omega), smul_zero]
    rw [finsum_eq_sum_of_support_subset _ (fun d hd => by
      by_contra hnot
      exact (Function.mem_support.mp hd) (hsupp d hnot))]
    rw [map_sum]
    have hodd_sum : ∑ d ∈ range (2 * s + 1),
          coeff d L_ps • coeff i (z ^ d) =
        ∑ d ∈ range (2 * s + 1),
          if d % 2 = 1 then
            (Nat.choose (d - 1) ((d - 1) / 2) : ℚ) / ((4 : ℚ) ^ ((d - 1) / 2) * (d : ℚ)) *
              coeff i (z ^ d)
          else 0 := by
      refine sum_congr rfl fun d _ => ?_
      simp [L_ps, smul_eq_mul]
    rw [hodd_sum, L_sum_odd_eq]
    refine sum_congr rfl fun m _ => by simp
  have hmul_agree : coeff (2 * k) (2 * X * S_ps * (L_ps.subst z)) =
      coeff (2 * k) (2 * X * S_fin * L_fin) := by
    have hassoc1 : 2 * X * S_ps * (L_ps.subst z) =
        2 * X * (S_ps * (L_ps.subst z)) := by ring
    have hassoc2 : 2 * X * S_fin * L_fin = 2 * X * (S_fin * L_fin) := by
      ring
    rw [hassoc1, hassoc2]
    have h2X : ∀ P : PowerSeries ℚ, coeff (2 * k) (2 * X * P) =
        2 * coeff (2 * k) (X * P) := by
      intro P
      rw [mul_assoc, show (2 : PowerSeries ℚ) = C 2 from rfl,
        coeff_C_mul]
    rw [h2X, h2X]
    congr 1
    rw [← pow_one X, coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs with h1
    · rw [coeff_mul, coeff_mul]
      refine sum_congr rfl fun p hp => ?_
      have hmem : p.1 + p.2 = 2 * k - 1 := by simpa [Finset.mem_antidiagonal] using hp
      have hp1 : p.1 ≤ 2 * s := by omega
      have hp2 : p.2 ≤ 2 * s := by omega
      rw [hS_agree p.1 hp1, hL_agree p.2 hp2]
    · rfl
  have hexpand : 2 * X * S_fin * L_fin =
      ∑ m ∈ range s, ∑ j ∈ range (s + 1), ∑ r ∈ range (2 * m + 2),
        C
          ((Nat.choose (2 * m) m : ℚ) / ((4 : ℚ) ^ m * ((2 * m + 1 : ℕ) : ℚ)) *
            (2 * (Nat.choose (2 * j) j : ℚ) / (4 : ℚ) ^ j) *
            (Nat.choose (2 * m + 1) r : ℚ) * (3 : ℚ) ^ (2 * m + 1 - r) * (-4 : ℚ) ^ r) *
          X ^ (2 * (j + m + 1 + r)) := by
    dsimp only [S_fin, L_fin]
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have hz_pow : z ^ (2 * m + 1) = X ^ (2 * m + 1) *
        ∑ r ∈ range (2 * m + 2),
          C ((Nat.choose (2 * m + 1) r : ℚ) * (3 : ℚ) ^ (2 * m + 1 - r) *
            (-4 : ℚ) ^ r) * X ^ (2 * r) := by
      dsimp only [z]
      rw [mul_pow]
      congr 1
      have hbin := add_pow (-4 * X ^ 2) (3 : PowerSeries ℚ) (2 * m + 1)
      rw [show (3 : PowerSeries ℚ) - 4 * X ^ 2 =
          (-4 * X ^ 2) + 3 by ring, hbin]
      refine sum_congr rfl fun r _ => ?_
      have h3 : (3 : PowerSeries ℚ) ^ (2 * m + 1 - r) =
          C ((3 : ℚ) ^ (2 * m + 1 - r)) := by
        rw [show (3 : PowerSeries ℚ) = C 3 from rfl, ← map_pow]
      have h4 : (-4 * X ^ 2 : PowerSeries ℚ) ^ r =
          C ((-4 : ℚ) ^ r) * X ^ (2 * r) := by
        have hc4 : (-4 : PowerSeries ℚ) = C (-4 : ℚ) := by
          rw [map_neg]
          rfl
        rw [mul_pow, ← pow_mul, hc4, ← map_pow]
      have hc_nat : (Nat.choose (2 * m + 1) r : PowerSeries ℚ) =
          C (Nat.choose (2 * m + 1) r : ℚ) := by simp
      rw [h4, h3, hc_nat]
      simp only [map_mul]
      ring
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [hz_pow]
    have hpull :
        2 * X *
            (C ((Nat.choose (2 * j) j : ℚ) / (4 : ℚ) ^ j) * X ^ (2 * j)) *
            (C ((Nat.choose (2 * m) m : ℚ) / ((4 : ℚ) ^ m * ((2 * m + 1 : ℕ) : ℚ))) *
              (X ^ (2 * m + 1) *
                ∑ r ∈ range (2 * m + 2),
                  C ((Nat.choose (2 * m + 1) r : ℚ) * (3 : ℚ) ^ (2 * m + 1 - r) *
                    (-4 : ℚ) ^ r) * X ^ (2 * r))) =
          (2 * X *
              (C ((Nat.choose (2 * j) j : ℚ) / (4 : ℚ) ^ j) * X ^ (2 * j)) *
              C ((Nat.choose (2 * m) m : ℚ) / ((4 : ℚ) ^ m * ((2 * m + 1 : ℕ) : ℚ))) *
              X ^ (2 * m + 1)) *
            ∑ r ∈ range (2 * m + 2),
              C ((Nat.choose (2 * m + 1) r : ℚ) * (3 : ℚ) ^ (2 * m + 1 - r) *
                (-4 : ℚ) ^ r) * X ^ (2 * r) := by ring
    rw [hpull, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    have hX_pow : (X : PowerSeries ℚ) * X ^ (2 * j) *
        X ^ (2 * m + 1) * X ^ (2 * r) =
        X ^ (2 * (j + m + 1 + r)) := by
      rw [← pow_succ', ← pow_add, ← pow_add]
      congr 1
      omega
    have hc2 : (2 : PowerSeries ℚ) = C 2 := rfl
    calc
      2 * X *
            (C ((Nat.choose (2 * j) j : ℚ) / (4 : ℚ) ^ j) * X ^ (2 * j)) *
            C ((Nat.choose (2 * m) m : ℚ) / ((4 : ℚ) ^ m * ((2 * m + 1 : ℕ) : ℚ))) *
            X ^ (2 * m + 1) *
            (C ((Nat.choose (2 * m + 1) r : ℚ) * (3 : ℚ) ^ (2 * m + 1 - r) *
              (-4 : ℚ) ^ r) * X ^ (2 * r))
          = C ((Nat.choose (2 * m) m : ℚ) / ((4 : ℚ) ^ m * ((2 * m + 1 : ℕ) : ℚ))) *
              (C 2 * C ((Nat.choose (2 * j) j : ℚ) / (4 : ℚ) ^ j)) *
              C ((Nat.choose (2 * m + 1) r : ℚ) * (3 : ℚ) ^ (2 * m + 1 - r) *
                (-4 : ℚ) ^ r) *
              (X * X ^ (2 * j) * X ^ (2 * m + 1) *
                X ^ (2 * r)) := by
            rw [hc2]
            ring
      _ = C
              ((Nat.choose (2 * m) m : ℚ) / ((4 : ℚ) ^ m * ((2 * m + 1 : ℕ) : ℚ)) *
                (2 * (Nat.choose (2 * j) j : ℚ) / (4 : ℚ) ^ j) *
                (Nat.choose (2 * m + 1) r : ℚ) * (3 : ℚ) ^ (2 * m + 1 - r) * (-4 : ℚ) ^ r) *
            X ^ (2 * (j + m + 1 + r)) := by
            rw [hX_pow]
            simp only [← map_mul]
            refine congrArg (· * X ^ (2 * (j + m + 1 + r)))
              (congrArg C (by ring))
  rw [hA3, hmul_agree, hexpand]

private lemma mattarei_lemma9 (s t : ℕ) (hs : 1 ≤ s) (ht_le : t ≤ s + 1)
    (ht : 2 * s - 1 < 3 ^ (t + 1)) :
    Is3Div (s + 1 - t)
      (∑ k ∈ Icc 1 s, (3 : ℚ) ^ (k + 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) := by
  let T : ℕ → ℕ → ℕ → ℚ := fun m j r =>
    (Nat.choose (2 * m) m : ℚ) / ((4 : ℚ) ^ m * ((2 * m + 1 : ℕ) : ℚ)) *
      (2 * (Nat.choose (2 * j) j : ℚ) / (4 : ℚ) ^ j) *
      (Nat.choose (2 * m + 1) r : ℚ) * (3 : ℚ) ^ (2 * m + 1 - r) * (-4 : ℚ) ^ r
  have hsum_A :
      ∑ k ∈ Icc 1 s, (3 : ℚ) ^ (k + 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) =
        ∑ k ∈ Icc 1 s,
          coeff (2 * k) (3 * A_ps) * ((3 : ℚ) / 4) ^ k := by
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    have hC3 : (3 : PowerSeries ℚ) = C 3 := rfl
    rw [hC3, coeff_C_mul, coeff_A_ps_even k hk.1]
    have h4_ne : (4 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    calc
      (3 : ℚ) ^ (k + 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))
          = 3 * ((4 : ℚ) ^ k / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) *
              ((3 : ℚ) ^ k / (4 : ℚ) ^ k) := by
            rw [pow_succ']
            field_simp [h4_ne]
      _ = 3 * ((4 : ℚ) ^ k / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) * ((3 : ℚ) / 4) ^ k := by
            rw [div_pow]
  have hsum_le :
      ∑ k ∈ Icc 1 s, coeff (2 * k) (3 * A_ps) * ((3 : ℚ) / 4) ^ k =
        ∑ m ∈ range s, ∑ j ∈ range (s + 1), ∑ r ∈ range (2 * m + 2),
          if j + m + 1 + r ≤ s then T m j r * ((3 : ℚ) / 4) ^ (j + m + 1 + r) else 0 := by
    have hcoeff_eq : ∀ k ∈ Icc 1 s,
        coeff (2 * k) (3 * A_ps) =
          ∑ m ∈ range s, ∑ j ∈ range (s + 1), ∑ r ∈ range (2 * m + 2),
            if j + m + 1 + r = k then T m j r else 0 := by
      intro k hk
      rw [mem_Icc] at hk
      rw [coeff_three_mul_A_ps_eq_fin s k hk.2]
      rw [map_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · rfl
    calc
      ∑ k ∈ Icc 1 s, coeff (2 * k) (3 * A_ps) * ((3 : ℚ) / 4) ^ k
          = ∑ k ∈ Icc 1 s,
              (∑ m ∈ range s, ∑ j ∈ range (s + 1), ∑ r ∈ range (2 * m + 2),
                if j + m + 1 + r = k then T m j r * ((3 : ℚ) / 4) ^ k else 0) := by
            refine sum_congr rfl fun k hk => ?_
            rw [hcoeff_eq k hk, sum_mul]
            refine sum_congr rfl fun m _ => ?_
            rw [sum_mul]
            refine sum_congr rfl fun j _ => ?_
            rw [sum_mul]
            refine sum_congr rfl fun r _ => by split_ifs <;> simp
      _ = ∑ m ∈ range s, ∑ j ∈ range (s + 1), ∑ r ∈ range (2 * m + 2),
            ∑ k ∈ Icc 1 s,
              if j + m + 1 + r = k then T m j r * ((3 : ℚ) / 4) ^ k else 0 := by
            rw [sum_comm]
            refine sum_congr rfl fun m _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun j _ => ?_
            rw [sum_comm]
      _ = ∑ m ∈ range s, ∑ j ∈ range (s + 1), ∑ r ∈ range (2 * m + 2),
            if j + m + 1 + r ≤ s then T m j r * ((3 : ℚ) / 4) ^ (j + m + 1 + r) else 0 := by
            refine sum_congr rfl fun m _ => sum_congr rfl fun j _ =>
              sum_congr rfl fun r _ => ?_
            split_ifs with hle
            · rw [sum_eq_single (j + m + 1 + r)]
              · simp
              · intro k _ hne; simp [hne.symm]
              · intro hk_not
                exfalso
                exact hk_not (mem_Icc.mpr ⟨by omega, hle⟩)
            · apply sum_eq_zero
              intro k hk
              rw [mem_Icc] at hk
              simp [show j + m + 1 + r ≠ k by omega]
  have hsum_all_zero :
      ∑ m ∈ range s, ∑ j ∈ range (s + 1), ∑ r ∈ range (2 * m + 2),
        T m j r * ((3 : ℚ) / 4) ^ (j + m + 1 + r) = 0 := by
    apply sum_eq_zero
    intro m _
    apply sum_eq_zero
    intro j _
    have hr_sum :
        ∑ r ∈ range (2 * m + 2), T m j r * ((3 : ℚ) / 4) ^ (j + m + 1 + r) =
          (Nat.choose (2 * m) m : ℚ) / ((4 : ℚ) ^ m * ((2 * m + 1 : ℕ) : ℚ)) *
            (2 * (Nat.choose (2 * j) j : ℚ) / (4 : ℚ) ^ j) *
            ((3 : ℚ) / 4) ^ (j + m + 1) *
            ∑ r ∈ range (2 * m + 2),
              (Nat.choose (2 * m + 1) r : ℚ) * (3 : ℚ) ^ (2 * m + 1 - r) *
                ((-4 : ℚ) * ((3 : ℚ) / 4)) ^ r := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      dsimp only [T]
      rw [pow_add, mul_pow]
      ring
    rw [hr_sum]
    have hbin : ∑ r ∈ range (2 * m + 2),
          (Nat.choose (2 * m + 1) r : ℚ) * (3 : ℚ) ^ (2 * m + 1 - r) *
            ((-4 : ℚ) * ((3 : ℚ) / 4)) ^ r =
        ((-4 : ℚ) * ((3 : ℚ) / 4) + 3) ^ (2 * m + 1) := by
      rw [add_pow]
      refine sum_congr rfl fun r _ => by ring
    rw [hbin]
    norm_num
  have hneg_tail :
      ∑ k ∈ Icc 1 s, (3 : ℚ) ^ (k + 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) =
        -(∑ m ∈ range s, ∑ j ∈ range (s + 1), ∑ r ∈ range (2 * m + 2),
          if s + 1 ≤ j + m + 1 + r then T m j r * ((3 : ℚ) / 4) ^ (j + m + 1 + r) else 0) := by
    have hsplit :
        (∑ m ∈ range s, ∑ j ∈ range (s + 1), ∑ r ∈ range (2 * m + 2),
          if j + m + 1 + r ≤ s then T m j r * ((3 : ℚ) / 4) ^ (j + m + 1 + r) else 0) +
        (∑ m ∈ range s, ∑ j ∈ range (s + 1), ∑ r ∈ range (2 * m + 2),
          if s + 1 ≤ j + m + 1 + r then T m j r * ((3 : ℚ) / 4) ^ (j + m + 1 + r) else 0) = 0 := by
      have hcomb :
          (∑ m ∈ range s, ∑ j ∈ range (s + 1), ∑ r ∈ range (2 * m + 2),
            if j + m + 1 + r ≤ s then T m j r * ((3 : ℚ) / 4) ^ (j + m + 1 + r) else 0) +
          (∑ m ∈ range s, ∑ j ∈ range (s + 1), ∑ r ∈ range (2 * m + 2),
            if s + 1 ≤ j + m + 1 + r then T m j r * ((3 : ℚ) / 4) ^ (j + m + 1 + r) else 0) =
          ∑ m ∈ range s, ∑ j ∈ range (s + 1), ∑ r ∈ range (2 * m + 2),
            T m j r * ((3 : ℚ) / 4) ^ (j + m + 1 + r) := by
        simp only [← sum_add_distrib]
        refine sum_congr rfl fun m _ => sum_congr rfl fun j _ =>
          sum_congr rfl fun r _ => ?_
        split_ifs with h1 h2
        · omega
        · simp
        · simp
        · omega
      rw [hcomb, hsum_all_zero]
    linarith [hsum_A, hsum_le, hsplit]
  rw [hneg_tail]
  apply is3Div_neg
  apply is3Div_sum
  intro m hm
  rw [mem_range] at hm
  apply is3Div_sum
  intro j _
  apply is3Div_sum
  intro r hr
  rw [mem_range] at hr
  split_ifs with hge
  · have hr_le : r ≤ 2 * m + 1 := Nat.lt_succ_iff.mp hr
    have hterm_eq : T m j r * ((3 : ℚ) / 4) ^ (j + m + 1 + r) =
        ((Nat.choose (2 * m) m * (2 * Nat.choose (2 * j) j) * Nat.choose (2 * m + 1) r : ℕ) : ℚ) *
          (-1 : ℚ) ^ r * (3 : ℚ) ^ (j + 3 * m + 2) /
            (((2 * m + 1) * 4 ^ (2 * m + 2 * j + 1) : ℕ) : ℚ) := by
      dsimp only [T]
      have h4_ne : (4 : ℚ) ≠ 0 := by norm_num
      have hpow4 : (-4 : ℚ) ^ r = (-1 : ℚ) ^ r * (4 : ℚ) ^ r := by
        rw [← mul_pow]; norm_num
      have hdivpow : ((3 : ℚ) / 4) ^ (j + m + 1 + r) =
          (3 : ℚ) ^ (j + m + 1 + r) / (4 : ℚ) ^ (j + m + 1 + r) := div_pow 3 4 _
      rw [hpow4, hdivpow]
      have h3_exp : (3 : ℚ) ^ (2 * m + 1 - r) * (3 : ℚ) ^ (j + m + 1 + r) =
          (3 : ℚ) ^ (j + 3 * m + 2) := by
        rw [← pow_add]
        congr 1
        omega
      have h4_exp : (4 : ℚ) ^ m * (4 : ℚ) ^ j * (4 : ℚ) ^ (j + m + 1 + r) =
          (4 : ℚ) ^ (2 * m + 2 * j + 1) * (4 : ℚ) ^ r := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        omega
      push_cast
      have h4_ne1 : (4 : ℚ) ^ m ≠ 0 := pow_ne_zero _ h4_ne
      have h4_ne2 : (4 : ℚ) ^ j ≠ 0 := pow_ne_zero _ h4_ne
      have h4_ne3 : (4 : ℚ) ^ (j + m + 1 + r) ≠ 0 := pow_ne_zero _ h4_ne
      have h4_ne4 : (4 : ℚ) ^ (2 * m + 2 * j + 1) ≠ 0 := pow_ne_zero _ h4_ne
      have h2m1_ne : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [h4_ne1, h4_ne2, h4_ne3, h4_ne4, h2m1_ne]
      rw [← h3_exp]
      have h4_exp' : (4 : ℚ) ^ r * (4 : ℚ) ^ (2 * m + 2 * j + 1) =
          (4 : ℚ) ^ m * (4 : ℚ) ^ j * (4 : ℚ) ^ (j + m + 1 + r) := by
        rw [mul_comm, h4_exp]
      linear_combination
        ((Nat.choose (2 * m) m : ℚ) * (Nat.choose (2 * j) j : ℚ) *
          (Nat.choose (2 * m + 1) r : ℚ) * (3 : ℚ) ^ (2 * m + 1 - r) *
          (3 : ℚ) ^ (j + m + 1 + r) * (-1 : ℚ) ^ r * 2 * ((2 * m + 1 : ℕ) : ℚ)) * h4_exp'
    rw [hterm_eq]
    have hexp_ge : s + 1 - t + t ≤ j + 3 * m + 2 := by
      have h1 : s + 1 ≤ j + 3 * m + 2 := by omega
      omega
    have hnum_div : Is3Div (s + 1 - t + t)
        (((Nat.choose (2 * m) m * (2 * Nat.choose (2 * j) j) * Nat.choose (2 * m + 1) r : ℕ) : ℚ) *
          (-1 : ℚ) ^ r * (3 : ℚ) ^ (j + 3 * m + 2)) := by
      have hA : Is3Div 0
          (((Nat.choose (2 * m) m * (2 * Nat.choose (2 * j) j) *
            Nat.choose (2 * m + 1) r : ℕ) : ℚ) * (-1 : ℚ) ^ r) := by
        refine ⟨((Nat.choose (2 * m) m * (2 * Nat.choose (2 * j) j) *
            Nat.choose (2 * m + 1) r : ℕ) : ℤ) * (-1 : ℤ) ^ r, 1, by decide, ?_⟩
        push_cast; simp
      have hB : Is3Div (s + 1 - t + t) ((3 : ℚ) ^ (j + 3 * m + 2)) :=
        is3Div_mono hexp_ge (is3Div_three_pow (j + 3 * m + 2))
      simpa [zero_add] using is3Div_mul hA hB
    have hd_ne : (2 * m + 1) * 4 ^ (2 * m + 2 * j + 1) ≠ 0 := by positivity
    have hd_not : ¬ 3 ^ (t + 1) ∣ (2 * m + 1) * 4 ^ (2 * m + 2 * j + 1) := by
      intro hdvd
      have hcop : Nat.Coprime (4 ^ (2 * m + 2 * j + 1)) (3 ^ (t + 1)) := by
        exact (by decide : Nat.Coprime 4 3).pow (2 * m + 2 * j + 1) (t + 1)
      have hdvd_2m1 : 3 ^ (t + 1) ∣ 2 * m + 1 := hcop.symm.dvd_of_dvd_mul_right hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd_2m1
      omega
    exact is3Div_div_nat hnum_div hd_ne hd_not
  · exact is3Div_zero (s + 1 - t)

/-! ## Section 5: 3-adic residues of `C(2 * 3^f, 3^f)` and `C(4 * 3^f, 2 * 3^f)` -/

private def prodCoprime3 (n : ℕ) : ℕ :=
  ∏ j ∈ Icc 1 n, if 3 ∣ j then 1 else j

private lemma factorial_three_mul (m : ℕ) :
    Nat.factorial (3 * m) = 3 ^ m * Nat.factorial m * prodCoprime3 (3 * m) := by
  induction m with
  | zero => simp [prodCoprime3]
  | @succ m ih =>
    have hfac3 : Nat.factorial (3 * (m + 1)) =
        (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * Nat.factorial (3 * m) := by
      rw [show 3 * (m + 1) = (3 * m + 2) + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hprod3 : prodCoprime3 (3 * (m + 1)) =
        prodCoprime3 (3 * m) * ((3 * m + 1) * (3 * m + 2)) := by
      have hIcc1 : Icc 1 (3 * (m + 1)) = insert (3 * m + 3) (Icc 1 (3 * m + 2)) := by
        ext x; simp only [mem_insert, mem_Icc]; omega
      have hIcc2 : Icc 1 (3 * m + 2) = insert (3 * m + 2) (Icc 1 (3 * m + 1)) := by
        ext x; simp only [mem_insert, mem_Icc]; omega
      have hIcc3 : Icc 1 (3 * m + 1) = insert (3 * m + 1) (Icc 1 (3 * m)) := by
        ext x; simp only [mem_insert, mem_Icc]; omega
      dsimp only [prodCoprime3]
      rw [hIcc1, prod_insert (by simp), hIcc2, prod_insert (by simp),
        hIcc3, prod_insert (by simp)]
      have hd3 : 3 ∣ 3 * m + 3 := ⟨m + 1, by ring⟩
      have hd2 : ¬ 3 ∣ 3 * m + 2 := by omega
      have hd1 : ¬ 3 ∣ 3 * m + 1 := by omega
      simp [hd3, hd2, hd1]
      ring
    rw [hfac3, ih, hprod3, Nat.factorial_succ, pow_succ']
    have h3 : 3 * m + 3 = 3 * (m + 1) := by ring
    rw [h3]
    ring

private def prodThreeStepMod (M : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => (prodThreeStepMod M m * ((3 * m + 1) * (3 * m + 2))) % M

private lemma prodCoprime3_three_step_eq (m : ℕ) :
    prodCoprime3 (3 * (m + 1)) = prodCoprime3 (3 * m) * ((3 * m + 1) * (3 * m + 2)) := by
  have hIcc1 : Icc 1 (3 * (m + 1)) = insert (3 * m + 3) (Icc 1 (3 * m + 2)) := by
    ext x; simp only [mem_insert, mem_Icc]; omega
  have hIcc2 : Icc 1 (3 * m + 2) = insert (3 * m + 2) (Icc 1 (3 * m + 1)) := by
    ext x; simp only [mem_insert, mem_Icc]; omega
  have hIcc3 : Icc 1 (3 * m + 1) = insert (3 * m + 1) (Icc 1 (3 * m)) := by
    ext x; simp only [mem_insert, mem_Icc]; omega
  dsimp only [prodCoprime3]
  rw [hIcc1, prod_insert (by simp), hIcc2, prod_insert (by simp),
    hIcc3, prod_insert (by simp)]
  have hd3 : 3 ∣ 3 * m + 3 := ⟨m + 1, by ring⟩
  have hd2 : ¬ 3 ∣ 3 * m + 2 := by omega
  have hd1 : ¬ 3 ∣ 3 * m + 1 := by omega
  simp [hd3, hd2, hd1]
  ring

private lemma prodCoprime3_cast_three_mod (M m : ℕ) [NeZero M] :
    (prodCoprime3 (3 * m) : ZMod M) = (prodThreeStepMod M m : ZMod M) := by
  induction m with
  | zero => simp [prodCoprime3, prodThreeStepMod]
  | @succ m ih =>
    rw [prodCoprime3_three_step_eq, Nat.cast_mul, ih]
    dsimp only [prodThreeStepMod]
    simp [ZMod.natCast_mod, Nat.cast_mul]

private lemma prodCoprime3_add_81_mul (k b : ℕ) :
    (prodCoprime3 (81 * k + b) : ZMod 81) =
      (prodCoprime3 (81 * k) : ZMod 81) * (prodCoprime3 b : ZMod 81) := by
  induction b with
  | zero => simp [prodCoprime3]
  | @succ b ih =>
    have hIcc1 : Icc 1 (81 * k + (b + 1)) =
        insert (81 * k + b + 1) (Icc 1 (81 * k + b)) := by
      ext x; simp only [mem_insert, mem_Icc]; omega
    have hIcc2 : Icc 1 (b + 1) = insert (b + 1) (Icc 1 b) := by
      ext x; simp only [mem_insert, mem_Icc]; omega
    have hp1 : prodCoprime3 (81 * k + (b + 1)) =
        prodCoprime3 (81 * k + b) * (if 3 ∣ 81 * k + b + 1 then 1 else 81 * k + b + 1) := by
      dsimp only [prodCoprime3]
      rw [hIcc1, prod_insert (by simp), mul_comm]
    have hp2 : prodCoprime3 (b + 1) = prodCoprime3 b * (if 3 ∣ b + 1 then 1 else b + 1) := by
      dsimp only [prodCoprime3]
      rw [hIcc2, prod_insert (by simp), mul_comm]
    rw [hp1, hp2, Nat.cast_mul, Nat.cast_mul, ih, mul_assoc]
    congr 1
    have hdvd : (3 ∣ 81 * k + b + 1) ↔ (3 ∣ b + 1) := by omega
    by_cases h3 : 3 ∣ b + 1
    · simp [h3, hdvd.mpr h3]
    · simp only [h3, ↓reduceIte, hdvd.not.mpr h3, Nat.cast_add, Nat.cast_mul]
      have h81 : ((81 : ℕ) : ZMod 81) = 0 := by decide
      rw [h81, zero_mul, zero_add]

private lemma prodCoprime3_mul_81 (k : ℕ) :
    (prodCoprime3 (81 * k) : ZMod 81) = (-1 : ZMod 81) ^ k := by
  induction k with
  | zero => simp [prodCoprime3]
  | @succ k ih =>
    rw [mul_add, mul_one, prodCoprime3_add_81_mul, ih, pow_succ]
    have h81_nat : prodThreeStepMod 81 27 = 80 := by decide
    have h81 : (prodCoprime3 81 : ZMod 81) = -1 := by
      rw [show (81 : ℕ) = 3 * 27 by decide, prodCoprime3_cast_three_mod 81 27, h81_nat]
      decide
    rw [h81]

private lemma choose_two_mul_step_z81 (m : ℕ) :
    (Nat.choose (2 * (3 * m)) (3 * m) : ZMod 81) * (prodCoprime3 (3 * m) : ZMod 81) ^ 2 =
      (Nat.choose (2 * m) m : ZMod 81) * (prodCoprime3 (2 * (3 * m)) : ZMod 81) := by
  have hrel1 : Nat.factorial (2 * (3 * m)) =
      Nat.choose (2 * (3 * m)) (3 * m) * Nat.factorial (3 * m) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : 3 * m ≤ 2 * (3 * m))
    have hsub : 2 * (3 * m) - 3 * m = 3 * m := by omega
    rw [hsub] at h
    linarith [h, show Nat.factorial (3 * m) ^ 2 = Nat.factorial (3 * m) * Nat.factorial (3 * m) from sq _]
  have hrel2 : Nat.factorial (2 * m) = Nat.choose (2 * m) m * Nat.factorial m ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at h
    linarith [h, show Nat.factorial m ^ 2 = Nat.factorial m * Nat.factorial m from sq _]
  have hfac1 : Nat.factorial (2 * (3 * m)) =
      3 ^ (2 * m) * Nat.factorial (2 * m) * prodCoprime3 (2 * (3 * m)) := by
    rw [show 2 * (3 * m) = 3 * (2 * m) by ring]
    exact factorial_three_mul (2 * m)
  have hfac2 : Nat.factorial (3 * m) =
      3 ^ m * Nat.factorial m * prodCoprime3 (3 * m) := factorial_three_mul m
  have hnat : Nat.choose (2 * (3 * m)) (3 * m) * (3 ^ (2 * m) * Nat.factorial m ^ 2) *
        prodCoprime3 (3 * m) ^ 2 =
      Nat.choose (2 * m) m * (3 ^ (2 * m) * Nat.factorial m ^ 2) * prodCoprime3 (2 * (3 * m)) := by
    calc
      Nat.choose (2 * (3 * m)) (3 * m) * (3 ^ (2 * m) * Nat.factorial m ^ 2) * prodCoprime3 (3 * m) ^ 2
          = Nat.choose (2 * (3 * m)) (3 * m) * (3 ^ m * Nat.factorial m * prodCoprime3 (3 * m)) ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul]
            ring
      _ = Nat.choose (2 * (3 * m)) (3 * m) * Nat.factorial (3 * m) ^ 2 := by rw [← hfac2]
      _ = Nat.factorial (2 * (3 * m)) := hrel1.symm
      _ = 3 ^ (2 * m) * Nat.factorial (2 * m) * prodCoprime3 (2 * (3 * m)) := hfac1
      _ = 3 ^ (2 * m) * (Nat.choose (2 * m) m * Nat.factorial m ^ 2) * prodCoprime3 (2 * (3 * m)) := by
          rw [hrel2]
      _ = Nat.choose (2 * m) m * (3 ^ (2 * m) * Nat.factorial m ^ 2) * prodCoprime3 (2 * (3 * m)) := by
          ring
  have hpos : 0 < 3 ^ (2 * m) * Nat.factorial m ^ 2 :=
    Nat.mul_pos (pow_pos (by decide) _) (pow_pos (Nat.factorial_pos m) 2)
  have hnat_cancel : Nat.choose (2 * (3 * m)) (3 * m) * prodCoprime3 (3 * m) ^ 2 =
      Nat.choose (2 * m) m * prodCoprime3 (2 * (3 * m)) := by
    have hmul : (Nat.choose (2 * (3 * m)) (3 * m) * prodCoprime3 (3 * m) ^ 2) *
          (3 ^ (2 * m) * Nat.factorial m ^ 2) =
        (Nat.choose (2 * m) m * prodCoprime3 (2 * (3 * m))) * (3 ^ (2 * m) * Nat.factorial m ^ 2) := by
      linarith [hnat]
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  have hcast := congrArg (Nat.cast (R := ZMod 81)) hnat_cancel
  push_cast at hcast
  exact hcast

private lemma choose_two_mul_three_pow_mod27 (f : ℕ) (hf : 1 ≤ f) :
    (Nat.choose (2 * 3 ^ f) (3 ^ f) : ZMod 27) = 20 := by
  have h1 : (Nat.choose (2 * 3 ^ 1) (3 ^ 1) : ZMod 27) = 20 := by decide
  have h2 : (Nat.choose (2 * 3 ^ 2) (3 ^ 2) : ZMod 27) = 20 := by decide
  have h3 : (Nat.choose (2 * 3 ^ 3) (3 ^ 3) : ZMod 27) = 20 := by
    have step := congrArg (ZMod.castHom (by decide : 27 ∣ 81) (ZMod 27))
      (choose_two_mul_step_z81 9)
    simp only [map_mul, map_pow, ZMod.castHom_apply, ZMod.cast_natCast (by decide : 27 ∣ 81)] at step
    rw [show 3 * 9 = 27 by decide, show 2 * 9 = 2 * 3 ^ 2 by decide, show 2 * 27 = 54 by decide] at step
    have hp27_nat : prodThreeStepMod 27 9 = 26 := by decide
    have hp54_nat : prodThreeStepMod 27 18 = 1 := by decide
    have hp27 : (prodCoprime3 27 : ZMod 27) = -1 := by
      rw [show (27 : ℕ) = 3 * 9 by decide, prodCoprime3_cast_three_mod 27 9, hp27_nat]
      decide
    have hp54 : (prodCoprime3 54 : ZMod 27) = 1 := by
      rw [show (54 : ℕ) = 3 * 18 by decide, prodCoprime3_cast_three_mod 27 18, hp54_nat]
      decide
    rw [hp27, hp54] at step
    simp only [neg_sq, one_pow, mul_one] at step
    rw [show 2 * 3 ^ 3 = 54 by decide, show (3 ^ 3 : ℕ) = 27 by decide, step]
    exact h2
  suffices h : ∀ g, 3 ≤ g →
      (Nat.choose (2 * 3 ^ g) (3 ^ g) : ZMod 81) = (Nat.choose (2 * 3 ^ 3) (3 ^ 3) : ZMod 81) by
    rcases Nat.lt_trichotomy f 3 with hlt | rfl | hgt
    · have hf12 : f = 1 ∨ f = 2 := by omega
      rcases hf12 with rfl | rfl
      · exact h1
      · exact h2
    · exact h3
    · have hg := congrArg (ZMod.castHom (by decide : 27 ∣ 81) (ZMod 27)) (h f (by omega))
      simp only [ZMod.castHom_apply, ZMod.cast_natCast (by decide : 27 ∣ 81)] at hg
      rw [hg]
      exact h3
  intro g hg
  induction g with
  | zero => omega
  | @succ g ih =>
    by_cases hg3 : g + 1 = 3
    · rw [hg3]
    · have hg_ge3 : 3 ≤ g := by omega
      have hrec := choose_two_mul_step_z81 (3 ^ g)
      rw [show 3 * 3 ^ g = 3 ^ (g + 1) by rw [pow_succ']] at hrec
      have hdvd81 : 81 ∣ 3 ^ (g + 1) := by
        have h4 : 3 ^ 4 ∣ 3 ^ (g + 1) := Nat.pow_dvd_pow 3 (by omega)
        simpa using h4
      rcases hdvd81 with ⟨k, hk⟩
      have h2k_eq : 2 * 3 ^ (g + 1) = 81 * (2 * k) := by rw [hk]; ring
      rw [h2k_eq] at hrec
      conv_lhs at hrec => rw [hk]
      rw [prodCoprime3_mul_81, prodCoprime3_mul_81] at hrec
      have hsq : ((-1 : ZMod 81) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        simp
      have hpow2 : (-1 : ZMod 81) ^ (2 * k) = 1 := by rw [pow_mul]; simp
      rw [hsq, hpow2, mul_one, mul_one, ← h2k_eq, ← hk] at hrec
      rw [hrec, ih hg_ge3]

private lemma choose_four_mul_three_pow_mod81 (f : ℕ) (hf : 1 ≤ f) :
    (Nat.choose (4 * 3 ^ f) (2 * 3 ^ f) : ZMod 81) = 33 := by
  have h1 : (Nat.choose (4 * 3 ^ 1) (2 * 3 ^ 1) : ZMod 81) = 33 := by decide
  have h2 : (Nat.choose (4 * 3 ^ 2) (2 * 3 ^ 2) : ZMod 81) = 33 := by
    have step := choose_two_mul_step_z81 (2 * 3 ^ 1)
    rw [show 3 * (2 * 3 ^ 1) = 3 * 6 by decide,
      show 2 * (3 * 6) = 3 * 12 by decide,
      show 2 * (2 * 3 ^ 1) = 4 * 3 ^ 1 by decide] at step
    have hp18_nat : prodThreeStepMod 81 6 = 55 := by decide
    have hp36_nat : prodThreeStepMod 81 12 = 28 := by decide
    rw [prodCoprime3_cast_three_mod 81 6, prodCoprime3_cast_three_mod 81 12,
      hp18_nat, hp36_nat, h1] at step
    have hp18_sq : ((55 : ℕ) : ZMod 81) ^ 2 = ((28 : ℕ) : ZMod 81) := by decide
    rw [hp18_sq] at step
    have hdiff : ((Nat.choose (3 * 12) (3 * 6) : ZMod 81) - 33) * 28 = 0 := by
      have h28 : ((28 : ℕ) : ZMod 81) = 28 := by decide
      rw [h28] at step
      linear_combination step
    have hinv28 : (28 : ZMod 81) * 55 = 1 := by decide
    have heq : (Nat.choose (3 * 12) (3 * 6) : ZMod 81) - 33 = 0 := by
      have hmul : (((Nat.choose (3 * 12) (3 * 6) : ZMod 81) - 33) * 28) * 55 =
          0 * (55 : ZMod 81) := congrArg (· * (55 : ZMod 81)) hdiff
      rw [mul_assoc, hinv28, mul_one, zero_mul] at hmul
      exact hmul
    have heq' := sub_eq_zero.mp heq
    rwa [show 3 * 12 = 4 * 3 ^ 2 by decide, show 3 * 6 = 2 * 3 ^ 2 by decide] at heq'
  have h3 : (Nat.choose (4 * 3 ^ 3) (2 * 3 ^ 3) : ZMod 81) = 33 := by
    have step := choose_two_mul_step_z81 (2 * 3 ^ 2)
    rw [show 3 * (2 * 3 ^ 2) = 3 * 18 by decide,
      show 2 * (3 * 18) = 3 * 36 by decide,
      show 2 * (2 * 3 ^ 2) = 4 * 3 ^ 2 by decide] at step
    have hp54_nat : prodThreeStepMod 81 18 = 1 := by decide
    have hp108_nat : prodThreeStepMod 81 36 = 1 := by decide
    rw [prodCoprime3_cast_three_mod 81 18, prodCoprime3_cast_three_mod 81 36,
      hp54_nat, hp108_nat, h2] at step
    simp only [Nat.cast_one, one_pow, mul_one] at step
    rwa [show 3 * 36 = 4 * 3 ^ 3 by decide, show 3 * 18 = 2 * 3 ^ 3 by decide] at step
  suffices h : ∀ g, 3 ≤ g →
      (Nat.choose (4 * 3 ^ g) (2 * 3 ^ g) : ZMod 81) = 33 by
    rcases Nat.lt_trichotomy f 3 with hlt | rfl | hgt
    · have hf12 : f = 1 ∨ f = 2 := by omega
      rcases hf12 with rfl | rfl
      · exact h1
      · exact h2
    · exact h3
    · exact h f (by omega)
  intro g hg
  induction g with
  | zero => omega
  | @succ g ih =>
    by_cases hg3 : g + 1 = 3
    · rw [hg3]; exact h3
    · have hg_ge3 : 3 ≤ g := by omega
      have hrec := choose_two_mul_step_z81 (2 * 3 ^ g)
      rw [show 3 * (2 * 3 ^ g) = 2 * 3 ^ (g + 1) by rw [pow_succ']; ring,
        show 2 * (2 * 3 ^ (g + 1)) = 4 * 3 ^ (g + 1) by ring,
        show 2 * (2 * 3 ^ g) = 4 * 3 ^ g by ring] at hrec
      have hdvd81 : 81 ∣ 2 * 3 ^ (g + 1) := by
        have h4 : 3 ^ 4 ∣ 3 ^ (g + 1) := Nat.pow_dvd_pow 3 (by omega)
        exact dvd_mul_of_dvd_right (by simpa using h4) 2
      rcases hdvd81 with ⟨k, hk⟩
      have h4k_eq : 4 * 3 ^ (g + 1) = 81 * (2 * k) := by
        calc
          4 * 3 ^ (g + 1) = 2 * (2 * 3 ^ (g + 1)) := by ring
          _ = 2 * (81 * k) := by rw [hk]
          _ = 81 * (2 * k) := by ring
      rw [h4k_eq] at hrec
      conv_lhs at hrec => rw [hk]
      rw [prodCoprime3_mul_81, prodCoprime3_mul_81] at hrec
      have hsq : ((-1 : ZMod 81) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      have hpow2 : (-1 : ZMod 81) ^ (2 * k) = 1 := by rw [pow_mul]; simp
      rw [hsq, hpow2, mul_one, mul_one, ← h4k_eq, ← hk] at hrec
      rw [hrec, ih hg_ge3]

private lemma choose_four_mul_three_pow_is3Div (f : ℕ) (hf : 1 ≤ f) :
    ∃ q : ℕ, Nat.choose (4 * 3 ^ f) (2 * 3 ^ f) = 81 * q + 33 := by
  have hz := choose_four_mul_three_pow_mod81 f hf
  have hmod : Nat.choose (4 * 3 ^ f) (2 * 3 ^ f) % 81 = 33 % 81 := by
    rw [← ZMod.natCast_eq_natCast_iff']
    simpa using hz
  rw [Nat.mod_eq_of_lt (by decide : 33 < 81)] at hmod
  refine ⟨Nat.choose (4 * 3 ^ f) (2 * 3 ^ f) / 81, ?_⟩
  have hdiv := (Nat.div_add_mod (Nat.choose (4 * 3 ^ f) (2 * 3 ^ f)) 81).symm
  rw [hmod] at hdiv
  exact hdiv

/-! ## Section 6: Expanding `C(M - 1, k - 1)` and assembling the proof -/

private def prodShift (M m : ℕ) : ℚ :=
  ∏ i ∈ Icc 1 m, ((1 : ℚ) - (M : ℚ) / (i : ℚ))

private def harm (m : ℕ) : ℚ :=
  ∑ i ∈ Icc 1 m, (1 : ℚ) / (i : ℚ)

private lemma choose_pred_eq_prodShift (M m : ℕ) (hM : 1 ≤ M) :
    (Nat.choose (M - 1) m : ℚ) = (-1 : ℚ) ^ m * prodShift M m := by
  induction m with
  | zero => simp [prodShift]
  | @succ m ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_insert, mem_Icc]; omega
    have hprod_succ : prodShift M (m + 1) =
        prodShift M m * ((1 : ℚ) - (M : ℚ) / ((m + 1 : ℕ) : ℚ)) := by
      dsimp only [prodShift]
      rw [hIcc, prod_insert (by simp), mul_comm]
    rw [hprod_succ, pow_succ', show (-1 : ℚ) * (-1 : ℚ) ^ m *
        (prodShift M m * ((1 : ℚ) - (M : ℚ) / ((m + 1 : ℕ) : ℚ))) =
        ((-1 : ℚ) ^ m * prodShift M m) *
          (((M : ℚ) - ((m + 1 : ℕ) : ℚ)) / ((m + 1 : ℕ) : ℚ)) by
        have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hm1]
        ring]
    rw [← ih]
    have hm1_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hle : m + 1 ≤ M - 1
    · have hcho := Nat.choose_succ_right_eq (M - 1) m
      have hsub : M - 1 - m = M - (m + 1) := by omega
      rw [hsub] at hcho
      have hq : (Nat.choose (M - 1) (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) =
          (Nat.choose (M - 1) m : ℚ) * ((M - (m + 1) : ℕ) : ℚ) := by exact_mod_cast hcho
      rw [Nat.cast_sub (by omega : m + 1 ≤ M)] at hq
      field_simp [hm1_ne]
      linarith
    · have hgt : M - 1 < m + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      by_cases heq : m + 1 = M
      · rw [heq]
        norm_num
      · have hm_ge : M - 1 < m := by omega
        rw [Nat.choose_eq_zero_of_lt hm_ge]
        norm_num

private lemma errProd_is3Div (M f v m : ℕ) (hM : Is3Div f (M : ℚ))
    (hv : v ≤ f) (hm : m < 3 ^ (v + 1)) :
    Is3Div (2 * (f - v)) (prodShift M m - (1 - (M : ℚ) * harm m)) := by
  have hM_div : ∀ i ∈ Icc 1 m, Is3Div (f - v) ((M : ℚ) / (i : ℚ)) := by
    intro i hi
    rw [mem_Icc] at hi
    have hi_ne : i ≠ 0 := by omega
    have hi_not : ¬ 3 ^ (v + 1) ∣ i := by
      intro hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hM' : Is3Div ((f - v) + v) (M : ℚ) := by
      rwa [Nat.sub_add_cancel hv]
    exact is3Div_div_nat hM' hi_ne hi_not
  have hMH : ∀ k ≤ m, Is3Div (f - v) ((M : ℚ) * harm k) := by
    intro k hk
    dsimp only [harm]
    rw [mul_sum]
    apply is3Div_sum
    intro i hi
    rw [mem_Icc] at hi
    rw [mul_one_div]
    exact hM_div i (mem_Icc.mpr ⟨hi.1, hi.2.trans hk⟩)
  induction m with
  | zero =>
    have h0 : Icc 1 0 = ∅ := rfl
    rw [show prodShift M 0 = 1 by simp [prodShift, h0],
      show harm 0 = 0 by simp [harm, h0]]
    norm_num
    exact is3Div_zero _
  | @succ m ih =>
    have hm_lt : m < 3 ^ (v + 1) := by omega
    have hih := ih hm_lt (fun i hi => hM_div i (by
      rw [mem_Icc] at hi ⊢; exact ⟨hi.1, hi.2.trans (Nat.le_succ m)⟩))
      (fun k hk => hMH k (hk.trans (Nat.le_succ m)))
    have hIcc_prod : prodShift M (m + 1) =
        prodShift M m * ((1 : ℚ) - (M : ℚ) / ((m + 1 : ℕ) : ℚ)) := by
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_insert, mem_Icc]; omega
      dsimp only [prodShift]
      rw [hIcc, prod_insert (by simp), mul_comm]
    have hIcc_harm : harm (m + 1) = harm m + (1 : ℚ) / ((m + 1 : ℕ) : ℚ) := by
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_insert, mem_Icc]; omega
      dsimp only [harm]
      rw [hIcc, sum_insert (by simp), add_comm]
    have hstep_eq : prodShift M (m + 1) - (1 - (M : ℚ) * harm (m + 1)) =
        (prodShift M m - (1 - (M : ℚ) * harm m)) *
            ((1 : ℚ) - (M : ℚ) / ((m + 1 : ℕ) : ℚ)) +
          ((M : ℚ) / ((m + 1 : ℕ) : ℚ)) * ((M : ℚ) * harm m) := by
      rw [hIcc_prod, hIcc_harm]
      ring
    rw [hstep_eq]
    have hm1_div : Is3Div (f - v) ((M : ℚ) / ((m + 1 : ℕ) : ℚ)) :=
      hM_div (m + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hm1_factor : Is3Div 0 ((1 : ℚ) - (M : ℚ) / ((m + 1 : ℕ) : ℚ)) :=
      is3Div_sub (is3Div_nat 1) (is3Div_mono (Nat.zero_le _) hm1_div)
    have h1 := is3Div_mul hih hm1_factor
    rw [add_zero] at h1
    have h2 := is3Div_mul hm1_div (hMH m (Nat.le_succ m))
    rw [show (f - v) + (f - v) = 2 * (f - v) by omega] at h2
    exact is3Div_add h1 h2

private lemma pow_three_gt_poly_three (k : ℕ) (hk : 3 ≤ k) :
    (k - 1) ^ 2 * (2 * k - 1) < 3 ^ k := by
  by_cases hk3 : k = 3
  · subst hk3; decide
  · have hk4 : 4 ≤ k := by omega
    induction k, hk4 using Nat.le_induction with
    | base => decide
    | @succ k hk ih =>
      have hk_eq : k + 1 - 1 = k := by omega
      have h1 : k ^ 2 * (2 * k + 1) ≤ 3 * ((k - 1) ^ 2 * (2 * k - 1)) := by
        rcases Nat.exists_eq_add_of_le (by omega : 4 ≤ k) with ⟨m, rfl⟩
        rw [show 4 + m - 1 = m + 3 by omega, show 2 * (4 + m) - 1 = 2 * m + 7 by omega,
          show 2 * (4 + m) + 1 = 2 * m + 9 by omega]
        nlinarith
      have hlt : k ^ 2 * (2 * k + 1) < 3 * 3 ^ k := by omega
      rw [hk_eq, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ' 3 k]
      exact hlt

private lemma pow_three_gt_poly_two (k : ℕ) (hk : 7 ≤ k) :
    (k - 1) * (2 * k - 1) < 3 ^ (k - 3) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | @succ k hk ih =>
    have h1 : k * (2 * k + 1) ≤ 3 * ((k - 1) * (2 * k - 1)) := by
      rcases Nat.exists_eq_add_of_le (by omega : 7 ≤ k) with ⟨m, rfl⟩
      rw [show 7 + m - 1 = m + 6 by omega, show 2 * (7 + m) - 1 = 2 * m + 13 by omega,
        show 2 * (7 + m) + 1 = 2 * m + 15 by omega]
      nlinarith
    have hpow : 3 ^ (k + 1 - 3) = 3 * 3 ^ (k - 3) := by
      rw [show k + 1 - 3 = (k - 3) + 1 by omega, pow_succ']
    rw [show k + 1 - 1 = k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, hpow]
    omega

private lemma four_mul_add_seven_lt_pow_three (f : ℕ) (hf : 3 ≤ f) :
    4 * f + 7 < 3 ^ (f + 1) := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | @succ f hf ih =>
    rw [pow_succ']
    omega

private lemma two_mul_add_four_le_pow_three (f : ℕ) (hf : 3 ≤ f) :
    2 * f + 4 ≤ 3 ^ f := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | @succ f hf ih =>
    rw [pow_succ']
    omega

private lemma main_large (c f : ℕ) (hc : c = 1 ∨ c = 2) (hf : 3 ≤ f) :
    a (2 * f + c - 1) % 27 = if (2 * f + c - 1) % 2 = 0 then 1 else 13 := by
  let M : ℕ := c * 3 ^ f
  let n : ℕ := 2 * f + c - 1
  let s : ℕ := 2 * f + 4
  have hc_pos : 1 ≤ c := by rcases hc with rfl | rfl <;> omega
  have hs_pos : 1 ≤ s := by dsimp only [s]; omega
  have hs_le_M : s ≤ M := by
    have h1 : 2 * f + 4 ≤ 3 ^ f := two_mul_add_four_le_pow_three f hf
    have h2 : 3 ^ f ≤ c * 3 ^ f := Nat.le_mul_of_pos_left _ hc_pos
    exact h1.trans h2
  have hM_pos : 1 ≤ M := by omega
  have hA38754 : A038754 n = M := by
    dsimp only [A038754, n, M]
    rcases hc with rfl | rfl
    · have hev : (2 * f + 1 - 1) % 2 = 0 := by omega
      have hdiv : (2 * f + 1 - 1) / 2 = f := by omega
      rw [hev, hdiv]; simp
    · have hodd : (2 * f + 2 - 1) % 2 = 1 := by omega
      have hdiv : (2 * f + 2 - 1) / 2 = f := by omega
      rw [hodd, hdiv]; simp
  have h_a_eq : a n = A006134 (M - 1) / 3 ^ n := by
    dsimp only [a]
    rw [hA38754]
  have h_sum_eq : (A006134 (M - 1) : ℚ) = ∑ k ∈ range M, (Nat.choose (2 * k) k : ℚ) := by
    dsimp only [A006134]
    rw [Nat.sub_add_cancel hM_pos]
    push_cast
    rfl
  rw [h_a_eq]
  have hr_eq : (if n % 2 = 0 then 1 else 13) = if c = 1 then 1 else 13 := by
    rcases hc with rfl | rfl
    · simp [show n % 2 = 0 by dsimp only [n]; omega]
    · simp [show n % 2 ≠ 0 by dsimp only [n]; omega]
  rw [hr_eq]
  let r : ℕ := if c = 1 then 1 else 13
  have hr_lt : r < 27 := by rcases hc with rfl | rfl <;> decide
  apply nat_mod_27_of_is3Div hr_lt
  rw [h_sum_eq, mattarei_identity M]
  have hM_div : Is3Div f (M : ℚ) := by
    have : (M : ℚ) = (((3 : ℤ) ^ f * (c : ℤ) : ℤ) : ℚ) := by dsimp only [M]; push_cast; ring
    rw [this]
    exact is3Div_int_mul_three_pow (k := f) (z := (3 : ℤ) ^ f * (c : ℤ)) (dvd_mul_right _ _)
  have hC2M_div : Is3Div (c - 1) (Nat.choose (2 * M) M : ℚ) := by
    rcases hc with rfl | rfl
    · exact is3Div_nat _
    · rcases choose_four_mul_three_pow_is3Div f (by omega) with ⟨q, hq⟩
      have hdvd : (3 : ℤ) ^ 1 ∣ (Nat.choose (4 * 3 ^ f) (2 * 3 ^ f) : ℤ) := by
        rw [hq]; refine ⟨27 * (q : ℤ) + 11, by push_cast; ring⟩
      rw [show 2 * M = 4 * 3 ^ f by dsimp only [M]; ring, show M = 2 * 3 ^ f by rfl,
        show 2 - 1 = 1 by rfl]
      exact is3Div_int_mul_three_pow hdvd
  have hMC_div : Is3Div (f + (c - 1)) ((M : ℚ) * (Nat.choose (2 * M) M : ℚ)) :=
    is3Div_mul hM_div hC2M_div
  have hn_eq : n = f + (f + (c - 1)) := by dsimp only [n]; omega
  -- Split the sum `k ∈ Icc 1 M` into `k ∈ Icc 1 s` and `k ∈ Icc (s + 1) M`.
  have hIcc_split :
      (∑ k ∈ Icc 1 M,
        (Nat.choose (M - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
          ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) =
      (∑ k ∈ Icc 1 s,
        (Nat.choose (M - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
          ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) +
      (∑ k ∈ Icc (s + 1) M,
        (Nat.choose (M - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
          ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) := by
    rw [← sum_union]
    · congr 1
      ext x
      simp only [mem_union, mem_Icc]
      omega
    · rw [disjoint_left]
      intro x h1 h2
      simp only [mem_Icc] at h1 h2
      omega
  -- Part 1: Tail `k ∈ Icc (s + 1) M` has `Is3Div (f + 3)`
  have hTail : Is3Div (f + 3)
      (∑ k ∈ Icc (s + 1) M,
        (Nat.choose (M - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
          ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) := by
    apply is3Div_sum
    intro k hk
    rw [mem_Icc] at hk
    have hk1 : 1 ≤ k := by omega
    have hk_ge : 2 * f + 5 ≤ k := by dsimp only [s] at hk; omega
    let t : ℕ := Nat.log 3 (2 * k - 1)
    have hlt_pow : 2 * k - 1 < 3 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) (2 * k - 1)
    have hle_self : 3 ^ t ≤ 2 * k - 1 :=
      Nat.pow_log_le_self 3 (by omega : 2 * k - 1 ≠ 0)
    have ht_lt : t < k - (f + 3) := by
      have h2k_lt : 2 * k - 1 < 3 ^ (k - (f + 3)) := by
        have hstep1 : 4 * f + 9 < 3 ^ (f + 2) := by
          have h4 := four_mul_add_seven_lt_pow_three f hf
          rw [pow_succ']
          omega
        have hbase : ∀ m, 2 * f + 5 ≤ m → 2 * m - 1 < 3 ^ (m - (f + 3)) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base =>
            rw [show 2 * (2 * f + 5) - 1 = 4 * f + 9 by omega,
              show 2 * f + 5 - (f + 3) = f + 2 by omega]
            exact hstep1
          | @succ m hm ihm =>
            rw [show m + 1 - (f + 3) = (m - (f + 3)) + 1 by omega, pow_succ']
            omega
        exact hbase k hk_ge
      have hpow_lt : 3 ^ t < 3 ^ (k - (f + 3)) := lt_of_le_of_lt hle_self h2k_lt
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hpow_lt
    have ht_bound : f + 3 + t ≤ k - 1 := by omega
    have hnum : Is3Div (f + 3 + t) ((Nat.choose (M - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1)) := by
      have h1 := is3Div_nat (Nat.choose (M - 1) (k - 1))
      have h2 := is3Div_mono ht_bound (is3Div_neg_three_pow (k - 1))
      simpa [zero_add] using is3Div_mul h1 h2
    have hd0 : k * Nat.choose (2 * k) k ≠ 0 :=
      Nat.mul_ne_zero (by omega) (Nat.choose_pos (by omega)).ne'
    have hd_not := not_pow_three_dvd_mul_choose k t hk1 hlt_pow
    simpa [Nat.cast_mul] using is3Div_div_nat hnum hd0 hd_not
  -- Part 2: Split `k ∈ Icc 1 s` using `choose_pred_eq_prodShift`
  have hHead_expand :
      (∑ k ∈ Icc 1 s,
        (Nat.choose (M - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
          ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) =
      (∑ k ∈ Icc 1 s, (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) -
      (M : ℚ) * (∑ k ∈ Icc 1 s,
        harm (k - 1) * (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) +
      (∑ k ∈ Icc 1 s,
        (prodShift M (k - 1) - (1 - (M : ℚ) * harm (k - 1))) * (3 : ℚ) ^ (k - 1) /
          ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) := by
    have hterm : ∀ k ∈ Icc 1 s,
        (Nat.choose (M - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
            ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) =
          (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) -
          (M : ℚ) * (harm (k - 1) * (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) +
          (prodShift M (k - 1) - (1 - (M : ℚ) * harm (k - 1))) * (3 : ℚ) ^ (k - 1) /
            ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
      intro k _
      rw [choose_pred_eq_prodShift M (k - 1) hM_pos]
      have hsign : (-1 : ℚ) ^ (k - 1) * (-3 : ℚ) ^ (k - 1) = (3 : ℚ) ^ (k - 1) := by
        rw [← mul_pow]; norm_num
      calc
        (-1 : ℚ) ^ (k - 1) * prodShift M (k - 1) * (-3 : ℚ) ^ (k - 1) /
              ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))
            = prodShift M (k - 1) * ((-1 : ℚ) ^ (k - 1) * (-3 : ℚ) ^ (k - 1)) /
                ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by ring
        _ = prodShift M (k - 1) * (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
            rw [hsign]
        _ = (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) -
            (M : ℚ) * (harm (k - 1) * (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) +
            (prodShift M (k - 1) - (1 - (M : ℚ) * harm (k - 1))) * (3 : ℚ) ^ (k - 1) /
              ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by ring
    rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib,
      ← mul_sum]
  -- Part 2a: `S_1(s)` has `Is3Div (f + 3)`
  have hS1 : Is3Div (f + 3)
      (∑ k ∈ Icc 1 s, (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) := by
    let tL : ℕ := Nat.log 3 (2 * s - 1)
    have hlt_L : 2 * s - 1 < 3 ^ (tL + 1) := Nat.lt_pow_succ_log_self (by decide) (2 * s - 1)
    have hle_L : 3 ^ tL ≤ 2 * s - 1 := Nat.pow_log_le_self 3 (by dsimp only [s]; omega)
    have htL_le : tL ≤ f := by
      have hbound : 2 * s - 1 < 3 ^ (f + 1) := by
        dsimp only [s]
        rw [show 2 * (2 * f + 4) - 1 = 4 * f + 7 by omega]
        exact four_mul_add_seven_lt_pow_three f hf
      have hpow : 3 ^ tL < 3 ^ (f + 1) := lt_of_le_of_lt hle_L hbound
      have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hpow
      omega
    have hlem9 := mattarei_lemma9 s tL hs_pos (by dsimp only [s]; omega) hlt_L
    have h9S1 :
        ∑ k ∈ Icc 1 s, (3 : ℚ) ^ (k + 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) =
          (9 : ℕ) * ∑ k ∈ Icc 1 s,
            (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Icc] at hk
      have hk1 : 1 ≤ k := hk.1
      have hpow : (3 : ℚ) ^ (k + 1) = 9 * (3 : ℚ) ^ (k - 1) := by
        rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; ring
      push_cast [hpow]; ring
    have hs_ge : (f + 3) + 2 ≤ s + 1 - tL := by dsimp only [s]; omega
    have hmono := is3Div_mono hs_ge hlem9
    have hdiv9 := is3Div_div_nat hmono (d := 9) (t := 2) (by decide) (by decide)
    have h9_eq :
        (∑ k ∈ Icc 1 s, (3 : ℚ) ^ (k + 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) /
          ((9 : ℕ) : ℚ) =
        ∑ k ∈ Icc 1 s, (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
      rw [h9S1]
      have h9ne : ((9 : ℕ) : ℚ) ≠ 0 := by norm_num
      rw [mul_div_cancel_left₀ _ h9ne]
    rwa [← h9_eq]
  -- Part 2b: Error `errProd` sum over `k ∈ Icc 1 s` has `Is3Div (f + 3)`
  have hErr : Is3Div (f + 3)
      (∑ k ∈ Icc 1 s,
        (prodShift M (k - 1) - (1 - (M : ℚ) * harm (k - 1))) * (3 : ℚ) ^ (k - 1) /
          ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) := by
    apply is3Div_sum
    intro k hk
    rw [mem_Icc] at hk
    have hk1 : 1 ≤ k := hk.1
    have hks : k ≤ s := hk.2
    by_cases hk2 : k ≤ 2
    · have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      · simp [prodShift, harm, is3Div_zero]
      · simp [prodShift, harm, is3Div_zero]
    · have hk3 : 3 ≤ k := by omega
      let v1 : ℕ := Nat.log 3 (k - 1)
      let v2 : ℕ := Nat.log 3 (2 * k - 1)
      have hv1_lt : k - 1 < 3 ^ (v1 + 1) := Nat.lt_pow_succ_log_self (by decide) (k - 1)
      have hv1_le : 3 ^ v1 ≤ k - 1 := Nat.pow_log_le_self 3 (by omega : k - 1 ≠ 0)
      have hv2_lt : 2 * k - 1 < 3 ^ (v2 + 1) := Nat.lt_pow_succ_log_self (by decide) (2 * k - 1)
      have hv2_le : 3 ^ v2 ≤ 2 * k - 1 := Nat.pow_log_le_self 3 (by omega : 2 * k - 1 ≠ 0)
      have hk_lt_3f : k - 1 < 3 ^ f := by
        have h1 : 2 * f + 4 ≤ 3 ^ f := two_mul_add_four_le_pow_three f hf
        dsimp only [s] at hks
        omega
      have hv1_lt_f : v1 < f := by
        have hpow : 3 ^ v1 < 3 ^ f := lt_of_le_of_lt hv1_le hk_lt_3f
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hpow
      have hv1_le_f : v1 ≤ f := Nat.le_of_lt hv1_lt_f
      have hpoly3 : 3 ^ (2 * v1 + v2) < 3 ^ (f + k - 3) := by
        calc
          3 ^ (2 * v1 + v2) = (3 ^ v1) ^ 2 * 3 ^ v2 := by
            rw [pow_add, mul_comm 2 v1, pow_mul]
          _ ≤ (k - 1) ^ 2 * (2 * k - 1) := Nat.mul_le_mul (Nat.pow_le_pow_left hv1_le 2) hv2_le
          _ < 3 ^ k := pow_three_gt_poly_three k hk3
          _ ≤ 3 ^ (f + k - 3) := Nat.pow_le_pow_right (by decide) (by omega)
      have hexp_lt : 2 * v1 + v2 < f + k - 3 :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hpoly3
      have hexp_ge : f + 3 + v2 ≤ 2 * (f - v1) + (k - 1) := by omega
      have hE := errProd_is3Div M f v1 (k - 1) hM_div hv1_le_f hv1_lt
      have hP := is3Div_three_pow (k - 1)
      have hEP := is3Div_mono hexp_ge (is3Div_mul hE hP)
      have hd0 : k * Nat.choose (2 * k) k ≠ 0 :=
        Nat.mul_ne_zero (by omega) (Nat.choose_pos (by omega)).ne'
      have hd_not := not_pow_three_dvd_mul_choose k v2 hk1 hv2_lt
      simpa [Nat.cast_mul] using is3Div_div_nat hEP hd0 hd_not
  -- Part 2c: `- M * (S_2(s) - 4)` has `Is3Div (f + 3)` because `S_2(s) - 4` has `Is3Div 3`
  have hS2_sub4 : Is3Div 3
      ((∑ k ∈ Icc 1 s,
        harm (k - 1) * (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) - 4) := by
    have hs_ge6 : 6 ≤ s := by dsimp only [s]; omega
    have hsplit :
        (∑ k ∈ Icc 1 s,
          harm (k - 1) * (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) =
        (∑ k ∈ Icc 1 6,
          harm (k - 1) * (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) +
        (∑ k ∈ Icc 7 s,
          harm (k - 1) * (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) := by
      rw [← sum_union]
      · congr 1; ext x; simp only [mem_union, mem_Icc]; omega
      · rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega
    have hHead6 : Is3Div 3
        ((∑ k ∈ Icc 1 6,
          harm (k - 1) * (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) - 4) := by
      refine ⟨-203, 1760, by decide, ?_⟩
      rw [show Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
      simp only [sum_insert, mem_insert, mem_singleton, Nat.reduceEqDiff,
        or_self, not_false_eq_true, sum_singleton, harm]
      simp only [show Icc 1 0 = ∅ by decide, show Icc 1 1 = {1} by decide,
        show Icc 1 2 = {1, 2} by decide, show Icc 1 3 = {1, 2, 3} by decide,
        show Icc 1 4 = {1, 2, 3, 4} by decide,
        show Icc 1 5 = {1, 2, 3, 4, 5} by decide]
      norm_num [show Nat.choose 2 1 = 2 by decide, show Nat.choose 4 2 = 6 by decide,
        show Nat.choose 6 3 = 20 by decide, show Nat.choose 8 4 = 70 by decide,
        show Nat.choose 10 5 = 252 by decide, show Nat.choose 12 6 = 924 by decide]
    have hTail7 : Is3Div 3
        (∑ k ∈ Icc 7 s,
          harm (k - 1) * (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) := by
      apply is3Div_sum
      intro k hk
      rw [mem_Icc] at hk
      have hk7 : 7 ≤ k := hk.1
      let v1 : ℕ := Nat.log 3 (k - 1)
      let v2 : ℕ := Nat.log 3 (2 * k - 1)
      have hv1_lt : k - 1 < 3 ^ (v1 + 1) := Nat.lt_pow_succ_log_self (by decide) (k - 1)
      have hv1_le : 3 ^ v1 ≤ k - 1 := Nat.pow_log_le_self 3 (by omega : k - 1 ≠ 0)
      have hv2_lt : 2 * k - 1 < 3 ^ (v2 + 1) := Nat.lt_pow_succ_log_self (by decide) (2 * k - 1)
      have hv2_le : 3 ^ v2 ≤ 2 * k - 1 := Nat.pow_log_le_self 3 (by omega : 2 * k - 1 ≠ 0)
      have hpoly2 : 3 ^ (v1 + v2) < 3 ^ (k - 3) := by
        calc
          3 ^ (v1 + v2) = 3 ^ v1 * 3 ^ v2 := pow_add 3 v1 v2
          _ ≤ (k - 1) * (2 * k - 1) := Nat.mul_le_mul hv1_le hv2_le
          _ < 3 ^ (k - 3) := pow_three_gt_poly_two k hk7
      have hexp_lt : v1 + v2 < k - 3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hpoly2
      have hexp_ge : 3 + v1 + v2 ≤ k - 1 := by omega
      have hH_div : Is3Div 0 ((3 : ℚ) ^ v1 * harm (k - 1)) := by
        dsimp only [harm]
        rw [mul_sum]
        apply is3Div_sum
        intro i hi
        rw [mem_Icc] at hi
        rw [mul_one_div]
        have hi0 : i ≠ 0 := by omega
        have hi_not : ¬ 3 ^ (v1 + 1) ∣ i := by
          intro hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        exact is3Div_div_nat (k := 0) (t := v1) (by simpa using is3Div_three_pow v1) hi0 hi_not
      have hterm_rew :
          harm (k - 1) * (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) =
            ((3 : ℚ) ^ v1 * harm (k - 1) * (3 : ℚ) ^ (k - 1 - v1)) /
              ((k * Nat.choose (2 * k) k : ℕ) : ℚ) := by
        have hv1_le_k1 : v1 ≤ k - 1 := by omega
        have h3_split : (3 : ℚ) ^ (k - 1) = (3 : ℚ) ^ v1 * (3 : ℚ) ^ (k - 1 - v1) := by
          rw [← pow_add, Nat.add_sub_cancel' hv1_le_k1]
        push_cast
        rw [h3_split]
        ring
      rw [hterm_rew]
      have hnum : Is3Div (3 + v2) ((3 : ℚ) ^ v1 * harm (k - 1) * (3 : ℚ) ^ (k - 1 - v1)) := by
        have hpow : Is3Div (3 + v2) ((3 : ℚ) ^ (k - 1 - v1)) :=
          is3Div_mono (by omega : 3 + v2 ≤ k - 1 - v1) (is3Div_three_pow (k - 1 - v1))
        simpa [zero_add] using is3Div_mul hH_div hpow
      have hd0 : k * Nat.choose (2 * k) k ≠ 0 :=
        Nat.mul_ne_zero (by omega) (Nat.choose_pos (by omega)).ne'
      have hd_not := not_pow_three_dvd_mul_choose k v2 (by omega) hv2_lt
      exact is3Div_div_nat hnum hd0 hd_not
    rw [hsplit, add_sub_right_comm]
    exact is3Div_add hHead6 hTail7
  -- Now combine `hMC_div * (hS1 - M * (S2 - 4) + hErr + hTail - 4 * M)` and `-4 * M^2 * C(2M, M) - r * 3^n`!
  have hM_S2_err : Is3Div (f + 3)
      (-(M : ℚ) * ((∑ k ∈ Icc 1 s,
        harm (k - 1) * (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) - 4)) := by
    simpa [add_comm] using is3Div_mul (is3Div_neg hM_div) hS2_sub4
  have hMain_part : Is3Div (n + 3)
      ((M : ℚ) * (Nat.choose (2 * M) M : ℚ) *
          (∑ k ∈ Icc 1 M,
            (Nat.choose (M - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
              ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) -
        (-4 * (M : ℚ) ^ 2 * (Nat.choose (2 * M) M : ℚ))) := by
    have hid :
        (M : ℚ) * (Nat.choose (2 * M) M : ℚ) *
            (∑ k ∈ Icc 1 M,
              (Nat.choose (M - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
                ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) -
          (-4 * (M : ℚ) ^ 2 * (Nat.choose (2 * M) M : ℚ)) =
        ((M : ℚ) * (Nat.choose (2 * M) M : ℚ)) *
          ((∑ k ∈ Icc 1 s, (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) +
            (-(M : ℚ) * ((∑ k ∈ Icc 1 s,
              harm (k - 1) * (3 : ℚ) ^ (k - 1) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) - 4)) +
            (∑ k ∈ Icc 1 s,
              (prodShift M (k - 1) - (1 - (M : ℚ) * harm (k - 1))) * (3 : ℚ) ^ (k - 1) /
                ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) +
            (∑ k ∈ Icc (s + 1) M,
              (Nat.choose (M - 1) (k - 1) : ℚ) * (-3 : ℚ) ^ (k - 1) /
                ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)))) := by
      rw [hIcc_split, hHead_expand]
      ring
    rw [hid, show n + 3 = (f + (c - 1)) + (f + 3) by omega]
    exact is3Div_mul hMC_div (is3Div_add (is3Div_add (is3Div_add hS1 hM_S2_err) hErr) hTail)
  have hConst_part : Is3Div (n + 3) ((-4 * (M : ℚ) ^ 2 * (Nat.choose (2 * M) M : ℚ)) -
      (r : ℚ) * (3 : ℚ) ^ n) := by
    rcases hc with rfl | rfl
    · have hn2f : n = 2 * f := by dsimp only [n]; omega
      have hM_eq : M = 3 ^ f := by dsimp only [M]; ring
      have hc20 : (Nat.choose (2 * 3 ^ f) (3 ^ f) : ZMod 27) = 20 :=
        choose_two_mul_three_pow_mod27 f (by omega)
      have hmod27 : Nat.choose (2 * 3 ^ f) (3 ^ f) % 27 = 20 := by
        rw [show 20 = 20 % 27 by decide, ← ZMod.natCast_eq_natCast_iff']
        simpa using hc20
      have hcho_eq : Nat.choose (2 * 3 ^ f) (3 ^ f) =
          27 * (Nat.choose (2 * 3 ^ f) (3 ^ f) / 27) + 20 := by
        have hdiv := (Nat.div_add_mod (Nat.choose (2 * 3 ^ f) (3 ^ f)) 27).symm
        rwa [hmod27] at hdiv
      have h27 : (27 : ℤ) ∣ -4 * (Nat.choose (2 * 3 ^ f) (3 ^ f) : ℤ) - 1 := by
        rw [hcho_eq]
        refine ⟨-(4 * ((Nat.choose (2 * 3 ^ f) (3 ^ f) / 27 : ℕ) : ℤ) + 3), ?_⟩
        push_cast
        ring
      have hdvd : (3 : ℤ) ^ (n + 3) ∣
          (3 : ℤ) ^ n * (-4 * (Nat.choose (2 * 3 ^ f) (3 ^ f) : ℤ) - 1) := by
        rw [pow_add]
        exact mul_dvd_mul_left _ (by simpa using h27)
      have hq_eq : (-4 * (M : ℚ) ^ 2 * (Nat.choose (2 * M) M : ℚ)) - (r : ℚ) * (3 : ℚ) ^ n =
          (((3 : ℤ) ^ n * (-4 * (Nat.choose (2 * 3 ^ f) (3 ^ f) : ℤ) - 1) : ℤ) : ℚ) := by
        rw [hM_eq, hn2f]
        have hr1 : r = 1 := rfl
        rw [hr1]
        push_cast
        rw [show 2 * f = f * 2 by ring, pow_mul]
        ring
      rw [hq_eq]
      exact is3Div_int_mul_three_pow hdvd
    · have hn2f1 : n = 2 * f + 1 := by dsimp only [n]; omega
      have hM_eq : M = 2 * 3 ^ f := by dsimp only [M]
      rcases choose_four_mul_three_pow_is3Div f (by omega) with ⟨q, hq⟩
      have h27 : (27 : ℤ) ∣ -16 * (27 * (q : ℤ) + 11) - 13 := by
        refine ⟨-(16 * (q : ℤ) + 7), by ring⟩
      have hdvd : (3 : ℤ) ^ (n + 3) ∣ (3 : ℤ) ^ n * (-16 * (27 * (q : ℤ) + 11) - 13) := by
        rw [pow_add]
        exact mul_dvd_mul_left _ (by simpa using h27)
      have hq_eq : (-4 * (M : ℚ) ^ 2 * (Nat.choose (2 * M) M : ℚ)) - (r : ℚ) * (3 : ℚ) ^ n =
          (((3 : ℤ) ^ n * (-16 * (27 * (q : ℤ) + 11) - 13) : ℤ) : ℚ) := by
        rw [hM_eq, show 2 * (2 * 3 ^ f) = 4 * 3 ^ f by ring, hq, hn2f1]
        have hr13 : r = 13 := by decide
        rw [hr13]
        have h3pow : (3 : ℚ) ^ (2 * f + 1) = ((3 : ℚ) ^ f) ^ 2 * 3 := by
          rw [pow_succ', show 2 * f = f * 2 by ring, pow_mul]
          ring
        push_cast
        rw [h3pow]
        ring
      rw [hq_eq]
      exact is3Div_int_mul_three_pow hdvd
  have htot := is3Div_add hMain_part hConst_part
  convert htot using 1
  ring

theorem solution : type_of% @OMA.S_oeis_a320627.main := by
  intro n hn
  have hlt6_or_ge6 : n < 6 ∨ 6 ≤ n := lt_or_ge n 6
  rcases hlt6_or_ge6 with hlt6 | hge6
  · have hn_cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hn_cases with rfl | rfl | rfl | rfl <;> decide
  · rcases Nat.even_or_odd n with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · have hf3 : 3 ≤ f := by omega
      have heq : f + f = 2 * f + 1 - 1 := by omega
      rw [heq]
      exact main_large 1 f (Or.inl rfl) hf3
    · have hf3 : 3 ≤ f := by omega
      have heq : 2 * f + 1 = 2 * f + 2 - 1 := by omega
      rw [heq]
      exact main_large 2 f (Or.inr rfl) hf3

end OMA.S_oeis_a320627

theorem OMA.solution : type_of% @OMA.S_oeis_a320627.main :=
  OMA.S_oeis_a320627.solution


import OMAStatements.S_oeis_a318314

open scoped BigOperators
open OMA.S_oeis_a318314

namespace OEISA318314

/-- Central binomial ratio `C(2k, k) / 4^k`. -/
private def b (k : ℕ) : ℚ := (Nat.choose (2 * k) k : ℚ) / (4 ^ k : ℚ)

private lemma b_zero : b 0 = 1 := by simp [b]

private lemma choose_two_mul_succ (r : ℕ) :
    (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) = 2 * (2 * r + 1) * Nat.choose (2 * r) r := by
  have h1 : Nat.choose (2 * (r + 1)) (r + 1) * (r + 1).factorial * (r + 1).factorial =
      (2 * (r + 1)).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ 2 * (r + 1) by omega)
    have hsub : 2 * (r + 1) - (r + 1) = r + 1 := by omega
    rwa [hsub] at h
  have h2 : Nat.choose (2 * r) r * r.factorial * r.factorial = (2 * r).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
    have hsub : 2 * r - r = r := by omega
    rwa [hsub] at h
  have hfac : (2 * (r + 1)).factorial = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := by
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfac_r : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
  have hpos : 0 < r.factorial * (r + 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (r + 1))
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) * (r.factorial * (r + 1).factorial)
      = Nat.choose (2 * (r + 1)) (r + 1) * ((r + 1) * r.factorial) * (r + 1).factorial := by ring
    _ = Nat.choose (2 * (r + 1)) (r + 1) * (r + 1).factorial * (r + 1).factorial := by rw [← hfac_r]
    _ = (2 * (r + 1)).factorial := h1
    _ = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := hfac
    _ = (2 * r + 2) * (2 * r + 1) * (Nat.choose (2 * r) r * r.factorial * r.factorial) := by rw [← h2]
    _ = 2 * (2 * r + 1) * Nat.choose (2 * r) r * (r.factorial * ((r + 1) * r.factorial)) := by ring
    _ = 2 * (2 * r + 1) * Nat.choose (2 * r) r * (r.factorial * (r + 1).factorial) := by rw [← hfac_r]

private lemma b_recurrence (r : ℕ) :
    2 * ((r : ℚ) + 1) * b (r + 1) = (2 * (r : ℚ) + 1) * b r := by
  unfold b
  have h4 : (4 : ℚ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have h4' : (4 : ℚ) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) (by norm_num)
  have hnat : ((r + 1 : ℕ) : ℚ) * (Nat.choose (2 * (r + 1)) (r + 1) : ℚ) =
      2 * (2 * (r : ℚ) + 1) * (Nat.choose (2 * r) r : ℚ) := by
    exact_mod_cast choose_two_mul_succ r
  rw [Nat.cast_add, Nat.cast_one] at hnat
  field_simp [h4, h4']
  rw [pow_succ]
  calc 2 * ((r : ℚ) + 1) * (Nat.choose (2 * (r + 1)) (r + 1) : ℚ) * 4 ^ r
      = 2 * (((r : ℚ) + 1) * (Nat.choose (2 * (r + 1)) (r + 1) : ℚ)) * 4 ^ r := by ring
    _ = 2 * (2 * (2 * (r : ℚ) + 1) * (Nat.choose (2 * r) r : ℚ)) * 4 ^ r := by rw [hnat]
    _ = 4 ^ r * 4 * (2 * (r : ℚ) + 1) * (Nat.choose (2 * r) r : ℚ) := by ring

private lemma two_mul_sum_index_b (n : ℕ) :
    2 * (∑ j ∈ Finset.range (n + 1), (j : ℚ) * b j * b (n - j)) =
      (n : ℚ) * (∑ j ∈ Finset.range (n + 1), b j * b (n - j)) := by
  have href : ∑ j ∈ Finset.range (n + 1), (j : ℚ) * b j * b (n - j) =
      ∑ j ∈ Finset.range (n + 1), ((n - j : ℕ) : ℚ) * b (n - j) * b j := by
    have h := Finset.sum_range_reflect (fun j => (j : ℚ) * b j * b (n - j)) (n + 1)
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : n + 1 - 1 - j = n - j := by omega
    have h2 : n - (n - j) = j := by omega
    rw [h1, h2]
  have hadd : 2 * (∑ j ∈ Finset.range (n + 1), (j : ℚ) * b j * b (n - j)) =
      (∑ j ∈ Finset.range (n + 1), (j : ℚ) * b j * b (n - j)) +
      (∑ j ∈ Finset.range (n + 1), ((n - j : ℕ) : ℚ) * b (n - j) * b j) := by
    rw [← href]; ring
  rw [hadd, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hsub : ((n - j : ℕ) : ℚ) = (n : ℚ) - (j : ℚ) := Nat.cast_sub (Nat.lt_succ_iff.mp hj)
  rw [hsub]
  ring

private lemma sum_b_conv (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), b j * b (k - j) = 1 := by
  induction k with
  | zero => simp [b_zero]
  | succ k ih =>
    let S (n : ℕ) : ℚ := ∑ j ∈ Finset.range (n + 1), b j * b (n - j)
    have hstep : ((k : ℚ) + 1) * S (k + 1) = ((k : ℚ) + 1) * S k := by
      have h1 := two_mul_sum_index_b (k + 1)
      have h2 := two_mul_sum_index_b k
      have hLHS : ((k : ℚ) + 1) * S (k + 1) =
          2 * (∑ j ∈ Finset.range (k + 2), (j : ℚ) * b j * b (k + 1 - j)) := by
        simpa [S, Nat.cast_add, Nat.cast_one] using h1.symm
      rw [hLHS, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
      have hterm : ∑ r ∈ Finset.range (k + 1), 2 * (((r + 1 : ℕ) : ℚ) * b (r + 1) * b (k + 1 - (r + 1))) =
          ∑ r ∈ Finset.range (k + 1), (2 * (r : ℚ) + 1) * b r * b (k - r) := by
        apply Finset.sum_congr rfl
        intro r _
        have hsub : k + 1 - (r + 1) = k - r := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one]
        have hrec := b_recurrence r
        calc 2 * (((r : ℚ) + 1) * b (r + 1) * b (k - r))
            = (2 * ((r : ℚ) + 1) * b (r + 1)) * b (k - r) := by ring
          _ = ((2 * (r : ℚ) + 1) * b r) * b (k - r) := by rw [hrec]
          _ = (2 * (r : ℚ) + 1) * b r * b (k - r) := by ring
      rw [hterm]
      have hsplit : ∑ r ∈ Finset.range (k + 1), (2 * (r : ℚ) + 1) * b r * b (k - r) =
          2 * (∑ r ∈ Finset.range (k + 1), (r : ℚ) * b r * b (k - r)) + S k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _
        ring
      rw [hsplit, h2]
      dsimp only [S]
      ring
    have hk_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hSeq : S (k + 1) = S k := mul_left_cancel₀ hk_ne hstep
    exact hSeq.trans ih

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (F : ℕ → α) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), F j = ∑ r ∈ Finset.range m, (F (2 * r) + F (2 * r + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]

private lemma sum_b_half_conv (e : ℕ) :
    ∑ j ∈ Finset.range (e + 1), b (j / 2) * b ((e - j) / 2) = if e = 0 then 1 else 2 := by
  rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero => simp [b_zero]
    | succ k =>
      have hne : k + 1 + (k + 1) ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have hsplit :
          ∑ j ∈ Finset.range (k + 1 + (k + 1) + 1), b (j / 2) * b ((k + 1 + (k + 1) - j) / 2) =
            (∑ r ∈ Finset.range (k + 2), b r * b (k + 1 - r)) +
            (∑ r ∈ Finset.range (k + 1), b r * b (k - r)) := by
        have hlen : k + 1 + (k + 1) + 1 = 2 * (k + 1) + 1 := by omega
        rw [hlen, Finset.sum_range_succ,
          sum_range_two_mul (fun j => b (j / 2) * b ((k + 1 + (k + 1) - j) / 2)) (k + 1),
          Finset.sum_add_distrib]
        have hlast : b ((2 * (k + 1)) / 2) * b ((k + 1 + (k + 1) - 2 * (k + 1)) / 2) =
            b (k + 1) * b (k + 1 - (k + 1)) := by
          have h1 : (2 * (k + 1)) / 2 = k + 1 := by omega
          have h2 : (k + 1 + (k + 1) - 2 * (k + 1)) / 2 = k + 1 - (k + 1) := by omega
          rw [h1, h2]
        rw [hlast]
        have hsum1 : (∑ r ∈ Finset.range (k + 1),
              b ((2 * r) / 2) * b ((k + 1 + (k + 1) - 2 * r) / 2)) +
              b (k + 1) * b (k + 1 - (k + 1)) =
            ∑ r ∈ Finset.range (k + 2), b r * b (k + 1 - r) := by
          conv_rhs => rw [Finset.sum_range_succ]
          congr 1
          apply Finset.sum_congr rfl
          intro r hr
          rw [Finset.mem_range] at hr
          have h1 : (2 * r) / 2 = r := by omega
          have h2 : (k + 1 + (k + 1) - 2 * r) / 2 = k + 1 - r := by omega
          rw [h1, h2]
        have hsum2 : ∑ r ∈ Finset.range (k + 1),
              b ((2 * r + 1) / 2) * b ((k + 1 + (k + 1) - (2 * r + 1)) / 2) =
            ∑ r ∈ Finset.range (k + 1), b r * b (k - r) := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [Finset.mem_range] at hr
          have h1 : (2 * r + 1) / 2 = r := by omega
          have h2 : (k + 1 + (k + 1) - (2 * r + 1)) / 2 = k - r := by omega
          rw [h1, h2]
        linarith
      rw [hsplit, sum_b_conv (k + 1), sum_b_conv k]
      norm_num
  · have hne : 2 * k + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hlen : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hlen, sum_range_two_mul (fun j => b (j / 2) * b ((2 * k + 1 - j) / 2)) (k + 1),
      Finset.sum_add_distrib]
    have h1 : ∑ r ∈ Finset.range (k + 1), b ((2 * r) / 2) * b ((2 * k + 1 - 2 * r) / 2) =
        ∑ r ∈ Finset.range (k + 1), b r * b (k - r) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      have ha : (2 * r) / 2 = r := by omega
      have hb : (2 * k + 1 - 2 * r) / 2 = k - r := by omega
      rw [ha, hb]
    have h2 : ∑ r ∈ Finset.range (k + 1), b ((2 * r + 1) / 2) * b ((2 * k + 1 - (2 * r + 1)) / 2) =
        ∑ r ∈ Finset.range (k + 1), b r * b (k - r) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      have ha : (2 * r + 1) / 2 = r := by omega
      have hb : (2 * k + 1 - (2 * r + 1)) / 2 = k - r := by omega
      rw [ha, hb]
    rw [h1, h2, sum_b_conv k]
    norm_num

/-- Binary digit sum helper lemmas. -/
private lemma digits_two_sum_two_mul (k : ℕ) :
    (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < 2 * (k + 1))]
    have hmod : (2 * (k + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (k + 1)) / 2 = k + 1 := by omega
    rw [hmod, hdiv, List.sum_cons, zero_add]

private lemma digits_two_sum_two_mul_add_one (k : ℕ) :
    (Nat.digits 2 (2 * k + 1)).sum = (Nat.digits 2 k).sum + 1 := by
  rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < 2 * k + 1)]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv, List.sum_cons, add_comm]

private lemma digits_two_sum_le (k : ℕ) : (Nat.digits 2 k).sum ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Nat.digits_def' (by omega : 1 < 2) hk, List.sum_cons]
      have h1 := ih (k / 2) (Nat.div_lt_self hk (by omega))
      have h2 := Nat.div_add_mod k 2
      omega

private lemma A005187_eq (e : ℕ) : A005187 e = 2 * e - (Nat.digits 2 e).sum := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [A005187]
    | succ e =>
      rw [A005187, ih ((e + 1) / 2) (Nat.div_lt_self (Nat.succ_pos e) (by omega))]
      rcases Nat.even_or_odd (e + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hdiv : (e + 1) / 2 = k := by omega
        have hle := digits_two_sum_le k
        have hdig : (Nat.digits 2 (e + 1)).sum = (Nat.digits 2 k).sum := by
          rw [show e + 1 = 2 * k by omega, digits_two_sum_two_mul]
        rw [hdiv, hdig]
        omega
      · have hdiv : (e + 1) / 2 = k := by omega
        have hle := digits_two_sum_le k
        have hdig : (Nat.digits 2 (e + 1)).sum = (Nat.digits 2 k).sum + 1 := by
          rw [hk, digits_two_sum_two_mul_add_one]
        rw [hdiv, hdig]
        omega

private lemma padicValNat_two_choose_two_mul (k : ℕ) :
    padicValNat 2 (Nat.choose (2 * k) k) = (Nat.digits 2 k).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (n := k) (k := k)
  have h2k : k + k = 2 * k := by omega
  rw [h2k, digits_two_sum_two_mul] at h
  omega

private lemma b_eq_odd_div_two_pow (k : ℕ) :
    ∃ u : ℕ, Odd u ∧ b k = (u : ℚ) / (2 ^ (2 * k - (Nat.digits 2 k).sum) : ℚ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let c := Nat.choose (2 * k) k
  have hc_ne : c ≠ 0 := Nat.choose_ne_zero (by omega)
  let s := (Nat.digits 2 k).sum
  have hv : padicValNat 2 c = s := padicValNat_two_choose_two_mul k
  have hdvd : 2 ^ s ∣ c := by
    rw [← hv]
    exact pow_padicValNat_dvd
  rcases hdvd with ⟨u, hu_eq⟩
  have hu_odd : Odd u := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2u with ⟨v, rfl⟩
    have hdvd1 : 2 ^ (s + 1) ∣ c := ⟨v, by rw [hu_eq, pow_succ]; ring⟩
    have hle := padicValNat_dvd_iff_le hc_ne |>.mp hdvd1
    omega
  refine ⟨u, hu_odd, ?_⟩
  have hs_le : s ≤ 2 * k := by
    have := digits_two_sum_le k
    omega
  unfold b
  have h4 : (4 : ℚ) ^ k = (2 : ℚ) ^ (2 * k) := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4, show (Nat.choose (2 * k) k : ℚ) = (2 ^ s : ℚ) * (u : ℚ) by
    exact_mod_cast hu_eq]
  have hexp : (2 : ℚ) ^ (2 * k) = (2 : ℚ) ^ s * (2 : ℚ) ^ (2 * k - s) := by
    rw [← pow_add, Nat.add_sub_cancel' hs_le]
  rw [hexp]
  have h2s : (2 : ℚ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
  have h2d : (2 : ℚ) ^ (2 * k - s) ≠ 0 := pow_ne_zero (2 * k - s) (by norm_num)
  field_simp [h2s, h2d]
  rfl

private lemma rat_den_odd_div_two_pow {u d : ℕ} (hu : Odd u) :
    ((u : ℚ) / (2 ^ d : ℚ)).den = 2 ^ d := by
  let q : ℚ := (u : ℚ) / (2 ^ d : ℚ)
  have hq_nn : 0 ≤ q := by positivity
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nn
  have hnum_eq : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg hnum_nn).symm
  have hcross_q : (q.num : ℚ) * (2 ^ d : ℚ) = (u : ℚ) * (q.den : ℚ) := by
    have h1 := q.num_div_den
    have h2d : (2 ^ d : ℚ) ≠ 0 := pow_ne_zero d (by norm_num)
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq_def : (q.num : ℚ) / (q.den : ℚ) = (u : ℚ) / (2 ^ d : ℚ) := h1
    field_simp [h2d, hden] at hq_def
    linarith
  have hcross_nat : q.num.natAbs * 2 ^ d = u * q.den := by
    have hq' : ((q.num.natAbs : ℕ) : ℚ) * ((2 ^ d : ℕ) : ℚ) = (u : ℚ) * (q.den : ℚ) := by
      rw [← Int.cast_natCast, ← hnum_eq, Nat.cast_pow, Nat.cast_ofNat]
      exact hcross_q
    exact_mod_cast hq'
  have hcop_u : Nat.Coprime u (2 ^ d) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2
    rcases hu with ⟨k, rfl⟩
    omega
  have hdvd1 : q.den ∣ 2 ^ d :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨u, by linarith⟩
  have hdvd2 : 2 ^ d ∣ q.den :=
    hcop_u.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- Explicit multiplicative candidate for the Dirichlet square root `f`. -/
private def gPP (p e : ℕ) : ℚ := if p = 2 then b e else b (e / 2)

private def expPP (p e : ℕ) : ℕ := (2 - p % 2) * e - (Nat.digits 2 e).sum

private def g (n : ℕ) : ℚ := ∏ p ∈ n.primeFactors, gPP p (n.factorization p)

private lemma gPP_zero (p : ℕ) : gPP p 0 = 1 := by simp [gPP, b_zero]

private lemma g_one : g 1 = 1 := by simp [g]

private lemma g_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : g (p ^ e) = gPP p e := by
  cases e with
  | zero => simp [g_one, gPP_zero]
  | succ e =>
    unfold g
    rw [Nat.primeFactors_pow p (Nat.succ_ne_zero e), hp.primeFactors, Finset.prod_singleton,
      hp.factorization_pow, Finsupp.single_eq_same]

private lemma g_mul_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    g (m * n) = g m * g n := by
  unfold g
  rw [Nat.primeFactors_mul (Nat.ne_of_gt hm) (Nat.ne_of_gt hn),
    Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_mul (Nat.ne_of_gt hm) (Nat.ne_of_gt hn), Finsupp.add_apply]
    have hpn : p ∉ n.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    have h0 : n.factorization p = 0 := by
      by_contra hne
      exact hpn (Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primeFactors.mp hp).1, Nat.Prime.dvd_iff_one_le_factorization
          (Nat.mem_primeFactors.mp hp).1 (Nat.ne_of_gt hn) |>.mpr (Nat.pos_of_ne_zero hne),
          Nat.ne_of_gt hn⟩)
    rw [h0, add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_mul (Nat.ne_of_gt hm) (Nat.ne_of_gt hn), Finsupp.add_apply]
    have hpm : p ∉ m.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have h0 : m.factorization p = 0 := by
      by_contra hne
      exact hpm (Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primeFactors.mp hp).1, Nat.Prime.dvd_iff_one_le_factorization
          (Nat.mem_primeFactors.mp hp).1 (Nat.ne_of_gt hm) |>.mpr (Nat.pos_of_ne_zero hne),
          Nat.ne_of_gt hm⟩)
    rw [h0, zero_add]

/-- Coprime divisor bijection `(m.divisors ×ˢ n.divisors) ≃ (m * n).divisors`. -/
private lemma divisors_mul_eq_image {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    (m * n).divisors = (m.divisors ×ˢ n.divisors).image (fun x : ℕ × ℕ => x.1 * x.2) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨hd, hmn0⟩
    refine ⟨Nat.gcd d m, Nat.gcd d n, ⟨⟨Nat.gcd_dvd_right d m, Nat.ne_of_gt hm⟩,
      ⟨Nat.gcd_dvd_right d n, Nat.ne_of_gt hn⟩⟩, ?_⟩
    rw [← hcop.gcd_mul d, Nat.gcd_eq_left hd]
  · rintro ⟨a, b, ⟨⟨ham, _⟩, ⟨hbn, _⟩⟩, rfl⟩
    exact ⟨mul_dvd_mul ham hbn, Nat.ne_of_gt (Nat.mul_pos hm hn)⟩

private lemma divisors_mul_injOn {m n : ℕ} (hm : 0 < m) (_hn : 0 < n) (hcop : Nat.Coprime m n) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((m.divisors ×ˢ n.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at h₁ h₂
  have hc1 : Nat.Coprime a₁ b₂ := hcop.coprime_dvd_left h₁.1.1 |>.coprime_dvd_right h₂.2.1
  have hc2 : Nat.Coprime a₂ b₁ := hcop.coprime_dvd_left h₂.1.1 |>.coprime_dvd_right h₁.2.1
  have h12 : a₁ ∣ a₂ := hc1.dvd_of_dvd_mul_right ⟨b₁, by linarith⟩
  have h21 : a₂ ∣ a₁ := hc2.dvd_of_dvd_mul_right ⟨b₂, by linarith⟩
  have ha : a₁ = a₂ := Nat.dvd_antisymm h12 h21
  have ha_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos h₁.1.1 hm
  have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left ha_pos (by rw [← ha] at heq; exact heq)
  exact Prod.ext ha hb

private lemma A068068_mul_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    A068068 (m * n) = A068068 m * A068068 n := by
  unfold A068068
  let Pm := m.divisors.filter (fun d => Odd d ∧ Nat.Coprime d (m / d))
  let Pn := n.divisors.filter (fun d => Odd d ∧ Nat.Coprime d (n / d))
  let Pmn := (m * n).divisors.filter (fun d => Odd d ∧ Nat.Coprime d ((m * n) / d))
  have hsub : (Pm ×ˢ Pn : Finset (ℕ × ℕ)) ⊆ m.divisors ×ˢ n.divisors :=
    Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((Pm ×ˢ Pn : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
    (divisors_mul_injOn hm hn hcop).mono (Finset.coe_subset.mpr hsub)
  have hEq : Pmn = (Pm ×ˢ Pn).image (fun x : ℕ × ℕ => x.1 * x.2) := by
    ext d
    simp only [Pmn, Pm, Pn, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨hd_mem, hd_odd, hd_cop⟩
      rw [divisors_mul_eq_image hm hn hcop, Finset.mem_image] at hd_mem
      rcases hd_mem with ⟨⟨a, b⟩, hab_mem, rfl⟩
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hab_mem
      have hdiv_eq : (m * n) / (a * b) = (m / a) * (n / b) :=
        Nat.mul_div_mul_comm hab_mem.1.1 hab_mem.2.1
      rw [hdiv_eq] at hd_cop
      have hodd_ab := Nat.odd_mul.mp hd_odd
      have ha_odd : Odd a := hodd_ab.1
      have hb_odd : Odd b := hodd_ab.2
      have ha_cop : Nat.Coprime a (m / a) :=
        (hd_cop.coprime_dvd_left (dvd_mul_right a b)).coprime_dvd_right (dvd_mul_right (m / a) (n / b))
      have hb_cop : Nat.Coprime b (n / b) :=
        (hd_cop.coprime_dvd_left (dvd_mul_left b a)).coprime_dvd_right (dvd_mul_left (n / b) (m / a))
      exact ⟨a, b, ⟨⟨Nat.mem_divisors.mpr hab_mem.1, ha_odd, ha_cop⟩,
        ⟨Nat.mem_divisors.mpr hab_mem.2, hb_odd, hb_cop⟩⟩, rfl⟩
    · rintro ⟨a, b, ⟨⟨ha_mem, ha_odd, ha_cop⟩, ⟨hb_mem, hb_odd, hb_cop⟩⟩, rfl⟩
      have ha_dvd : a ∣ m := (Nat.mem_divisors.mp ha_mem).1
      have hb_dvd : b ∣ n := (Nat.mem_divisors.mp hb_mem).1
      have hdiv_eq : (m * n) / (a * b) = (m / a) * (n / b) := Nat.mul_div_mul_comm ha_dvd hb_dvd
      refine ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul ha_dvd hb_dvd, Nat.ne_of_gt (Nat.mul_pos hm hn)⟩,
        ha_odd.mul hb_odd, ?_⟩
      rw [hdiv_eq]
      have h1 : Nat.Coprime a (n / b) :=
        (hcop.coprime_dvd_left ha_dvd).coprime_dvd_right (Nat.div_dvd_of_dvd hb_dvd)
      have h2 : Nat.Coprime b (m / a) :=
        (hcop.symm.coprime_dvd_left hb_dvd).coprime_dvd_right (Nat.div_dvd_of_dvd ha_dvd)
      exact (ha_cop.mul_right h1).mul_left (h2.mul_right hb_cop)
  change Pmn.card = Pm.card * Pn.card
  rw [hEq, Finset.card_image_of_injOn hinj, Finset.card_product]

private lemma A068068_two_pow (e : ℕ) : A068068 (2 ^ e) = 1 := by
  unfold A068068
  have hfilt : ((2 ^ e).divisors.filter fun d => Odd d ∧ Nat.Coprime d (2 ^ e / d)) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hd_odd, _⟩
      rw [Nat.dvd_prime_pow Nat.prime_two] at hd
      rcases hd with ⟨j, _, rfl⟩
      cases j with
      | zero => rfl
      | succ j =>
        exfalso
        rcases hd_odd with ⟨r, hr⟩
        rw [pow_succ'] at hr
        omega
    · rintro rfl
      exact ⟨⟨one_dvd _, pow_ne_zero e (by norm_num)⟩, odd_one, by simp⟩
  rw [hfilt, Finset.card_singleton]

private lemma A068068_odd_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) :
    A068068 (p ^ e) = if e = 0 then 1 else 2 := by
  unfold A068068
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  cases e with
  | zero =>
    simpa [A068068] using A068068_two_pow 0
  | succ e =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hfilt : ((p ^ (e + 1)).divisors.filter fun d => Odd d ∧ Nat.Coprime d (p ^ (e + 1) / d)) =
        {1, p ^ (e + 1)} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hd, _⟩, _, hd_cop⟩
        rw [Nat.dvd_prime_pow hp] at hd
        rcases hd with ⟨j, hje, rfl⟩
        by_cases hj0 : j = 0
        · left; simp [hj0]
        · right
          by_cases hjeq : j = e + 1
          · rw [hjeq]
          · exfalso
            have h1 : p ∣ p ^ j := dvd_pow_self p hj0
            have h2 : p ∣ p ^ (e + 1) / p ^ j := by
              rw [Nat.pow_div hje hp.pos]
              exact dvd_pow_self p (by omega)
            have h3 : p ∣ Nat.gcd (p ^ j) (p ^ (e + 1) / p ^ j) := Nat.dvd_gcd h1 h2
            rw [hd_cop.gcd_eq_one] at h3
            exact hp.not_dvd_one h3
      · rintro (rfl | rfl)
        · exact ⟨⟨one_dvd _, pow_ne_zero _ hp.ne_zero⟩, odd_one, by simp⟩
        · exact ⟨⟨dvd_refl _, pow_ne_zero _ hp.ne_zero⟩, hp_odd.pow,
            by rw [Nat.div_self (pow_pos hp.pos _)]; simp⟩
    rw [hfilt, Finset.card_pair]
    intro h1
    have hgt : 1 < p ^ (e + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero e)
    omega

private lemma dirConv_g_mul_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, g d * g ((m * n) / d)) =
      (∑ d ∈ m.divisors, g d * g (m / d)) * (∑ d ∈ n.divisors, g d * g (n / d)) := by
  rw [divisors_mul_eq_image hm hn hcop, Finset.sum_image (divisors_mul_injOn hm hn hcop),
    Finset.sum_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have ha_dvd : a ∣ m := (Nat.mem_divisors.mp ha).1
  have hb_dvd : b ∣ n := (Nat.mem_divisors.mp hb).1
  have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd hm
  have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hb_dvd hn
  have hma_pos : 0 < m / a := Nat.div_pos (Nat.le_of_dvd hm ha_dvd) ha_pos
  have hnb_pos : 0 < n / b := Nat.div_pos (Nat.le_of_dvd hn hb_dvd) hb_pos
  have hcop_ab : Nat.Coprime a b := (hcop.coprime_dvd_left ha_dvd).coprime_dvd_right hb_dvd
  have hcop_q : Nat.Coprime (m / a) (n / b) :=
    (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd ha_dvd)).coprime_dvd_right (Nat.div_dvd_of_dvd hb_dvd)
  rw [Nat.mul_div_mul_comm ha_dvd hb_dvd, g_mul_coprime ha_pos hb_pos hcop_ab,
    g_mul_coprime hma_pos hnb_pos hcop_q]
  ring

private lemma dirConv_g_eq_A068068 (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, g d * g (n / d) = (A068068 n : ℚ) := by
  revert hn
  refine Nat.recOnPosPrimePosCoprime (motive := fun n => 0 < n → ∑ d ∈ n.divisors, g d * g (n / d) = (A068068 n : ℚ))
    ?_ ?_ ?_ ?_ n
  · intro p k hp _ _
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    have hterm : ∑ j ∈ Finset.range (k + 1), g (p ^ j) * g (p ^ k / p ^ j) =
        ∑ j ∈ Finset.range (k + 1), gPP p j * gPP p (k - j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Nat.pow_div (Nat.lt_succ_iff.mp hj) hp.pos, g_prime_pow hp, g_prime_pow hp]
    change ∑ j ∈ Finset.range (k + 1), g (p ^ j) * g (p ^ k / p ^ j) = (A068068 (p ^ k) : ℚ)
    rw [hterm]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [gPP, ↓reduceIte, A068068_two_pow, Nat.cast_one]
      exact sum_b_conv k
    · simp only [gPP, hp2, ↓reduceIte, A068068_odd_prime_pow hp hp2]
      rw [sum_b_half_conv k]
      split_ifs <;> simp
  · intro h0; exact absurd h0 (lt_irrefl 0)
  · intro _
    have h1 : A068068 1 = 1 := by simpa using A068068_two_pow 0
    simp [g_one, h1]
  · intro a b ha hb hcop iha ihb _
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    rw [dirConv_g_mul_coprime ha0 hb0 hcop, iha ha0, ihb hb0, A068068_mul_coprime ha0 hb0 hcop,
      Nat.cast_mul]

private lemma f_eq_g (n : ℕ) (hn : 0 < n) : f n = g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n ≤ 1
    · have : n = 1 := by omega
      subst this
      unfold f
      simp [g_one]
    · have hgt : 1 < n := by omega
      have hconv := dirConv_g_eq_A068068 n hn
      have h1_mem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, Nat.ne_of_gt hn⟩
      have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, Nat.ne_of_gt hn⟩
      have hsplit : n.divisors =
          insert 1 (insert n (n.divisors.filter (fun d => 1 < d ∧ d < n))) := by
        ext d
        simp only [Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨hd, hne⟩
          by_cases hd1 : d = 1
          · left; exact hd1
          · by_cases hdn : d = n
            · right; left; exact hdn
            · right; right
              have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
              have hd_le : d ≤ n := Nat.le_of_dvd hn hd
              exact ⟨⟨hd, hne⟩, by omega, by omega⟩
        · rintro (rfl | rfl | ⟨⟨hd, hne⟩, _, _⟩)
          · exact ⟨one_dvd n, Nat.ne_of_gt hn⟩
          · exact ⟨dvd_refl d, Nat.ne_of_gt hn⟩
          · exact ⟨hd, hne⟩
      have h1_nmem : 1 ∉ insert n (n.divisors.filter (fun d => 1 < d ∧ d < n)) := by
        simp only [Finset.mem_insert, Finset.mem_filter]
        omega
      have hn_nmem : n ∉ n.divisors.filter (fun d => 1 < d ∧ d < n) := by
        simp only [Finset.mem_filter]
        omega
      rw [hsplit, Finset.sum_insert h1_nmem, Finset.sum_insert hn_nmem, Nat.div_one,
        Nat.div_self hn, g_one, one_mul, mul_one] at hconv
      have hfilt_eq :
          ∑ d ∈ (n.divisors.filter fun d => 1 < d ∧ d < n).attach, f d.1 * f (n / d.1) =
            ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), g d * g (n / d) := by
        rw [← Finset.sum_attach (n.divisors.filter (fun d => 1 < d ∧ d < n)) (fun d => g d * g (n / d))]
        apply Finset.sum_congr rfl
        intro d _
        have hd := (Finset.mem_filter.mp d.2).2
        have hq_pos : 0 < n / d.1 := Nat.div_pos (le_of_lt hd.2) (by omega)
        have hq_lt : n / d.1 < n := Nat.div_lt_self hn hd.1
        rw [ih d.1 hd.2 (by omega), ih (n / d.1) hq_lt hq_pos]
      rw [f]
      simp only [hn1, ↓reduceDIte]
      rw [hfilt_eq]
      linarith

private lemma gPP_eq_odd_div_two_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∃ u : ℕ, Odd u ∧ gPP p e = (u : ℚ) / (2 ^ expPP p e : ℚ) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hexp : expPP 2 e = 2 * e - (Nat.digits 2 e).sum := by simp [expPP]
    rw [hexp]
    simpa [gPP] using b_eq_odd_div_two_pow e
  · have hp_mod : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hexp : expPP p e = 2 * (e / 2) - (Nat.digits 2 (e / 2)).sum := by
      unfold expPP
      rw [hp_mod]
      rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hdiv : (k + k) / 2 = k := by omega
        have hdig : (Nat.digits 2 (k + k)).sum = (Nat.digits 2 k).sum := by
          rw [show k + k = 2 * k by omega, digits_two_sum_two_mul]
        rw [hdiv, hdig]; omega
      · have hdiv : (2 * k + 1) / 2 = k := by omega
        rw [hdiv, digits_two_sum_two_mul_add_one]; omega
    rw [hexp]
    simpa [gPP, hp2] using b_eq_odd_div_two_pow (e / 2)

private lemma a_eq_prod_primeFactors {n : ℕ} (hn : 0 < n) :
    a n = ∏ p ∈ n.primeFactors, 2 ^ expPP p (n.factorization p) := by
  unfold a
  rw [f_eq_g n hn]
  unfold g
  have hchoose : ∀ p : ℕ, ∃ u : ℕ, (p ∈ n.primeFactors →
      Odd u ∧ gPP p (n.factorization p) = (u : ℚ) / (2 ^ expPP p (n.factorization p) : ℚ)) := by
    intro p
    by_cases hp : p ∈ n.primeFactors
    · rcases gPP_eq_odd_div_two_pow (Nat.mem_primeFactors.mp hp).1 (n.factorization p) with ⟨u, hu⟩
      exact ⟨u, fun _ => hu⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose u hu using hchoose
  have hprod : (∏ p ∈ n.primeFactors, gPP p (n.factorization p)) =
      ((∏ p ∈ n.primeFactors, u p : ℕ) : ℚ) /
        (2 ^ (∑ p ∈ n.primeFactors, expPP p (n.factorization p)) : ℚ) := by
    have h1 : (∏ p ∈ n.primeFactors, gPP p (n.factorization p)) =
        ∏ p ∈ n.primeFactors, ((u p : ℚ) / (2 ^ expPP p (n.factorization p) : ℚ)) :=
      Finset.prod_congr rfl (fun p hp => (hu p hp).2)
    rw [h1, Finset.prod_div_distrib, Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum]
  have hodd : Odd (∏ p ∈ n.primeFactors, u p) := by
    rw [Nat.odd_iff]
    have hprod_odd : ∀ s : Finset ℕ, (∀ p ∈ s, Odd (u p)) → Odd (∏ p ∈ s, u p) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; exact odd_one
      | cons x s hx ih =>
        intro hall
        rw [Finset.prod_cons]
        exact (hall x (Finset.mem_cons_self x s)).mul
          (ih (fun p hp => hall p (Finset.mem_cons_of_mem hp)))
    exact Nat.odd_iff.mp (hprod_odd n.primeFactors (fun p hp => (hu p hp).1))
  rw [hprod, rat_den_odd_div_two_pow hodd, Finset.prod_pow_eq_pow_sum]

private lemma a_isMult : IsMult a := by
  refine ⟨?_, ?_⟩
  · rw [a_eq_prod_primeFactors one_pos]; simp
  · intro m n hm hn hcop
    rw [a_eq_prod_primeFactors (Nat.mul_pos hm hn), a_eq_prod_primeFactors hm,
      a_eq_prod_primeFactors hn, Nat.primeFactors_mul (Nat.ne_of_gt hm) (Nat.ne_of_gt hn),
      Finset.prod_union hcop.disjoint_primeFactors]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_mul (Nat.ne_of_gt hm) (Nat.ne_of_gt hn), Finsupp.add_apply]
      have hpn : p ∉ n.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
      have h0 : n.factorization p = 0 := by
        by_contra hne
        exact hpn (Nat.mem_primeFactors.mpr
          ⟨(Nat.mem_primeFactors.mp hp).1, Nat.Prime.dvd_iff_one_le_factorization
            (Nat.mem_primeFactors.mp hp).1 (Nat.ne_of_gt hn) |>.mpr (Nat.pos_of_ne_zero hne),
            Nat.ne_of_gt hn⟩)
      rw [h0, add_zero]
    · apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_mul (Nat.ne_of_gt hm) (Nat.ne_of_gt hn), Finsupp.add_apply]
      have hpm : p ∉ m.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
      have h0 : m.factorization p = 0 := by
        by_contra hne
        exact hpm (Nat.mem_primeFactors.mpr
          ⟨(Nat.mem_primeFactors.mp hp).1, Nat.Prime.dvd_iff_one_le_factorization
            (Nat.mem_primeFactors.mp hp).1 (Nat.ne_of_gt hm) |>.mpr (Nat.pos_of_ne_zero hne),
            Nat.ne_of_gt hm⟩)
      rw [h0, zero_add]

private lemma a_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    a (p ^ e) = 2 ^ expPP p e := by
  cases e with
  | zero =>
    rw [pow_zero, a_isMult.1]
    simp [expPP]
  | succ e =>
    rw [a_eq_prod_primeFactors (pow_pos hp.pos _),
      Nat.primeFactors_pow p (Nat.succ_ne_zero e), hp.primeFactors, Finset.prod_singleton,
      hp.factorization_pow, Finsupp.single_eq_same]

end OEISA318314

theorem OMA.solution : type_of% @OMA.S_oeis_a318314.main := by
  refine ⟨?_, ⟨OEISA318314.a_isMult, ?_, ?_⟩, ⟨OEISA318314.a_isMult, ?_⟩⟩
  · -- (F1): a n = A006519 n * A317934 n for all n > 0
    intro n hn
    rw [OEISA318314.a_eq_prod_primeFactors hn]
    unfold A006519 A317934
    have hfac2 : n.factorization 2 = padicValNat 2 n :=
      Nat.factorization_def n Nat.prime_two
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [← Finset.mul_prod_erase n.primeFactors _ h2,
        ← Finset.mul_prod_erase n.primeFactors (fun p => 2 ^ A011371 (n.factorization p)) h2,
        ← mul_assoc]
      congr 1
      · rw [← pow_add, ← hfac2]
        congr 1
        unfold OEISA318314.expPP A011371
        have hle := OEISA318314.digits_two_sum_le (n.factorization 2)
        have h2mod : 2 - 2 % 2 = 2 := by norm_num
        rw [h2mod]
        omega
      · apply Finset.prod_congr rfl
        intro p hp
        have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have hpr : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).1
        have hmod : p % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two hne)
        unfold OEISA318314.expPP A011371
        rw [hmod]
        simp
    · have hv0 : padicValNat 2 n = 0 := by
        rw [← hfac2]
        by_contra hne
        exact h2 (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_two, Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (Nat.ne_of_gt hn) |>.mpr
            (Nat.pos_of_ne_zero hne), Nat.ne_of_gt hn⟩)
      rw [hv0, pow_zero, one_mul]
      apply Finset.prod_congr rfl
      intro p hp
      have hne : p ≠ 2 := fun h => h2 (h ▸ hp)
      have hpr : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hmod : p % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two hne)
      unfold OEISA318314.expPP A011371
      rw [hmod]
      simp
  · -- (F2a): a (2^e) = 2^(A005187 e)
    intro e
    rw [OEISA318314.a_prime_pow Nat.prime_two e, OEISA318314.A005187_eq e]
    simp [OEISA318314.expPP]
  · -- (F2b): a (p^e) = 2^(A011371 e) for odd prime p
    intro p e hp hp2
    rw [OEISA318314.a_prime_pow hp e]
    have hmod : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    simp [OEISA318314.expPP, A011371, hmod]
  · -- (F3): a (p^e) = 2^((2 - p % 2) * e - (Nat.digits 2 e).sum) for all primes p
    intro p e hp
    exact OEISA318314.a_prime_pow hp e

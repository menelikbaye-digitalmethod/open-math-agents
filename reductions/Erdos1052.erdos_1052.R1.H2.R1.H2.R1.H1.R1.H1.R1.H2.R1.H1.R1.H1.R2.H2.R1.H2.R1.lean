import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2
-- Credit: @jannces
-- main proves, from unitary perfection alone, the divisibility 2^a+1 | n (a = v2(n)),
-- via the unitary divisor sum: odd unitary divisors e of the odd part pair with 2^a * e,
-- so 2n = (1 + 2^a) * (sum over odd unitary divisors). It also proves that F_t | 2^a+1
-- forces v2(a) = t, and that every prime p | 2^a+1 has 2^(t+1) | p - 1, hence (by the
-- small-prime list, none of which is 1 mod 128) p lies in S or p is at least 68378.
-- These facts are handed to both hypotheses, which then bound the two factors of
-- a = 2^t * m (m odd): H1 bounds t, H2 bounds m for bounded t.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    64 ∣ padicValNat 2 n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → ¬ 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    ∀ t : ℕ, 6 ≤ t → 2 ^ (2 ^ t) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 1) ∣ p - 1 ∧ (p ∈ S ∨ 68378 ≤ p)) →
    t ≤ T

def H2 : Prop :=
  ∀ T : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    64 ∣ padicValNat 2 n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → ¬ 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    ∀ t m : ℕ, 6 ≤ t → t ≤ T → padicValNat 2 n = 2 ^ t * m → Odd m →
    2 ^ (2 ^ t) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 1) ∣ p - 1 ∧ (p ∈ S ∨ 68378 ≤ p)) →
    m ≤ B

lemma sq_sub_one_fac (X : ℕ) : X * X - 1 = (X + 1) * (X - 1) := by
  simpa using Nat.mul_self_sub_mul_self_eq X 1

lemma fermat_dvd_aux (t : ℕ) : 2 ^ (2 ^ t) + 1 ∣ 2 ^ (2 ^ (t + 1)) - 1 := by
  have : 2 ^ (2 ^ (t + 1)) = 2 ^ (2 ^ t) * 2 ^ (2 ^ t) := by
    rw [pow_succ, pow_mul, sq]
  rw [this, sq_sub_one_fac]; exact dvd_mul_right _ _

lemma fermat_val (t a : ℕ) (h : 2 ^ (2 ^ t) + 1 ∣ 2 ^ a + 1) :
    2 ^ t ∣ a ∧ ¬ 2 ^ (t + 1) ∣ a := by
  have hA := fermat_dvd_aux t
  have hF3 : 3 ≤ 2 ^ (2 ^ t) + 1 := by
    have : 2 ≤ 2 ^ (2 ^ t) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ t) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    omega
  constructor
  · have hB : 2 ^ a + 1 ∣ 2 ^ (2 * a) - 1 := by
      rw [pow_mul', sq, sq_sub_one_fac]; exact dvd_mul_right _ _
    have hg := Nat.dvd_gcd hA (h.trans hB)
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
    have hgd : Nat.gcd (2 ^ (t + 1)) (2 * a) ∣ 2 ^ (t + 1) := Nat.gcd_dvd_left _ _
    rw [Nat.dvd_prime_pow Nat.prime_two] at hgd
    obtain ⟨j, hj, hje⟩ := hgd
    rcases Nat.lt_or_ge j (t + 1) with hlt | hge
    · exfalso
      have hpos : 1 ≤ 2 ^ (2 ^ j) - 1 := by
        have : 2 ≤ 2 ^ (2 ^ j) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
        omega
      rw [hje] at hg
      have hle := Nat.le_of_dvd hpos hg
      have : 2 ^ (2 ^ j) ≤ 2 ^ (2 ^ t) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    · have hj' : j = t + 1 := le_antisymm hj hge
      have : 2 ^ (t + 1) ∣ 2 * a := by
        have := Nat.gcd_dvd_right (2 ^ (t + 1)) (2 * a)
        rwa [hje, hj'] at this
      rw [pow_succ, mul_comm] at this
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
  · intro hd
    have h2 : 2 ^ (2 ^ (t + 1)) - 1 ∣ 2 ^ a - 1 := Nat.pow_sub_one_dvd_pow_sub_one 2 hd
    have h3 := hA.trans h2
    have h4 := Nat.dvd_sub h h3
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h5 : 2 ^ a + 1 - (2 ^ a - 1) = 2 := by omega
    rw [h5] at h4
    have := Nat.le_of_dvd (by norm_num) h4
    omega

lemma unitary_split (a m : ℕ) (hm : Odd m) :
    (2 ^ a * m).divisors.filter (fun d => Nat.Coprime d (2 ^ a * m / d)) =
      m.divisors.filter (fun e => Nat.Coprime e (m / e)) ∪
        (m.divisors.filter (fun e => Nat.Coprime e (m / e))).image (fun e => 2 ^ a * e) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have h2a : 0 < 2 ^ a := by positivity
  have hnz : 2 ^ a * m ≠ 0 := by positivity
  ext d
  simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hdn, -⟩, hc⟩
    rcases Nat.even_or_odd d with hde | hdo
    · right
      obtain ⟨q, hq⟩ := hdn
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
      have hqd : 2 ^ a * m / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd0]
      rw [hqd] at hc
      have hqo : Odd q := by
        rcases Nat.even_or_odd q with hqe | hqo
        · exfalso
          have h2 : 2 ∣ Nat.gcd d q :=
            Nat.dvd_gcd (even_iff_two_dvd.mp hde) (even_iff_two_dvd.mp hqe)
          rw [hc] at h2; omega
        · exact hqo
      have hcq : Nat.Coprime (2 ^ a) q := (Nat.coprime_two_left.mpr hqo).pow_left a
      have h2d : 2 ^ a ∣ d := hcq.dvd_of_dvd_mul_right ⟨m, by rw [← hq]⟩
      obtain ⟨e, rfl⟩ := h2d
      have heq : m = e * q := by
        have : 2 ^ a * m = 2 ^ a * (e * q) := by rw [hq]; ring
        exact Nat.eq_of_mul_eq_mul_left h2a this
      have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at heq; exact hm0 heq)
      refine ⟨e, ⟨⟨⟨q, heq⟩, hm0⟩, ?_⟩, rfl⟩
      rw [heq, Nat.mul_div_cancel_left _ he0]
      exact Nat.Coprime.coprime_mul_left hc
    · left
      have hcd : Nat.Coprime d (2 ^ a) := (Nat.coprime_two_right.mpr hdo).pow_right a
      have hdm : d ∣ m := hcd.dvd_of_dvd_mul_left hdn
      obtain ⟨k, rfl⟩ := hdm
      have hd0 : 0 < d := hdo.pos
      refine ⟨⟨dvd_mul_right _ _, hm0⟩, ?_⟩
      rw [Nat.mul_div_cancel_left _ hd0]
      have : 2 ^ a * (d * k) / d = 2 ^ a * k := by
        rw [mul_left_comm, Nat.mul_div_cancel_left _ hd0]
      rw [this] at hc
      exact Nat.Coprime.coprime_mul_left_right hc
  · rintro (⟨⟨hdm, -⟩, hc⟩ | ⟨e, ⟨⟨hem, -⟩, hc⟩, rfl⟩)
    · have hdo : Odd d := hm.of_dvd_nat hdm
      have hcd : Nat.Coprime d (2 ^ a) := (Nat.coprime_two_right.mpr hdo).pow_right a
      refine ⟨⟨dvd_mul_of_dvd_right hdm _, hnz⟩, ?_⟩
      rw [Nat.mul_div_assoc _ hdm]
      exact Nat.Coprime.mul_right hcd hc
    · have he0 : 0 < e := Nat.pos_of_dvd_of_pos hem (Nat.pos_of_ne_zero hm0)
      refine ⟨⟨Nat.mul_dvd_mul_left _ hem, hnz⟩, ?_⟩
      rw [Nat.mul_div_mul_left _ _ h2a]
      have hqo : Odd (m / e) := hm.of_dvd_nat (Nat.div_dvd_of_dvd hem)
      have hcq : Nat.Coprime (2 ^ a) (m / e) := (Nat.coprime_two_left.mpr hqo).pow_left a
      exact Nat.Coprime.mul_left hcq hc

lemma sum_unitary_eq (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d =
      ∑ i ∈ Erdos1052.properUnitaryDivisors n, i + n := by
  have : n.divisors.filter (fun d => Nat.Coprime d (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases eq_or_ne d n with h | h
      · left; exact h
      · right
        have := Nat.le_of_dvd hn hd
        have : 0 < d := Nat.pos_of_dvd_of_pos hd hn
        exact ⟨⟨by omega, by omega⟩, hd, hc⟩
    · rintro (rfl | ⟨-, hd, hc⟩)
      · refine ⟨⟨dvd_refl _, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [this, Finset.sum_insert]
  · ring
  · simp [Erdos1052.properUnitaryDivisors]

lemma two_pow_add_one_dvd (n : ℕ) (hU : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  obtain ⟨hsum, hn⟩ := hU
  set a := padicValNat 2 n with ha_def
  have hfac : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have hdecomp := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [hfac] at hdecomp
  set m := n / 2 ^ a with hm_def
  have hmodd : Odd m := by
    have := Nat.coprime_ordCompl Nat.prime_two hn.ne'
    rw [hfac] at this
    exact Nat.coprime_two_left.mp this
  have hS := sum_unitary_eq n hn
  rw [hsum] at hS
  rw [← hdecomp, unitary_split a m hmodd] at hS
  set V := m.divisors.filter (fun e => Nat.Coprime e (m / e))
  have hdisj : Disjoint V (V.image (fun e => 2 ^ a * e)) := by
    rw [Finset.disjoint_left]
    intro x hxV hxI
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hxI
    have hxo : Odd (2 ^ a * e) :=
      hmodd.of_dvd_nat (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hxV).1)
    have : Even (2 ^ a * e) := by
      apply Even.mul_right
      exact (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    exact (Nat.not_even_iff_odd.mpr hxo) this
  rw [Finset.sum_union hdisj,
    Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h),
    ← Finset.mul_sum] at hS
  have h2 : 2 ^ a + 1 ∣ 2 * n := ⟨∑ i ∈ V, i, by rw [← hdecomp]; linarith⟩
  have hc : Nat.Coprime (2 ^ a + 1) 2 := by
    rw [Nat.coprime_two_right]
    exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
  exact hc.dvd_of_dvd_mul_left h2

lemma prime_dvd_two_pow_add_one (p a s : ℕ) (hp : p.Prime) (ha : 1 ≤ a)
    (hpa : p ∣ 2 ^ a + 1) (hs : 2 ^ s ∣ a) : 2 ^ (s + 1) ∣ p - 1 := by
  have hF : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : ¬ 2 ∣ 2 ^ a + 1 := by
      rw [← even_iff_two_dvd, Nat.even_add_one, not_not]
      exact (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    exact this hpa
  have hF2 : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
  obtain ⟨k, rfl⟩ := hs
  set y : ZMod p := (2 : ZMod p) ^ k
  have hy : y ^ (2 ^ s) = -1 := by
    have : ((2 ^ (2 ^ s * k) + 1 : ℕ) : ZMod p) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hpa
    push_cast at this
    rw [← pow_mul, mul_comm]
    exact eq_neg_of_add_eq_zero_left this
  have hne : (-1 : ZMod p) ≠ 1 := ZMod.neg_one_ne_one
  have hy2 : y ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ, pow_mul, hy]; norm_num
  have hord : orderOf y ∣ 2 ^ (s + 1) := orderOf_dvd_of_pow_eq_one hy2
  rw [Nat.dvd_prime_pow Nat.prime_two] at hord
  obtain ⟨j, hj, hje⟩ := hord
  have hj' : j = s + 1 := by
    by_contra hjne
    have : orderOf y ∣ 2 ^ s := by rw [hje]; exact Nat.pow_dvd_pow 2 (by omega)
    have := orderOf_dvd_iff_pow_eq_one.mp this
    rw [hy] at this
    exact hne this
  have hy0 : y ≠ 0 := by
    intro h; rw [h, zero_pow (by positivity)] at hy
    exact hne (by rw [← hy]; exact absurd hy.symm (by simp))
  rw [← hj', ← hje]
  exact ZMod.orderOf_dvd_card_sub_one hy0

lemma list_not_one_mod_128 (p : ℕ) (h128 : 2 ^ 7 ∣ p - 1)
    (h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨ p = 3967 ∨
        p = 8191 ∨ p = 16381) : False := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> norm_num at h128

lemma prime_factor_info (n t : ℕ) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381)
    (ht6 : 6 ≤ t) (ha1 : 1 ≤ padicValNat 2 n) (hd : 2 ^ t ∣ padicValNat 2 n)
    (hD1 : 2 ^ padicValNat 2 n + 1 ∣ n) :
    ∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 1) ∣ p - 1 ∧ (p ∈ S ∨ 68378 ≤ p) := by
  intro p hp hpd
  have hdiv := prime_dvd_two_pow_add_one p _ t hp ha1 hpd hd
  refine ⟨hdiv, ?_⟩
  have h128 : 2 ^ 7 ∣ p - 1 := (Nat.pow_dvd_pow 2 (by omega : 7 ≤ t + 1)).trans hdiv
  have hpn : p ∣ n := hpd.trans hD1
  by_cases hsq : p ^ 2 ∣ n
  · left
    refine (hS p).mpr ⟨hp, ?_, hsq⟩
    rintro rfl; norm_num at h128
  · right
    by_contra hlt
    push_neg at hlt
    exact list_not_one_mod_128 p h128 (hq p hp hpn hsq hlt)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨T, hT⟩ := h1
  obtain ⟨B, hB⟩ := h2 T
  refine ⟨2 ^ T * B, ?_⟩
  intro n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 hF
  obtain ⟨t, ht6, htF⟩ := hF
  have ha1 : 1 ≤ padicValNat 2 n := le_trans (by norm_num : 1 ≤ 64) x16
  have hD1 := two_pow_add_one_dvd n x1 ha1
  obtain ⟨hd, hnd⟩ := fermat_val t _ htF
  have hD2 := prime_factor_info n t S x3 x25 ht6 ha1 hd hD1
  have htT := hT n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
    x21 x22 x23 x24 x25 t ht6 htF hD1 hD2
  obtain ⟨m, hm⟩ := hd
  have hmodd : Odd m := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ho
    · exfalso; apply hnd; rw [hm, hk, pow_succ]; exact ⟨k, by ring⟩
    · exact ho
  have hmB := hB n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
    x21 x22 x23 x24 x25 t m ht6 htT hm hmodd htF hD1 hD2
  rw [hm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) htT) hmB

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1

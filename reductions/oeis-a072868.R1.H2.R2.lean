import OMAReductions.R_oeis_a072868_R1

/-!
# Divisors of the partner in A072868

Credit: @csjune

If the proper divisor sum of `k` is `m` and `σ(m) = k`, then the proper
divisor sum of `σ(m)` is `m`. A proper divisor `d` of such an `m` must
have a strictly smaller proper divisor sum of `σ(d)` whenever `σ(d) ∣ σ(m)`.
-/

namespace OMA.R_oeis_a072868_R1_H2_R2

open Finset ArithmeticFunction

/-- Multiplying every divisor by the cofactor misses at least the divisor one. -/
theorem sigma_scale_lt {d t : ℕ} (hd : 0 < d) (ht : 1 < t) :
    sigma 1 d * t < sigma 1 (d * t) := by
  have ht0 : 0 < t := by omega
  let scaled := d.divisors.image (fun i => i * t)
  have hskip : 1 ∉ scaled := by
    rintro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    have hdiv : t ∣ 1 := hi ▸ dvd_mul_left t i
    have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
    omega
  have hin : insert 1 scaled ⊆ (d * t).divisors := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, (Nat.mul_pos hd ht0).ne'⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hi) (dvd_refl t),
        (Nat.mul_pos hd ht0).ne'⟩
  have hsum : (∑ x ∈ insert 1 scaled, x) ≤ ∑ x ∈ (d * t).divisors, x :=
    sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ => Nat.zero_le _)
  have himage : (∑ x ∈ scaled, x) = (∑ i ∈ d.divisors, i) * t := by
    dsimp [scaled]
    rw [sum_image, sum_mul]
    exact fun i _ j _ hij => Nat.eq_of_mul_eq_mul_right ht0 hij
  rw [sum_insert hskip, himage] at hsum
  simpa only [sigma_one_apply] using (show (∑ i ∈ d.divisors, i) * t < _ by omega)

private theorem aliquot_scale_le {d t : ℕ} (hd : 0 < d) (ht : 0 < t) :
    (sigma 1 d - d) * t ≤ sigma 1 (d * t) - d * t := by
  rcases eq_or_lt_of_le (show 1 ≤ t by omega) with h | h
  · simp [← h]
  · rw [Nat.sub_mul]
    exact Nat.sub_le_sub_right (sigma_scale_lt hd h).le _

/-- Every proper divisor whose divisor sum also divides that of the partner
has a strict deficit under the same composition. -/
theorem partner_divisor_deficit {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) (hlt : d < m)
    (hs : sigma 1 d ∣ sigma 1 m) (hfix : sigma 1 (sigma 1 m) - sigma 1 m = m) :
    sigma 1 (sigma 1 d) - sigma 1 d < d := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hm
  have hsd : 0 < sigma 1 d := sigma_pos_iff.mpr hd0
  obtain ⟨t, ht⟩ := hd
  have ht1 : 1 < t := by
    by_contra! h
    rcases (show t = 0 ∨ t = 1 by omega) with h | h <;> simp [h] at ht <;> omega
  obtain ⟨u, hu⟩ := hs
  have htu : t < u := by
    have h := sigma_scale_lt hd0 ht1
    rw [← ht, hu] at h
    exact (Nat.mul_lt_mul_left hsd).mp h
  have hle := aliquot_scale_le hsd (show 0 < u by omega)
  rw [← hu, hfix, ht] at hle
  by_contra! h
  exact (Nat.mul_lt_mul_of_pos_left htu hd0).not_ge ((Nat.mul_le_mul_right u h).trans hle)

/-- Every proper unitary divisor has a strict deficit. -/
theorem unitary_divisor_deficit {d c : ℕ} (hd : 0 < d) (hc : 1 < c) (hcop : d.Coprime c)
    (hfix : sigma 1 (sigma 1 (d*c)) - sigma 1 (d*c) = d*c) :
    sigma 1 (sigma 1 d) - sigma 1 d < d := by
  apply partner_divisor_deficit (Nat.mul_pos hd (by omega : 0 < c)) (dvd_mul_right d c) _ _ hfix
  · simpa using Nat.mul_lt_mul_of_pos_left hc hd
  · rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
    exact dvd_mul_right _ _

private theorem paired_sum (p e : ℕ) :
    (∑ i ∈ range (2*e+1+1), p^i) = (p+1) * ∑ j ∈ range (e+1), p^(2*j) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2*(e+1)+1+1 = (2*e+1+1)+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ (f := fun j => p^(2*j)) (e+1)]
    ring

/-- The even-length sum of consecutive powers is divisible by `p + 1`. -/
theorem prime_succ_dvd_sigma_odd_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    p + 1 ∣ sigma 1 (p ^ (2 * e + 1)) := by
  rw [sigma_one_apply_prime_pow hp, paired_sum]
  exact dvd_mul_right _ _

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

/-- An odd exponent at a proper prime divisor forces a strict bound on `σ(p+1)`. -/
theorem prime_succ_deficit {m p e c : ℕ} (hm : 0 < m) (hp : p.Prime) (hlt : p < m)
    (hc : p.Coprime c) (hmul : m = p ^ (2*e+1) * c)
    (hfix : sigma 1 (sigma 1 m) - sigma 1 m = m) : sigma 1 (p + 1) ≤ 2 * p := by
  have hd : p ∣ m := by rw [hmul, pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hs : sigma 1 p ∣ sigma 1 m := by
    rw [sigma_prime hp, hmul, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _)]
    exact dvd_mul_of_dvd_left (prime_succ_dvd_sigma_odd_power hp e) _
  have h := partner_divisor_deficit hm hd hlt hs hfix
  rw [sigma_prime hp] at h
  omega

private theorem sigma_ge_self (n : ℕ) : n ≤ sigma 1 n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private theorem sigma_gt_self {n : ℕ} (hn : 1 < n) : n < sigma 1 n := by
  have h := single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private theorem sigma_two_pow (a : ℕ) : sigma 1 (2^a) + 1 = 2 * 2^a := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  simpa only [pow_succ, Nat.mul_comm] using OMA.R_oeis_a072868_R1.geom_two a

/-- A prime occurring to odd multiplicity has a successor that is neither a power
of two nor a multiple of six in a non-power-of-two solution. -/
theorem prime_succ_restrictions {m p e c : ℕ} (hm : 1 < m) (hp : p.Prime)
    (hc : p.Coprime c) (hmul : m = p^(2*e+1)*c)
    (hfix : sigma 1 (sigma 1 m) - sigma 1 m = m) (hn : ∀ a : ℕ, sigma 1 m ≠ 2^a) :
    (∀ a : ℕ, p+1 ≠ 2^a) ∧ ¬ 6 ∣ p+1 := by
  have hd : p ∣ m := by rw [hmul, pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hs : p+1 ∣ sigma 1 m := by
    rw [hmul, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _)]
    exact dvd_mul_of_dvd_left (prime_succ_dvd_sigma_odd_power hp e) _
  constructor
  · intro a ha
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hd) with hlt | rfl
    · have h := prime_succ_deficit (by omega) hp hlt hc hmul hfix
      have htwo := sigma_two_pow a
      rw [← ha] at htwo
      omega
    · exact hn a ((sigma_prime hp).trans ha)
  · intro h6
    obtain ⟨q, hq⟩ := h6.trans hs
    have hk := sigma_gt_self hm
    have hq0 : 0 < q := by omega
    have hs6 : sigma 1 6 = 12 := by
      change sigma 1 (2*3) = 12
      rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 3),
        sigma_prime Nat.prime_two, sigma_prime Nat.prime_three]
      decide
    have hle := aliquot_scale_le (d := 6) (by decide) hq0
    rw [← hq, hfix, hs6] at hle
    omega

/-- The Mersenne factor for an even partner, also used in PR #170981, yields
a contradiction by comparing the aliquot sums of `2B` and its multiple `k`. -/
theorem partner_odd {m : ℕ} (hm : 0 < m) (hk : Even (sigma 1 m))
    (hfix : sigma 1 (sigma 1 m) - sigma 1 m = m) : Odd m := by
  by_contra hodd
  obtain ⟨a, v, hv, hmv⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have ha : 0 < a := by
    by_contra! h
    have h0 : a = 0 := by omega
    have heq : m = v := by simpa [h0] using hmv
    exact hodd (heq ▸ hv)
  let B := sigma 1 (2 ^ a)
  have hB : B + 1 = 2 * 2^a := sigma_two_pow a
  have hBgt : 1 < B := by
    have hpow : 2^1 ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
    norm_num at hpow
    omega
  have hBo : Odd B := Nat.odd_iff.mpr (by omega)
  have hkB : sigma 1 m = B * sigma 1 v := by
    rw [hmv, isMultiplicative_sigma.map_mul_of_coprime (hv.coprime_two_left.pow_left a)]
  obtain ⟨w, hw⟩ : Even (sigma 1 v) := (Nat.even_mul.mp (hkB ▸ hk)).resolve_left
    (Nat.not_even_iff_odd.mpr hBo)
  have hv0 : 0 < v := by by_contra! h; simp [show v = 0 by omega] at hv
  have hw0 : 0 < w := by have h : 0 < sigma 1 v := sigma_pos_iff.mpr hv0; omega
  have hk' : sigma 1 m = (2 * B) * w := by rw [hkB, hw]; ring
  have hsB := sigma_gt_self hBgt
  have h2B : sigma 1 (2 * B) = 3 * sigma 1 B := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hBo.coprime_two_left, sigma_prime Nat.prime_two]
  have hlarge : B + 1 < sigma 1 (2*B) - 2*B := by omega
  have hs := aliquot_scale_le (d := 2*B) (by omega) hw0
  rw [← hk', hfix] at hs
  have hmle : m ≤ (B+1)*w := by
    rw [hmv, hB]
    calc
      2^a * v ≤ 2^a * sigma 1 v := Nat.mul_le_mul_left _ (sigma_ge_self _)
      _ = 2 * 2^a * w := by rw [hw]; ring
  exact (Nat.mul_lt_mul_of_pos_right hlarge hw0).not_ge (hs.trans hmle)

private theorem odd_power_from_even_sigma {p h : ℕ} (hp : p.Prime) (he : Even (sigma 1 (p^h))) :
    Odd p ∧ Odd h := by
  rcases hp.eq_two_or_odd' with rfl | hpo
  · have hs := sigma_two_pow h
    have := Nat.even_iff.mp he
    omega
  · refine ⟨hpo, ?_⟩
    have hmod (r : ℕ) : (∑ i ∈ range r, p^i) % 2 = r % 2 := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (hpo.pow : Odd (p^r))]
        omega
    have hs := Nat.even_iff.mp he
    rw [sigma_one_apply_prime_pow hp, hmod] at hs
    exact Nat.odd_iff.mpr (by omega)

/-- For a prime-power partner the even divisor sum factors into pairs of powers.
The prime successor excludes powers of two and multiples of six. For an exponent
greater than one its divisor sum is at most twice the prime. -/
def H1 : Prop := ∀ p e : ℕ, p.Prime → Odd p →
  let k := (p+1) * ∑ j ∈ range (e+1), p^(2*j)
  (∀ a : ℕ, k ≠ 2^a) → (∀ a : ℕ, p+1 ≠ 2^a) → (¬ 6 ∣ p+1) →
  (0 < e → sigma 1 (p+1) ≤ 2*p) →
    sigma 1 k ≠ k + p^(2*e+1)

/-- For the remaining odd partners, each proper divisor with a compatible divisor
sum has a strict deficit. In particular the condition applies to every proper unitary divisor. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → Odd m → ¬ IsPrimePow m → Even (sigma 1 m) →
  (∀ a : ℕ, sigma 1 m ≠ 2^a) →
  (∀ d : ℕ, d ∣ m → d < m → sigma 1 d ∣ sigma 1 m →
    sigma 1 (sigma 1 d) - sigma 1 d < d) →
  (∀ p e c : ℕ, p.Prime → p.Coprime c → m = p^(2*e+1)*c →
    (∀ a : ℕ, p+1 ≠ 2^a) ∧ (¬ 6 ∣ p+1) ∧ sigma 1 (p+1) ≤ 2*p) →
    sigma 1 (sigma 1 m) ≠ sigma 1 m + m

theorem main : H1 → H2 → OMA.R_oeis_a072868_R1.H2 := by
  intro hpower hother k hk he hn h
  let m := sigma 1 k - k
  change sigma 1 m = k at h
  have hm : 1 < m := by
    by_contra! hle
    rcases (show m = 0 ∨ m = 1 by omega) with hsmall | hsmall
    · simp [hsmall] at h; omega
    · simp [hsmall] at h; exact hn 0 (by omega)
  have hfix : sigma 1 (sigma 1 m) - sigma 1 m = m := by rw [h]
  have hadd : sigma 1 (sigma 1 m) = sigma 1 m + m := by
    have := sigma_ge_self (sigma 1 m)
    omega
  have hsigEven : Even (sigma 1 m) := h ▸ he
  have hnotPow : ∀ a : ℕ, sigma 1 m ≠ 2^a := h ▸ hn
  by_cases hpp : IsPrimePow m
  · obtain ⟨p, t, hp, _, hpt⟩ := (isPrimePow_nat_iff _).mp hpp
    obtain ⟨hpo, e, ht⟩ := odd_power_from_even_sigma hp (hpt ▸ hsigEven)
    have hshape : m = p^(2*e+1) := by rw [← hpt, ht]
    have hs : sigma 1 m = (p+1) * ∑ j ∈ range (e+1), p^(2*j) := by
      rw [hshape, sigma_one_apply_prime_pow hp, paired_sum]
    have hr := prime_succ_restrictions hm hp (Nat.coprime_one_right _) (e := e)
      (by simpa using hshape) hfix hnotPow
    apply hpower p e hp hpo (hs ▸ hnotPow) hr.1 hr.2 _
      (by simpa only [← hs, ← hshape] using hadd)
    intro he0
    have hlt : p < m := by
      rw [hshape]
      simpa using (Nat.pow_lt_pow_right hp.one_lt (show 1 < 2*e+1 by omega))
    exact prime_succ_deficit (by omega) hp hlt (Nat.coprime_one_right _)
      (by simpa using hshape) hfix
  · apply hother m hm (partner_odd (by omega) hsigEven hfix) hpp hsigEven hnotPow _ _ hadd
    · intro d hd hlt hs
      exact partner_divisor_deficit (by omega) hd hlt hs hfix
    · intro p e c hp hc hmul
      have hd : p ∣ m := by rw [hmul, pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      have hlt : p < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) (by
        intro heq
        exact hpp ((isPrimePow_nat_iff _).mpr ⟨p, 1, hp, by decide, by simpa using heq⟩))
      have hr := prime_succ_restrictions hm hp hc hmul hfix hnotPow
      exact ⟨hr.1, hr.2, prime_succ_deficit (by omega) hp hlt hc hmul hfix⟩

end OMA.R_oeis_a072868_R1_H2_R2

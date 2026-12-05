import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1
import Mathlib

-- Reduction OeisA2426.conjecture.R1.H2.R1.H2.R1 of step OeisA2426.conjecture.R1.H2.R1.H2
-- Credit: @journeyseeker29-dotcom

/-! Two cases are proved here.

(1) Mod 4: `a n ≡ 1 + 2 * (number of 1-bits of n above bit 0)  (mod 4)`.
`a n = ∑ₖ C(n, 2k) C(2k, k)`, `C(2k, k) = 2 C(2k - 1, k)` for `k ≥ 1`, and by Lucas' theorem
mod 2, `C(2k - 1, k)` is odd exactly when `k` is a power of two, while
`C(n, 2 ^ (j + 1)) ≡ ⌊n / 2 ^ (j + 1)⌋ (mod 2)`. So an even `n` with an odd number of 1-bits has
`a n ≡ 3 (mod 4)`, impossible when `a n ≡ 1 (mod n ^ 2)` since `4 ∣ n ^ 2`.

(2) Lucas property: for every prime `p`, `a (p m + r) ≡ a m * a r (mod p)` when `r < p`, because
`a n` is the coefficient of `X ^ n` in `T ^ n`, `T = X + (X ^ 2 + 1)`, and over `ZMod p` we have
`T ^ p = T (X ^ p)` (Frobenius). Hence `a n ≡ ∏ a d (mod p)` over the base-`p` digits `d` of `n`.
If some prime `p ∣ n` has digit product `≢ 1 (mod p)`, then `a n ≢ 1 (mod p)`, so
`a n ≢ 1 (mod n ^ 2)`. For `p = 3`, `a 2 = 3`, so this covers every multiple of `3` with a digit
`2` in base `3` (almost all of them).

Both checked numerically against the definition. The remaining steps are the composites where
no prime factor sees a digit product `≢ 1`: odd `n` (`H1`), and even `n` with an even number of
1-bits above bit 0 (`H2`). -/

namespace OMA.R_OeisA2426_conjecture_R1_H2_R1_H2_R1

open OeisA2426

/-- Odd `n` with at least two distinct prime factors, invisible to the Lucas criterion. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n.primeFactors.Nontrivial → Odd n →
    (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod % p = 1) →
    ¬ a n ≡ 1 [MOD n ^ 2]

/-- Even `n` with an even number of 1-bits above bit 0, invisible to the Lucas criterion. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → n.primeFactors.Nontrivial → Even n →
    (∑ j ∈ Finset.range n, n / 2 ^ (j + 1) % 2) % 2 = 0 →
    (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod % p = 1) →
    ¬ a n ≡ 1 [MOD n ^ 2]

lemma lucas2 (N K : ℕ) :
    N.choose K % 2 = ((N % 2).choose (K % 2) * (N / 2).choose (K / 2)) % 2 :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Choose.choose_modEq_choose_mod_mul_choose_div_nat

lemma choose_pow_two_mod (n i : ℕ) : n.choose (2 ^ i) % 2 = n / 2 ^ i % 2 := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    have h1 : 2 ^ (i + 1) % 2 = 0 := by rw [pow_succ]; simp
    have h2 : 2 ^ (i + 1) / 2 = 2 ^ i := by rw [pow_succ]; simp
    rw [lucas2, h1, h2, Nat.choose_zero_right, one_mul, ih, Nat.div_div_eq_div_mul, ← pow_succ']

lemma q_even (q : ℕ) (hq : 1 ≤ q) :
    (2 * (2 * q) - 1).choose (2 * q) % 2 = (2 * q - 1).choose q % 2 := by
  rw [lucas2]
  have h1 : (2 * (2 * q) - 1) % 2 = 1 := by omega
  have h2 : (2 * (2 * q) - 1) / 2 = 2 * q - 1 := by omega
  have h3 : (2 * q) % 2 = 0 := by omega
  have h4 : (2 * q) / 2 = q := by omega
  rw [h1, h2, h3, h4, Nat.choose_zero_right, one_mul]

lemma q_odd (q : ℕ) (hq : 1 ≤ q) : (2 * (2 * q + 1) - 1).choose (2 * q + 1) % 2 = 0 := by
  rw [lucas2]
  have h1 : (2 * (2 * q + 1) - 1) % 2 = 1 := by omega
  have h2 : (2 * (2 * q + 1) - 1) / 2 = 2 * q := by omega
  have h3 : (2 * q + 1) % 2 = 1 := by omega
  have h4 : (2 * q + 1) / 2 = q := by omega
  rw [h1, h2, h3, h4, Nat.choose_self, one_mul, ← Nat.centralBinom_eq_two_mul_choose]
  obtain ⟨c, hc⟩ := Nat.two_dvd_centralBinom_of_one_le hq
  rw [hc]
  simp

lemma q_pow (j : ℕ) : (2 * 2 ^ j - 1).choose (2 ^ j) % 2 = 1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ', q_even (2 ^ j) Nat.one_le_two_pow, ih]

lemma q_not_pow (k : ℕ) : 1 ≤ k → (∀ j, k ≠ 2 ^ j) → (2 * k - 1).choose k % 2 = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hnp
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · have hq : 1 ≤ q := by omega
      rw [q_even q hq]
      exact ih q (by omega) hq (fun j hj => hnp (j + 1) (by rw [hj, pow_succ']))
    · rcases Nat.eq_zero_or_pos q with h0 | hq
      · subst h0; exact absurd rfl (hnp 0)
      · exact q_odd q hq

lemma central (m : ℕ) (hm : 1 ≤ m) : (2 * m).choose m = 2 * (2 * m - 1).choose m := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  have h1 : 2 * (t + 1) = (2 * t + 1) + 1 := by ring
  have h2 : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  rw [h2, h1, Nat.choose_succ_succ', Nat.choose_symm_of_eq_add (show 2 * t + 1 = t + (t + 1) by ring)]
  ring

lemma mul_mod_two (x y : ℕ) : x * y % 2 = (x % 2) * (y % 2) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one y with h' | h' <;> simp [Nat.mul_mod, h, h']

lemma key (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2), (n.choose (2 * (k + 1)) % 2) * ((2 * (k + 1) - 1).choose (k + 1) % 2)
      = ∑ j ∈ Finset.range n, n / 2 ^ (j + 1) % 2 := by
  have step1 : ∀ k ∈ Finset.range (n / 2), (2 * (k + 1) - 1).choose (k + 1) % 2 =
      ∑ j ∈ Finset.range n, if k + 1 = 2 ^ j then 1 else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases h : ∃ j, k + 1 = 2 ^ j
    · obtain ⟨j, hj⟩ := h
      have hjn : j < n := by
        have h1 : 2 ^ j < 2 ^ n := by
          have := @Nat.lt_two_pow_self n
          omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
      rw [hj, q_pow]
      have hinj : ∀ j', (2 ^ j = 2 ^ j') ↔ (j = j') := fun j' =>
        (Nat.pow_right_injective (le_refl 2)).eq_iff
      simp only [hinj]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hjn)]
    · push_neg at h
      rw [q_not_pow (k + 1) (by omega) h]
      exact (Finset.sum_eq_zero (fun j _ => if_neg (h j))).symm
  rw [Finset.sum_congr rfl (fun k hk => by rw [step1 k hk])]
  simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hcond : ∀ k, (k + 1 = 2 ^ j) ↔ (k = 2 ^ j - 1) := fun k => by omega
  simp only [hcond]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rw [show 2 * (2 ^ j - 1 + 1) = 2 ^ (j + 1) by rw [pow_succ']; omega, choose_pow_two_mod]
  · rw [Finset.mem_range] at hmem
    have hlt : n < 2 ^ (j + 1) := by rw [pow_succ']; omega
    rw [Nat.div_eq_of_lt hlt]
    simp

lemma a_mod_four (n : ℕ) :
    a n % 4 = (1 + 2 * ((∑ j ∈ Finset.range n, n / 2 ^ (j + 1) % 2) % 2)) % 4 := by
  have hsplit : a n = 2 * (∑ k ∈ Finset.range (n / 2),
      n.choose (2 * (k + 1)) * (2 * (k + 1) - 1).choose (k + 1)) + 1 := by
    unfold OeisA2426.a
    rw [Finset.sum_range_succ', Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      rw [central (k + 1) (by omega)]
      ring
    · simp
  have hmod : (∑ k ∈ Finset.range (n / 2),
      n.choose (2 * (k + 1)) * (2 * (k + 1) - 1).choose (k + 1)) % 2 =
      (∑ j ∈ Finset.range n, n / 2 ^ (j + 1) % 2) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun k _ => mul_mod_two _ _), key]
  rw [hsplit]
  omega

open Polynomial in
lemma coeff_sq_pow (q : ℕ) :
    ((X ^ 2 + 1 : ℕ[X]) ^ q).coeff q = if Even q then q.choose (q / 2) else 0 := by
  rw [add_pow, finsetSum_coeff]
  simp only [one_pow, mul_one, ← pow_mul, coeff_mul_natCast, coeff_X_pow, ite_mul, one_mul,
    zero_mul, Nat.cast_id]
  split_ifs with hq
  · obtain ⟨t, ht⟩ := hq
    have hc : ∀ i, (q = 2 * i) ↔ (i = t) := fun i => by omega
    simp only [hc]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)), show q / 2 = t by omega]
  · refine Finset.sum_eq_zero (fun i _ => if_neg ?_)
    rintro rfl
    exact hq ⟨i, by ring⟩

open Polynomial in
lemma a_eq_coeff (n : ℕ) : a n = ((X + (X ^ 2 + 1) : ℕ[X]) ^ n).coeff n := by
  rw [add_pow, finsetSum_coeff]
  have h1 : ∀ m ∈ Finset.range (n + 1),
      (X ^ m * (X ^ 2 + 1 : ℕ[X]) ^ (n - m) * (n.choose m : ℕ[X])).coeff n =
      (if Even (n - m) then (n - m).choose ((n - m) / 2) else 0) * n.choose m := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [coeff_mul_natCast, coeff_X_pow_mul', if_pos (by omega), coeff_sq_pow, Nat.cast_id]
  rw [Finset.sum_congr rfl h1]
  have hrefl := Finset.sum_range_reflect
    (fun j => (if Even j then j.choose (j / 2) else 0) * n.choose j) (n + 1)
  have h2 : ∀ m ∈ Finset.range (n + 1),
      (if Even (n - m) then (n - m).choose ((n - m) / 2) else 0) * n.choose m =
      (fun j => (if Even j then j.choose (j / 2) else 0) * n.choose j) (n + 1 - 1 - m) := by
    intro m hm
    rw [Finset.mem_range] at hm
    simp only [show n + 1 - 1 - m = n - m by omega, Nat.choose_symm (show m ≤ n by omega)]
  rw [Finset.sum_congr rfl h2, hrefl]
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hset : (Finset.range (n + 1)).filter (fun j => Even j) =
      (Finset.range (n / 2 + 1)).image (fun k => 2 * k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, t, rfl⟩
      exact ⟨t, by omega, by ring⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by omega, k, by ring⟩
  rw [hset, Finset.sum_image (fun x _ y _ h => by omega)]
  unfold OeisA2426.a
  apply Finset.sum_congr rfl
  intro k _
  rw [show 2 * k / 2 = k by omega, mul_comm]

open Polynomial in
lemma aZ (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((a n : ℕ) : ZMod p) = ((X + (X ^ 2 + 1) : (ZMod p)[X]) ^ n).coeff n := by
  rw [a_eq_coeff n]
  have h : (X + (X ^ 2 + 1) : (ZMod p)[X]) =
      (X + (X ^ 2 + 1) : ℕ[X]).map (Nat.castRingHom (ZMod p)) := by simp
  rw [h, ← Polynomial.map_pow, coeff_map]
  simp

open Polynomial in
lemma lucas_coeff (p : ℕ) [hp : Fact p.Prime] (m r : ℕ) (hr : r < p) :
    ((X + (X ^ 2 + 1) : (ZMod p)[X]) ^ (p * m + r)).coeff (p * m + r) =
      ((X + (X ^ 2 + 1) : (ZMod p)[X]) ^ m).coeff m *
        ((X + (X ^ 2 + 1) : (ZMod p)[X]) ^ r).coeff r := by
  set T : (ZMod p)[X] := X + (X ^ 2 + 1) with hTdef
  have hp0 : 0 < p := hp.out.pos
  have hexp : T ^ p = expand (ZMod p) p T := (ZMod.expand_card T).symm
  have hT : T.natDegree ≤ 2 := by rw [hTdef]; compute_degree!
  have hsplit : T ^ (p * m + r) = expand (ZMod p) p (T ^ m) * T ^ r := by
    rw [pow_add, pow_mul, hexp, map_pow]
  rw [hsplit, coeff_mul, Finset.sum_eq_single (p * m, r)]
  · rw [coeff_expand hp0, if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left m hp0]
  · rintro ⟨i, j⟩ hij hne
    have hij' : i + j = p * m + r := by simpa using hij
    simp only
    rw [coeff_expand hp0]
    split_ifs with hdiv
    · obtain ⟨t, rfl⟩ := hdiv
      rcases lt_trichotomy t m with h | h | h
      · have hle : p * (t + 1) ≤ p * m := Nat.mul_le_mul_left p h
        have hj : 2 * r < j := by rw [mul_add, mul_one] at hle; omega
        have hdeg : (T ^ r).natDegree < j :=
          lt_of_le_of_lt (natDegree_pow_le.trans (by nlinarith)) hj
        rw [coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
      · subst h
        exact absurd (show (p * t, j) = (p * t, r) by rw [show j = r by omega]) hne
      · have hle : p * (m + 1) ≤ p * t := Nat.mul_le_mul_left p h
        rw [mul_add, mul_one] at hle
        omega
    · rw [zero_mul]
  · intro h
    exact absurd (by simp) h

lemma lucas_a (p : ℕ) [Fact p.Prime] (m r : ℕ) (hr : r < p) :
    ((a (p * m + r) : ℕ) : ZMod p) = ((a m : ℕ) : ZMod p) * ((a r : ℕ) : ZMod p) := by
  rw [aZ, aZ, aZ, lucas_coeff p m r hr]

lemma a_digits (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ((a n : ℕ) : ZMod p) = ((((Nat.digits p n).map a).prod : ℕ) : ZMod p) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [OeisA2426.a]
    · rw [Nat.digits_def' hp.out.one_lt hn, List.map_cons, List.prod_cons, Nat.cast_mul,
        ← ih (n / p) (Nat.div_lt_self hn hp.out.one_lt)]
      conv_lhs => rw [← Nat.div_add_mod n p]
      rw [lucas_a p (n / p) (n % p) (Nat.mod_lt _ hp.out.pos), mul_comm]

theorem main : H1 → H2 → OMA.R_OeisA2426_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hn hnt hcong
  by_cases hall : ∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod % p = 1
  · rcases Nat.even_or_odd n with he | ho
    · by_cases hs : (∑ j ∈ Finset.range n, n / 2 ^ (j + 1) % 2) % 2 = 0
      · exact h2 n hn hnt he hs hall hcong
      · have hs1 : (∑ j ∈ Finset.range n, n / 2 ^ (j + 1) % 2) % 2 = 1 := by omega
        have h4 := a_mod_four n
        rw [hs1] at h4
        have hdiv : 4 ∣ n ^ 2 := by
          obtain ⟨t, rfl⟩ := he
          exact ⟨t ^ 2, by ring⟩
        have h41 := hcong.of_dvd hdiv
        unfold Nat.ModEq at h41
        omega
    · exact h1 n hn hnt ho hall hcong
  · push Not at hall
    obtain ⟨p, hp, hpn, hne⟩ := hall
    have : Fact p.Prime := ⟨hp⟩
    have h1p : a n ≡ 1 [MOD p] := hcong.of_dvd (dvd_pow hpn (by norm_num))
    have hz : ((a n : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1p
    rw [a_digits p n] at hz
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz
    rw [Nat.mod_eq_of_lt hp.one_lt] at hmod
    exact hne hmod

end OMA.R_OeisA2426_conjecture_R1_H2_R1_H2_R1

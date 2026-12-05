import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Cyclotomic-order primitive/imprimitive decomposition of seed primes dividing `2^a + 1`

Orthogonal reduction `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R2` of
`Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1` (uniform bound on the number of primes
`p ∈ S` dividing `2^a + 1` for a fixed odd powerful core `c`).

For every odd prime `p ∣ 2^a + 1` (`a ≥ 1`), analyzing the multiplicative order
`d₀ = orderOf (2 : ZMod p)` unconditionally establishes:
1. **Exact 2-adic order separation (`ord_two_dvd_seed`):** `d₀ = 2 * d` for a unique
   divisor `d ∣ a` with `Odd (a / d)`, `p ∣ 2^d + 1`, `2 * d ∣ p - 1`, and
   `2 ^ (a.factorization 2 + 1) ∣ p - 1`. In particular, for even `a`, every seed prime
   satisfies `p ≡ 1 [MOD 4]` and `(1 + p).factorization 2 = 1`.
2. **Exact 2-adic cardinality budget (`card_add_two_val_le`):** comparing `2`-adic
   valuations in the balance equation gives `S.card + σ*(c).factorization 2 ≤ a + 1`.
3. **Squarefreeness outside `c` (`not_sq_dvd_seed_of_balance`):** using `odd_balance_eq`
   from the parent reduction, every `p ∈ S` dividing `2^a + 1` satisfies `¬ p ^ 2 ∣ 2^a + 1`.
4. **Lifting-the-Exponent quotient exclusion (`not_dvd_quotient_of_imprimitive`):** via
   binomial expansion modulo `p^2`, if `p ∣ 2^d + 1` with `d ∣ a`, `Odd (a / d)`, and
   `¬ p ^ 2 ∣ 2^a + 1`, then both `¬ p ∣ a / d` and `¬ p ^ 2 ∣ 2^d + 1`.
5. **Primitive vs. imprimitive dichotomy:** every seed prime `p ∈ S` dividing `2^a + 1`
   is either:
   - *primitive* (`orderOf (2 : ZMod p) = 2 * a`, hence `2 * a ∣ p - 1`, `p ≥ 2 * a + 1`,
     and `p` divides no proper odd-index `2^d + 1`), bounded by `H1`; or
   - *imprimitive* (`orderOf (2 : ZMod p) = 2 * d < 2 * a` with `d ∣ a`, `Odd (a / d)`,
     `2 * d ∣ p - 1`, `¬ p ∣ a / d`, `¬ p^2 ∣ 2^d + 1`, forcing `1 < ordCompl[2] a`),
     bounded by `H2` (empty whenever `a` is a power of `2`).

Credit: @Narden91
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

/-- Uniform bound on primitive seed primes `p ∈ S` dividing `2 ^ a + 1` (those with
`orderOf (2 : ZMod p) = 2 * a`, hence `2 * a ∣ p - 1`, squarefree in `2 ^ a + 1`,
and dividing no proper odd-index `2 ^ d + 1`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ ¬ p ^ 2 ∣ 2 ^ a + 1 ∧ 2 * a ∣ p - 1 ∧
        ∀ d, d ∣ a → d < a → Odd (a / d) → ¬ p ∣ 2 ^ d + 1)).card ≤ K

/-- Uniform bound on imprimitive seed primes `p ∈ S` dividing `2 ^ d + 1` for some
proper odd-index divisor `d ∣ a` (`1 < ordCompl[2] a`, `2 * d ∣ p - 1`, `¬ p ∣ a / d`,
and `¬ p ^ 2 ∣ 2 ^ d + 1`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 < ordCompl[2] a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => ∃ d, d ∣ a ∧ d < a ∧ Odd (a / d) ∧
        2 * d ∣ p - 1 ∧ ¬ p ∣ a / d ∧ ¬ p ^ 2 ∣ 2 ^ d + 1 ∧ p ∣ 2 ^ d + 1)).card ≤ K

section Helpers

/-- For an odd prime `p` dividing `2 ^ a + 1` (`0 < a`), `orderOf (2 : ZMod p) = 2 * d`
where `d ∣ a`, `Odd (a / d)`, `2 * d ∣ p - 1`, and `p ∣ 2 ^ d + 1`. -/
lemma ord_two_dvd_seed {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a)
    (hdvd : p ∣ 2 ^ a + 1) :
    ∃ d : ℕ, orderOf (2 : ZMod p) = 2 * d ∧ d ∣ a ∧ Odd (a / d) ∧
      2 * d ∣ p - 1 ∧ p ∣ 2 ^ d + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd2).symm
  have hpow_neg : (2 : ZMod p) ^ a = -1 := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at hz
    linear_combination hz
  have hneg_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    exact h2ne0 (by linear_combination -h)
  have hpow2a : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hpow_neg]
    norm_num
  set d₀ : ℕ := orderOf (2 : ZMod p)
  have hd₀_dvd_2a : d₀ ∣ 2 * a := orderOf_dvd_of_pow_eq_one hpow2a
  have hd₀_not_dvd_a : ¬ d₀ ∣ a := by
    intro h
    have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    exact hneg_ne (hpow_neg.symm.trans h1)
  have hd₀_pos : 0 < d₀ := Nat.pos_of_dvd_of_pos hd₀_dvd_2a (by omega)
  have hd₀_even : 2 ∣ d₀ := by
    by_contra hnot2
    have hcop : Nat.Coprime d₀ 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
    exact hd₀_not_dvd_a (hcop.dvd_of_dvd_mul_left hd₀_dvd_2a)
  obtain ⟨d, hd_eq⟩ := hd₀_even
  have hd_pos : 0 < d := by omega
  have hd_dvd_a : d ∣ a := by
    rw [hd_eq] at hd₀_dvd_2a
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd₀_dvd_2a
  have hq_odd : Odd (a / d) := by
    by_contra hnotodd
    rw [Nat.not_odd_iff_even] at hnotodd
    obtain ⟨r, hr⟩ := hnotodd
    have hda : d * (a / d) = a := Nat.mul_div_cancel' hd_dvd_a
    have hdiv : d₀ ∣ a := ⟨r, by rw [hd_eq, ← hda, hr]; ring⟩
    exact hd₀_not_dvd_a hdiv
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hd₀_dvd_pm1 : d₀ ∣ p - 1 := orderOf_dvd_of_pow_eq_one hflt
  have hsq : ((2 : ZMod p) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hd_eq]
    exact pow_orderOf_eq_one (2 : ZMod p)
  have h2d_neg : (2 : ZMod p) ^ d = -1 := by
    rcases sq_eq_one_iff.mp hsq with h1 | hneg
    · have hdiv : d₀ ∣ d := orderOf_dvd_of_pow_eq_one h1
      have hle : d₀ ≤ d := Nat.le_of_dvd hd_pos hdiv
      omega
    · exact hneg
  have hp_dvd_2d : p ∣ 2 ^ d + 1 := by
    refine (ZMod.natCast_eq_zero_iff (2 ^ d + 1) p).mp ?_
    push_cast
    linear_combination h2d_neg
  exact ⟨d, hd_eq, hd_dvd_a, hq_odd, hd_eq ▸ hd₀_dvd_pm1, hp_dvd_2d⟩

/-- Every prime `p ∣ 2 ^ a + 1` (`0 < a`, `p ≠ 2`) satisfies `2 ^ (a.factorization 2 + 1) ∣ p - 1`. -/
lemma two_pow_succ_val_dvd_sub_one {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a)
    (hdvd : p ∣ 2 ^ a + 1) :
    2 ^ (a.factorization 2 + 1) ∣ p - 1 := by
  obtain ⟨d, _, hd_dvd, hq_odd, h2d_dvd, _⟩ := ord_two_dvd_seed hp hp2 ha hdvd
  have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd_dvd; omega
  have hq0 : a / d ≠ 0 := hq_odd.pos.ne'
  have hnot2q : ¬ 2 ∣ a / d := by obtain ⟨k, hk⟩ := hq_odd; omega
  have hval : a.factorization 2 = d.factorization 2 := by
    have hmul : d * (a / d) = a := Nat.mul_div_cancel' hd_dvd
    rw [← hmul, Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot2q, add_zero]
  rw [hval, pow_succ']
  exact (mul_dvd_mul_left 2 (Nat.ordProj_dvd d 2)).trans h2d_dvd

/-- For even `a > 0` and an odd prime `p ∣ 2 ^ a + 1`, we have `4 ∣ p - 1` and
`(1 + p).factorization 2 = 1`. -/
lemma even_exp_seed_two_val {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a)
    (heven : 2 ∣ a) (hdvd : p ∣ 2 ^ a + 1) :
    4 ∣ p - 1 ∧ (1 + p).factorization 2 = 1 := by
  have hv_ge : 1 ≤ a.factorization 2 := by
    have hpos : 0 < a.factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two ha.ne' heven
    omega
  have hpow : 2 ^ 2 ∣ 2 ^ (a.factorization 2 + 1) := Nat.pow_dvd_pow 2 (by omega)
  have h4 : 4 ∣ p - 1 := hpow.trans (two_pow_succ_val_dvd_sub_one hp hp2 ha hdvd)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2dvd : 2 ∣ 1 + p := by obtain ⟨k, hk⟩ := h4; omega
  have h4ndvd : ¬ 4 ∣ 1 + p := by obtain ⟨k, hk⟩ := h4; omega
  refine ⟨h4, ?_⟩
  have hge1 : 1 ≤ (1 + p).factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2dvd
  have hlt2 : (1 + p).factorization 2 < 2 := by
    by_contra hge2
    have hle2 : 2 ≤ (1 + p).factorization 2 := by omega
    exact h4ndvd ((Nat.pow_dvd_pow 2 hle2).trans (Nat.ordProj_dvd (1 + p) 2))
  omega

/-- Exact 2-adic valuation conservation and cardinality budget `S.card + v_2(σ*(c)) ≤ a + 1`. -/
lemma two_adic_budget {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)).factorization 2 +
      ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
    S.card + (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)).factorization 2 ≤ a + 1 := by
  let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hσ0 : σ ≠ 0 := (Finset.prod_pos fun _ _ => by omega).ne'
  have h2a1_odd : ¬ 2 ∣ 2 ^ a + 1 := by
    have : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero ha.ne').add_odd odd_one
    obtain ⟨k, hk⟩ := this; omega
  have hc_not2 : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have hS_not2 : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro hd
    obtain ⟨p, hpS, hdp⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hd
    exact (hp p hpS).2 (((hp p hpS).1.dvd_iff_eq (by decide : 2 ≠ 1)).mp hdp)
  have hS0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h => (hp p h).1.ne_zero
  have h1S0 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  rw [sigma_power_two_times ha hc] at hbal
  have hf := congrArg (fun n : ℕ => n.factorization 2) hbal
  have hprod_fac : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by omega)]
    simp [Finsupp.finsetSum_apply]
  have hL : (((2 ^ a + 1) * σ) * ∏ p ∈ S, (1 + p)).factorization 2 =
      σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) hσ0) h1S0,
      Nat.factorization_mul (by positivity) hσ0, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h2a1_odd, zero_add, hprod_fac]
  have hR : ((2 * (2 ^ a * c)) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    have hrew : 2 * (2 ^ a * c) = 2 ^ (a + 1) * c := by rw [pow_succ]; ring
    rw [hrew, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) hc.pos.ne') hS0,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) hc.pos.ne',
      Finsupp.add_apply, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hc_not2,
      Nat.factorization_eq_zero_of_not_dvd hS_not2, add_zero, add_zero]
  have heq : σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 := by
    rw [hL, hR] at hf; exact hf
  have hcard : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    calc S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ ∑ p ∈ S, (1 + p).factorization 2 := Finset.sum_le_sum fun p hpS => by
        have hodd : Odd p := (hp p hpS).1.odd_of_ne_two (hp p hpS).2
        have h2d : 2 ∣ 1 + p := by obtain ⟨k, hk⟩ := hodd; omega
        exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2d
  dsimp only [σ] at heq
  exact ⟨heq, by omega⟩

/-- Every prime `p ∈ S` dividing `2 ^ a + 1` divides it only to the first power (`¬ p ^ 2 ∣ 2 ^ a + 1`). -/
lemma not_sq_dvd_seed_of_balance {a c p : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hpS : p ∈ S) (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
        (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    ¬ p ^ 2 ∣ 2 ^ a + 1 := by
  have hp : p.Prime := (hS p hpS).1
  have hp_not_b : ¬ p ∣ 2 ^ a * c := (hS p hpS).2
  have hp_not_c : ¬ p ∣ c := fun h => hp_not_b (dvd_mul_of_dvd_right h _)
  have hp_ne2 : ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun q hq =>
    ⟨(hS q hq).1, fun h => (hS q hq).2 (h ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)⟩
  have hodd := odd_balance_eq ha hc hp_ne2 hbal
  intro hsq
  have hdivR : p ^ 2 ∣ c * ∏ q ∈ S, q := by
    rw [← hodd]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsq _) _
  have hprod_split : ∏ q ∈ S, q = p * ∏ q ∈ S.erase p, q := (Finset.mul_prod_erase S id hpS).symm
  rw [hprod_split, pow_two] at hdivR
  have hdivR' : p * p ∣ p * (c * ∏ q ∈ S.erase p, q) := by
    simpa [mul_left_comm, mul_comm, mul_assoc] using hdivR
  have hdiv_rem : p ∣ c * ∏ q ∈ S.erase p, q :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hdivR'
  rcases hp.dvd_mul.mp hdiv_rem with hpc | hperase
  · exact hp_not_c hpc
  · obtain ⟨q, hq_er, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hperase
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq_er).1
    have hq_prime : q.Prime := (hS q (Finset.mem_erase.mp hq_er).2).1
    exact hq_ne ((hq_prime.dvd_iff_eq hp.ne_one).mp hpq)

/-- Lifting-the-Exponent exclusion via binomial expansion mod `p^2`: if `p` is an odd prime
with `p ∣ 2 ^ d + 1`, `d ∣ a`, `Odd (a / d)`, and `¬ p ^ 2 ∣ 2 ^ a + 1`, then `¬ p ∣ a / d`
and `¬ p ^ 2 ∣ 2 ^ d + 1`. -/
lemma not_dvd_quotient_of_imprimitive {p d a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : d ∣ a) (hq_odd : Odd (a / d)) (hpd : p ∣ 2 ^ d + 1) (hnsq : ¬ p ^ 2 ∣ 2 ^ a + 1) :
    ¬ p ∣ a / d ∧ ¬ p ^ 2 ∣ 2 ^ d + 1 := by
  have hd_dvd_2a : 2 ^ d + 1 ∣ 2 ^ a + 1 := by
    have ha_eq : a = d * (a / d) := (Nat.mul_div_cancel' hd).symm
    rw [ha_eq, pow_mul]
    have h := hq_odd.nat_add_dvd_pow_add_pow (2 ^ d) 1
    simpa using h
  refine ⟨?_, fun hsqd => hnsq (hsqd.trans hd_dvd_2a)⟩
  intro hpq
  obtain ⟨m, hm⟩ := hpq
  have hm_odd : Odd m := by
    rw [hm] at hq_odd
    exact (Nat.odd_mul.mp hq_odd).2
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hx_dvd : p ∣ 2 ^ (d * m) + 1 := by
    have h1 : 2 ^ d + 1 ∣ (2 ^ d) ^ m + 1 := by
      simpa using hm_odd.nat_add_dvd_pow_add_pow (2 ^ d) 1
    rw [pow_mul]
    exact hpd.trans h1
  obtain ⟨t, ht⟩ := hx_dvd
  have ha_eq : a = (d * m) * p := by
    have := (Nat.mul_div_cancel' hd).symm
    rw [hm] at this
    linarith
  have hsqZ : ((p : ℤ) ^ 2) ∣ ((2 ^ a + 1 : ℕ) : ℤ) := by
    have hxZ : (2 : ℤ) ^ (d * m) = (p : ℤ) * (t : ℤ) + (-1 : ℤ) := by
      have : ((2 ^ (d * m) + 1 : ℕ) : ℤ) = ((p * t : ℕ) : ℤ) := by exact_mod_cast ht
      push_cast at this
      linarith
    have hbin : ((2 ^ a + 1 : ℕ) : ℤ) = ((p : ℤ) * (t : ℤ) + (-1 : ℤ)) ^ p + 1 := by
      rw [ha_eq, pow_mul]
      push_cast
      rw [hxZ]
    rw [hbin, add_pow, Finset.sum_range_succ']
    have h0 : ((p : ℤ) * (t : ℤ)) ^ 0 * (-1 : ℤ) ^ (p - 0) * (p.choose 0 : ℤ) + 1 = 0 := by
      simp [hp_odd.neg_one_pow]
    have hsum_eq :
        (∑ k ∈ Finset.range p, ((p : ℤ) * (t : ℤ)) ^ (k + 1) * (-1 : ℤ) ^ (p - (k + 1)) *
          (p.choose (k + 1) : ℤ)) +
          ((p : ℤ) * (t : ℤ)) ^ 0 * (-1 : ℤ) ^ (p - 0) * (p.choose 0 : ℤ) + 1 =
        ∑ k ∈ Finset.range p, ((p : ℤ) * (t : ℤ)) ^ (k + 1) * (-1 : ℤ) ^ (p - (k + 1)) *
          (p.choose (k + 1) : ℤ) := by
      linarith [h0]
    rw [hsum_eq]
    apply Finset.dvd_sum
    intro k _
    cases k with
    | zero =>
      simp only [Nat.choose_one_right, zero_add, pow_one]
      refine ⟨(t : ℤ) * (-1 : ℤ) ^ (p - 1), ?_⟩
      ring
    | succ k' =>
      have hpow2 : (p : ℤ) ^ 2 ∣ ((p : ℤ) * (t : ℤ)) ^ (k' + 2) := by
        rw [mul_pow, pow_add]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow2 _) _
  have hsqN : p ^ 2 ∣ 2 ^ a + 1 := by exact_mod_cast hsqZ
  exact hnsq hsqN

/-- A proper odd-index divisor `d ∣ a` (`d < a`, `Odd (a / d)`) forces `1 < ordCompl[2] a`. -/
lemma one_lt_ordCompl_of_proper_odd_dvd {a d : ℕ} (ha : 0 < a) (hd : d ∣ a) (hlt : d < a)
    (hodd : Odd (a / d)) : 1 < ordCompl[2] a := by
  have hmul : d * (a / d) = a := Nat.mul_div_cancel' hd
  have hq_gt1 : 1 < a / d := by
    rcases Nat.lt_trichotomy (a / d) 1 with h0 | h1 | hgt
    · rw [Nat.lt_one_iff.mp h0, mul_zero] at hmul; omega
    · rw [h1, mul_one] at hmul; omega
    · exact hgt
  have hq_dvd_a : a / d ∣ 2 ^ a.factorization 2 * ordCompl[2] a := by
    rw [Nat.ordProj_mul_ordCompl_eq_self a 2]
    exact Nat.div_dvd_of_dvd hd
  have hcop : Nat.Coprime (a / d) (2 ^ a.factorization 2) :=
    Nat.Coprime.pow_right _ (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by obtain ⟨k, hk⟩ := hodd; omega)).symm
  have hq_dvd_oc : a / d ∣ ordCompl[2] a := hcop.dvd_of_dvd_mul_left hq_dvd_a
  have hoc_pos : 0 < ordCompl[2] a := Nat.ordCompl_pos 2 ha.ne'
  exact lt_of_lt_of_le hq_gt1 (Nat.le_of_dvd hoc_pos hq_dvd_oc)

/-- Every seed prime `p ∈ S` dividing `2 ^ a + 1` is either primitive (`2 * a ∣ p - 1`
and dividing no proper odd-index `2 ^ d + 1`) or imprimitive (dividing some proper
odd-index `2 ^ d + 1` with `1 < ordCompl[2] a`, `2 * d ∣ p - 1`, `¬ p ∣ a / d`, and
`¬ p ^ 2 ∣ 2 ^ d + 1`). -/
lemma seed_prime_primitive_or_imprimitive {a c p : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hpS : p ∈ S) (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
        (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q))
    (hdvd : p ∣ 2 ^ a + 1) :
    (p ∣ 2 ^ a + 1 ∧ ¬ p ^ 2 ∣ 2 ^ a + 1 ∧ 2 * a ∣ p - 1 ∧
      ∀ d, d ∣ a → d < a → Odd (a / d) → ¬ p ∣ 2 ^ d + 1) ∨
    (1 < ordCompl[2] a ∧ ∃ d, d ∣ a ∧ d < a ∧ Odd (a / d) ∧
      2 * d ∣ p - 1 ∧ ¬ p ∣ a / d ∧ ¬ p ^ 2 ∣ 2 ^ d + 1 ∧ p ∣ 2 ^ d + 1) := by
  have hp : p.Prime := (hS p hpS).1
  have hp2 : p ≠ 2 := fun h => (hS p hpS).2 (h ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hnsq := not_sq_dvd_seed_of_balance ha hc hpS hS hbal
  obtain ⟨d, hord, hd_dvd, hq_odd, h2d_pm1, hpd⟩ := ord_two_dvd_seed hp hp2 ha hdvd
  have hd_le : d ≤ a := Nat.le_of_dvd ha hd_dvd
  rcases eq_or_lt_of_le hd_le with rfl | hd_lt
  · refine Or.inl ⟨hdvd, hnsq, h2d_pm1, fun d' _ hd'_lt _ hpd' => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have hz : ((2 ^ d' + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpd'
    push_cast at hz
    have hneg : (2 : ZMod p) ^ d' = -1 := by linear_combination hz
    have hpow2d' : (2 : ZMod p) ^ (2 * d') = 1 := by rw [mul_comm, pow_mul, hneg]; norm_num
    have hdiv : orderOf (2 : ZMod p) ∣ 2 * d' := orderOf_dvd_of_pow_eq_one hpow2d'
    rw [hord] at hdiv
    have hd'_pos : 0 < d' := by
      by_contra h0
      have hd'0 : d' = 0 := by omega
      subst hd'0
      have : p ∣ 2 := by simpa using hpd'
      exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp this).symm
    have hle : 2 * d ≤ 2 * d' := Nat.le_of_dvd (by omega) hdiv
    omega
  · obtain ⟨hnq, hnsqd⟩ := not_dvd_quotient_of_imprimitive hp hp2 hd_dvd hq_odd hpd hnsq
    exact Or.inr ⟨one_lt_ordCompl_of_proper_odd_dvd ha hd_dvd hd_lt hq_odd,
      d, hd_dvd, hd_lt, hq_odd, h2d_pm1, hnq, hnsqd, hpd⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨K1, hK1⟩ := h1 c hc hpow
  obtain ⟨K2, hK2⟩ := h2 c hc hpow
  refine ⟨K1 + K2, ?_⟩
  intro a S b u ha hS hsub hp hbal
  let Pprim := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ ¬ p ^ 2 ∣ 2 ^ a + 1 ∧ 2 * a ∣ p - 1 ∧
    ∀ d, d ∣ a → d < a → Odd (a / d) → ¬ p ∣ 2 ^ d + 1)
  let Pimp := S.filter (fun p => ∃ d, d ∣ a ∧ d < a ∧ Odd (a / d) ∧
    2 * d ∣ p - 1 ∧ ¬ p ∣ a / d ∧ ¬ p ^ 2 ∣ 2 ^ d + 1 ∧ p ∣ 2 ^ d + 1)
  have hcov : S.filter (fun p => p ∣ 2 ^ a + 1) ⊆ Pprim ∪ Pimp := by
    intro p hpF
    obtain ⟨hpS, hdvd⟩ := Finset.mem_filter.mp hpF
    rcases seed_prime_primitive_or_imprimitive (by omega : 0 < a) hc hpS hp hbal hdvd with hP | ⟨_, hI⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpS, hI⟩)
  have h1' : Pprim.card ≤ K1 := hK1 a S ha hS hsub hp hbal
  have h2' : Pimp.card ≤ K2 := by
    by_cases hoc : 1 < ordCompl[2] a
    · exact hK2 a S ha hoc hS hsub hp hbal
    · have hempty : Pimp = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hpI
        obtain ⟨_, d, hd_dvd, hd_lt, hq_odd, _, _, _, _⟩ := Finset.mem_filter.mp hpI
        exact hoc (one_lt_ordCompl_of_proper_odd_dvd (by omega) hd_dvd hd_lt hq_odd)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le K2
  calc (S.filter (fun p => p ∣ 2 ^ a + 1)).card
      ≤ (Pprim ∪ Pimp).card := Finset.card_le_card hcov
    _ ≤ Pprim.card + Pimp.card := Finset.card_union_le Pprim Pimp
    _ ≤ K1 + K2 := Nat.add_le_add h1' h2'

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2

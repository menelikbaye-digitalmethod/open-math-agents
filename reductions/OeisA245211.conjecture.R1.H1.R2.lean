import OMAReductions.R_OeisA245211_conjecture_R1
import Mathlib

/-! Let p occur with exponent e in a positive fixed point. For any odd
    prime ℓ dividing e+1, the residue of p^(e+1) modulo ℓ cannot be 1.
    Moreover ℓ(ℓ−1) cannot divide e+1, even when ℓ=p. These tests restrict
    both remaining cases, the powerful integers and the powerful integers
    times one coprime prime, following the split in PR 113843.
    The moment identities and divisor-count bound follow reduction R3,
    which credits R1 and formal-conjectures PR 8119 for the cofactor bound. -/

-- Credit: @2894638479
namespace OMA.R_OeisA245211_conjecture_R1_H1_R2

open Finset OeisA245211

private theorem moment_eq {x : ℕ} (hx : x ≠ 0) :
    (∑ d ∈ x.divisors, d * d.divisors.card) = a x + x * x.divisors.card := by
  conv_lhs => rw [← Nat.insert_self_properDivisors hx, sum_insert Nat.self_notMem_properDivisors]
  simp [a, add_comm]

private theorem moment_mul {x y : ℕ} (h : x.Coprime y) :
    (∑ d ∈ (x*y).divisors, d * d.divisors.card) = (∑ d ∈ x.divisors, d * d.divisors.card) * (∑ d ∈ y.divisors, d * d.divisors.card) := by
  rw [h.divisors_mul, sum_map]
  change (∑ z ∈ (x.divisors ×ˢ y.divisors).attach,
    z.val.1 * z.val.2 * (z.val.1 * z.val.2).divisors.card) = _
  rw [sum_attach (f := fun z : ℕ × ℕ => z.1*z.2*(z.1*z.2).divisors.card),
    sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hj)).card_divisors_mul]
  ring

private theorem card_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p^e).divisors.card = e+1 := by simp [Nat.divisors_prime_pow hp]

private theorem cofactor_budget {p m : ℕ} (hp : 1 < p) (hm : 1 < m)
    (hfix : a (p*m) = p*m) : m.divisors.card < p := by
  let f := fun d : ℕ => d * d.divisors.card
  have hlt : m < p*m := by nlinarith
  have hm' : m ∈ (p*m).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _, hlt⟩
  have h1 : 1 ∈ (p*m).properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
  have h1' : 1 ∈ (p*m).properDivisors.erase m :=
    mem_erase.mpr ⟨by omega, h1⟩
  have hs := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) h1'
  have ht := sum_erase_add (p*m).properDivisors f hm'
  change (∑ d ∈ (p*m).properDivisors, f d) = p*m at hfix
  rw [hfix] at ht
  have hf : f 1 = 1 := by simp [f]
  rw [hf] at hs
  change _ + m * m.divisors.card = p*m at ht
  have hstrict : m * m.divisors.card < p*m := by omega
  rw [Nat.mul_comm p m] at hstrict
  exact (Nat.mul_lt_mul_left (by omega : 0 < m)).mp hstrict

/-- Every prime divisor gives an upper bound for the total divisor count. -/
theorem divisor_count_bound {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hd : p ∣ n) (hfix : a n = n) : n.divisors.card ≤ 2*(p-1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hp.factorization_pos_of_dvd hn.ne' hd).ne'
  let b := ordCompl[p] n
  have hbp : 0 < b := Nat.ordCompl_pos p hn.ne'
  have hc : p.Coprime b := Nat.coprime_ordCompl hp hn.ne'
  have he : p^(k+1) * b = n := by
    exact (congrArg (fun j => p^j*b) hk.symm).trans (Nat.ordProj_mul_ordCompl_eq_self n p)
  have he' : p * (p^k*b) = n := by rw [← he, pow_succ']; ac_rfl
  have hpos : 0 < p^k*b := Nat.mul_pos (pow_pos hp.pos _) hbp
  have hgt : 1 < p^k*b := by
    by_contra! h
    have hm : p^k*b = 1 := by omega
    rw [hm, mul_one] at he'
    have hprime : a p = 1 := by simp [a, hp.properDivisors]
    have := hp.one_lt
    rw [← he', hprime] at hfix
    omega
  have hb := cofactor_budget hp.one_lt hgt (by simpa only [he'] using hfix)
  rw [(hc.pow_left k).card_divisors_mul, card_pow hp] at hb
  rw [← he, (hc.pow_left (k+1)).card_divisors_mul, card_pow hp]
  have hp1 := hp.one_lt
  have hh : (k+1+1)*b.divisors.card ≤ 2*((k+1)*b.divisors.card) := by
    nlinarith only [Nat.zero_le (k*b.divisors.card)]
  omega

lemma weighted_geometric_identity {R : Type*} [CommRing R] (a : R) (r : ℕ) :
    (∑ j ∈ Finset.range r, ((j : R) + 1) * a ^ j) * (a - 1) ^ 2 =
      (r : R) * a ^ (r + 1) - ((r : R) + 1) * a ^ r + 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    simp only [Nat.cast_succ, pow_succ]
    ring

lemma twice_weight_sum {R : Type*} [CommRing R] (r : ℕ) :
    (∑ j ∈ Finset.range r, ((j : R) + 1)) * 2 = (r : R) * ((r : R) + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Nat.cast_succ]
    ring

theorem dvd_weighted_geometric_of_pow_eq_one {ℓ p t : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2)
    (ht : ℓ ∣ t) (hpow : (p : ZMod ℓ) ^ t = 1) :
    ℓ ∣ ∑ j ∈ Finset.range t, (j + 1) * p ^ j := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hz := (ZMod.natCast_eq_zero_iff t ℓ).mpr ht
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  by_cases he : (p : ZMod ℓ) = 1
  · simp only [he, one_pow, mul_one]
    have htwo : (2 : ZMod ℓ) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h
      exact hodd (le_antisymm (Nat.le_of_dvd (by decide) hd) hℓ.two_le)
    have htri := twice_weight_sum (R := ZMod ℓ) t
    rw [hz, zero_mul] at htri
    exact (mul_eq_zero.mp htri).resolve_right htwo
  · have hid := weighted_geometric_identity (p : ZMod ℓ) t
    rw [hz, hpow] at hid
    simp only [zero_mul, zero_add, mul_one, zero_sub, neg_add_cancel] at hid
    exact (mul_eq_zero.mp hid).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr he))

theorem fixed_exponent_order_sieve {n : ℕ} (hn : 0 < n) (hf : a n = n)
    {p ℓ : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hℓ : ℓ.Prime) (hodd : 2 < ℓ)
    (hdiv : ℓ ∣ n.factorization p + 1) : (p : ZMod ℓ) ^ (n.factorization p + 1) ≠ 1 := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  intro hroot
  let e := n.factorization p
  let b := ordCompl[p] n
  have hfac : p^e * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hc : p.Coprime b := Nat.coprime_ordCompl hp hn.ne'
  have he : 0 < e := hp.factorization_pos_of_dvd hn.ne' hpn
  have hne : p ≠ ℓ := by
    intro h
    have hzero : (p : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (h ▸ dvd_refl _)
    simp [hzero] at hroot
  have hunit : ¬ ℓ ∣ n := by
    rintro ⟨m, hm⟩
    have hpm : p^e ∣ m := by
      apply (((Nat.coprime_primes hp hℓ).mpr hne).pow_left e).dvd_of_dvd_mul_left
      rw [← hm, ← hfac]
      exact dvd_mul_right _ _
    have hmpos : 0 < m := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz, hm] at hn
    have hsize : e+1 ≤ m.divisors.card := by
      rw [← card_pow hp e]
      exact Finset.card_le_card (Nat.divisors_subset_of_dvd hmpos.ne' hpm)
    have hmgt : 1 < m := by
      by_contra! hz
      have : m = 1 := by omega
      simp [this] at hsize
      omega
    have hbudget := cofactor_budget hℓ.one_lt hmgt (hm ▸ hf)
    have hbound : ℓ ≤ e+1 := Nat.le_of_dvd (by omega) hdiv
    omega
  have hlocal := dvd_weighted_geometric_of_pow_eq_one hℓ (by omega) hdiv hroot
  have hpow : ℓ ∣ ∑ d ∈ (p^e).divisors, d*d.divisors.card := by
    simpa only [Nat.divisors_prime_pow hp, sum_map, Function.Embedding.coeFn_mk,
      card_map, card_range, Nat.mul_comm] using hlocal
  have hall : ℓ ∣ ∑ d ∈ n.divisors, d*d.divisors.card := by
    rw [← hfac, moment_mul (hc.pow_left e)]
    exact hpow.trans (dvd_mul_right _ _)
  rw [moment_eq hn.ne', hf, Nat.add_comm, ← Nat.mul_add_one] at hall
  have hD : ℓ ∣ n.divisors.card := by
    rw [← hfac, (hc.pow_left e).card_divisors_mul, card_pow hp]
    exact hdiv.trans (dvd_mul_right _ _)
  have hplus := (hℓ.dvd_mul.mp hall).resolve_left hunit
  exact hℓ.not_dvd_one ((Nat.dvd_add_iff_right hD).mpr hplus)

/-- The exponent-only obstruction also excludes the case in which the tested
    prime is the base. In particular, no exponent can be 5 modulo 6. -/
theorem fixed_exponent_sieve {n : ℕ} (hn : 0 < n) (hf : a n = n)
    {p ℓ : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hℓ : ℓ.Prime) (hodd : 2 < ℓ) :
    ¬ ℓ * (ℓ-1) ∣ n.factorization p + 1 := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  intro hdiv
  let e := n.factorization p
  have hsize : e+1 ≤ n.divisors.card := by
    rw [← card_pow hp e]
    apply Finset.card_le_card (Nat.divisors_subset_of_dvd hn.ne' ?_)
    exact ⟨ordCompl[p] n, (Nat.ordProj_mul_ordCompl_eq_self n p).symm⟩
  have hperiod : ℓ*(ℓ-1) ≤ e+1 := Nat.le_of_dvd (Nat.succ_pos e) hdiv
  have hunit : ¬ ℓ ∣ n := by
    intro hd
    have hlimit := divisor_count_bound hn hℓ hd hf
    have strict : 2*(ℓ-1) < ℓ*(ℓ-1) := Nat.mul_lt_mul_of_pos_right hodd (by omega)
    omega
  have hpz : (p : ZMod ℓ) ≠ 0 :=
    fun h => hunit (((ZMod.natCast_eq_zero_iff _ _).mp h).trans hpn)
  have hs := fixed_exponent_order_sieve hn hf hp hpn hℓ hodd ((dvd_mul_right ℓ (ℓ-1)).trans hdiv)
  obtain ⟨k,hk⟩ := (dvd_mul_left (ℓ-1) ℓ).trans hdiv
  apply hs
  rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hpz, one_pow]

/-- If an odd prime ℓ divides e+1, a base p congruent to 1 modulo ℓ is
    impossible. For ℓ=3 this excludes p≡1 and e≡2 simultaneously. -/
theorem base_ne_one_of_dvd_exponent_succ {n p ℓ : ℕ} (hn : 0 < n) (hf : a n = n)
    (hp : p.Prime) (hpn : p ∣ n) (hℓ : ℓ.Prime) (hodd : 2 < ℓ)
    (hd : ℓ ∣ n.factorization p + 1) : (p : ZMod ℓ) ≠ 1 := by
  intro h
  exact fixed_exponent_order_sieve hn hf hp hpn hℓ hodd hd (by simp [h])


private theorem decompose {n : ℕ} (h : ¬(∀ q : ℕ, q.Prime → q ∣ n → q^2 ∣ n)) :
    ∃ m p : ℕ, p.Prime ∧ m.Coprime p ∧ n = m*p := by
  push Not at h
  obtain ⟨p, hp, ⟨m, rfl⟩, hnd⟩ := h
  refine ⟨m, p, hp, (hp.coprime_iff_not_dvd.mpr ?_).symm, Nat.mul_comm _ _⟩
  intro hd
  apply hnd
  rw [pow_two]
  exact Nat.mul_dvd_mul_left _ hd

/-- Exclude powerful fixed points that pass the exponent sieve. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → (∀ q : ℕ, q.Prime → q ∣ n → q^2 ∣ n) → (∀ r ℓ : ℕ, r.Prime → r ∣ n → ℓ.Prime → 2 < ℓ →
      (¬ ℓ * (ℓ-1) ∣ n.factorization r + 1) ∧
      (ℓ ∣ n.factorization r + 1 → (r : ZMod ℓ)^(n.factorization r + 1) ≠ 1)) → a n ≠ n

/-- Exclude fixed points formed by adjoining a single coprime prime to a
    powerful integer, when their exponents pass the sieve. -/
def H2 : Prop := ∀ m p : ℕ, p.Prime → m.Coprime p → (∀ q : ℕ, q.Prime → q ∣ m → q^2 ∣ m) →
  0 < m → (∀ r ℓ : ℕ, r.Prime → r ∣ (m*p) → ℓ.Prime → 2 < ℓ →
      (¬ ℓ * (ℓ-1) ∣ (m*p).factorization r + 1) ∧
      (ℓ ∣ (m*p).factorization r + 1 → (r : ZMod ℓ)^((m*p).factorization r + 1) ≠ 1)) → a (m*p) ≠ m*p

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1.H1 := by
  intro h1 h2 n hn hf
  have hs (r ℓ : ℕ) (hr : r.Prime) (hd : r ∣ n) (hℓ : ℓ.Prime) (ho : 2 < ℓ) :=
    And.intro (fixed_exponent_sieve hn hf hr hd hℓ ho) (fixed_exponent_order_sieve hn hf hr hd hℓ ho)
  by_cases h : (∀ q : ℕ, q.Prime → q ∣ n → q^2 ∣ n)
  · exact False.elim (h1 n hn h hs hf)
  obtain ⟨m, p, hp, hmp, rfl⟩ := decompose h
  by_cases hm : (∀ q : ℕ, q.Prime → q ∣ m → q^2 ∣ m)
  · have hmpos : 0 < m := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hn
    exact False.elim (h2 m p hp hmp hm hmpos hs hf)
  obtain ⟨b, q, hq, hbq, rfl⟩ := decompose hm
  exact ⟨b, q, p, rfl, hq, hp, hbq, hmp⟩

end OMA.R_OeisA245211_conjecture_R1_H1_R2

import OMAStatements.S_oeis_a306270
import Mathlib

/-!
# OEIS A306270: semiprimes k > 4 with b^(k(k-1)) = 1 mod k^2 for all b coprime to k have the form p*(p^2 - p + 1)

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Let k = pq with p <= q primes, E = k(k-1). (1) p = q is impossible: then p is odd (k > 4), and for b
= 1 + p one has (1+p)^(p^2) = 1 + p^3 mod p^4, so b^E = (1+p^3)^(p^2-1) = 1 - p^3 mod p^4, not 1.
(2) So p < q. Every nonzero residue x mod p is represented by some b coprime to pq, so x^E = 1 mod p
for all such x, which forces p-1 | E (a generator of the units mod p has order p-1); likewise q-1 |
E. (3) Since E = pq(pq-1) is q(q-1) mod p-1 and p(p-1) mod q-1: p-1 | q(q-1) and q-1 | p(p-1). With
g = gcd(p-1,q-1), p-1 = gu, q-1 = gv, gcd(u,v) = 1: u | qv so u | q, and u <= p-1 < q gives u = 1,
i.e. p-1 | q-1. Write q-1 = t(p-1), t > 1; then t | p, so t = p and q = p^2 - p + 1.
-/

open OMA.S_oeis_a306270

namespace OMA.A306270Proof

-- LTE excludes prime squares greater than four.
lemma not_prime_square (p : ℕ) (hp : p.Prime) (hk : 4 < p * p)
    (hs : InSequence (p * p)) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have hp1 := hp.one_lt
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    norm_num at hk
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hc : (1 + p).Coprime p := by simp
  have hx : ¬ p ∣ 1 + p := hp.coprime_iff_not_dvd.mp hc.symm
  have hpp : p ∣ p ^ 2 := by exact ⟨p, by ring⟩
  have hsquare : 4 < p ^ 2 := by nlinarith
  have hn : ¬ p ∣ p ^ 2 - 1 := by
    intro h
    have hd := Nat.dvd_sub hpp h
    have he : p ^ 2 - (p ^ 2 - 1) = 1 := by omega
    rw [he] at hd
    exact hp.not_dvd_one hd
  have hE : p ^ 2 * (p ^ 2 - 1) ≠ 0 := by
    exact mul_ne_zero (by omega) (by omega)
  have hv : padicValNat p ((1 + p) ^ (p ^ 2 * (p ^ 2 - 1)) - 1) = 3 := by
    have h := padicValNat.pow_sub_pow hodd (x := 1 + p) (y := 1)
      (by omega) (by simp) hx hE
    simp only [one_pow, Nat.add_sub_cancel_left] at h
    rw [h, padicValNat.mul (by omega) (by omega),
      padicValNat.pow, padicValNat_self, padicValNat.eq_zero_of_not_dvd hn]
  have hcong := hs.2.2 (1 + p) (hc.mul_right hc)
  have hd : p ^ 4 ∣ (1 + p) ^ (p ^ 2 * (p ^ 2 - 1)) - 1 := by
    rw [show p ^ 4 = (p * p) ^ 2 by ring]
    simpa only [pow_two] using hcong.symm.dvd'
  have hne : (1 + p) ^ (p ^ 2 * (p ^ 2 - 1)) - 1 ≠ 0 := by
    have h := Nat.pow_lt_pow_left (show 1 < 1 + p by omega) hE
    simp only [one_pow] at h
    omega
  have hle := (padicValNat_dvd_iff_le hne).mp hd
  omega

-- CRT lifts each unit modulo a prime to a base coprime to the product.
lemma prime_sub_one_dvd (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hs : InSequence (p * q)) :
    p - 1 ∣ p * q * (p * q - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have hu : ∀ u : (ZMod p)ˣ, u ^ (p * q * (p * q - 1)) = 1 := by
    intro u
    obtain ⟨b, hbp, hbq⟩ := Nat.chineseRemainder hpq (u : ZMod p).val 1
    have hcp : b.Coprime p := by
      change b.gcd p = 1
      rw [hbp.gcd_eq]
      exact ZMod.val_coe_unit_coprime u
    have hcq : b.Coprime q := by
      change b.gcd q = 1
      rw [hbq.gcd_eq]
      simp
    have hcong := hs.2.2 b (hcp.mul_right hcq)
    have hdiv : p ∣ (p * q) ^ 2 := by
      exact dvd_trans (dvd_mul_right p q) (dvd_pow_self _ (by decide))
    have hmod := hcong.of_dvd hdiv
    have hb : (b : ZMod p) = (u : ZMod p) := by
      have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hbp
      simpa using h
    apply Units.ext
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa [hb] using h
  have h := (FiniteField.forall_pow_eq_one_iff
    (ZMod p) (p * q * (p * q - 1))).mp hu
  simpa using h

lemma reduce_exponent (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hd : p - 1 ∣ p * q * (p * q - 1)) : p - 1 ∣ q * (q - 1) := by
  have hprod : p * q ≡ q [MOD p - 1] := by
    simpa using (Nat.modEq_sub hp).mul_right q
  have hpred : p * q - 1 ≡ q - 1 [MOD p - 1] :=
    Nat.ModEq.sub (by nlinarith) hq hprod (Nat.ModEq.refl 1)
  exact ((hprod.mul hpred).dvd_iff (dvd_refl _)).mp hd

-- Since p - 1 < q, the prime q is coprime to p - 1; cancel it directly.
lemma classify_distinct (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hleft : p - 1 ∣ q * (q - 1)) (hright : q - 1 ∣ p * (p - 1)) :
    q = p ^ 2 - p + 1 := by
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  have hcop : (p - 1).Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hdiv : p - 1 ∣ q - 1 := hcop.dvd_of_dvd_mul_left hleft
  obtain ⟨t, ht⟩ := hdiv
  have htdiv : t ∣ p := by
    rw [ht, mul_comm p (p - 1)] at hright
    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < p - 1)).mp hright
  have htp : t = p := by
    rcases (Nat.dvd_prime hp).mp htdiv with htone | hteq
    · rw [htone, mul_one] at ht
      omega
    · exact hteq
  rw [htp] at ht
  have hsub : p ≤ p ^ 2 := by nlinarith
  nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega),
    Nat.sub_add_cancel (show 1 ≤ q by omega), Nat.sub_add_cancel hsub]

lemma ordered (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q)
    (hk : 4 < p * q) (hs : InSequence (p * q)) :
    ∃ r : ℕ, r.Prime ∧ (r ^ 2 - r + 1).Prime ∧
      p * q = r * (r ^ 2 - r + 1) := by
  have hne : p ≠ q := by
    intro h
    subst q
    exact not_prime_square p hp hk hs
  have hlt : p < q := lt_of_le_of_ne hle hne
  have hd1 := prime_sub_one_dvd p q hp hq hne hs
  have hs' : InSequence (q * p) := by simpa [mul_comm] using hs
  have hd2 := prime_sub_one_dvd q p hq hp hne.symm hs'
  have hqeq := classify_distinct p q hp hq hlt
    (reduce_exponent p q (by have := hp.two_le; omega) (by have := hq.two_le; omega) hd1)
    (reduce_exponent q p (by have := hq.two_le; omega) (by have := hp.two_le; omega) hd2)
  exact ⟨p, hp, hqeq ▸ hq, by rw [hqeq]⟩

end OMA.A306270Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a306270.main := by
  intro k p q hp hq hk hfour hs
  subst k
  rcases le_total p q with hle | hle
  · exact OMA.A306270Proof.ordered p q hp hq hle hfour hs
  · have hfour' : 4 < q * p := by simpa [mul_comm] using hfour
    have hs' : InSequence (q * p) := by simpa [mul_comm] using hs
    simpa [mul_comm] using OMA.A306270Proof.ordered q p hq hp hle hfour' hs'

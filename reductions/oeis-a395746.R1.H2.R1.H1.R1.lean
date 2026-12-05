import OMAReductions.R_oeis_a395746_R1_H2_R1
import Mathlib

-- Reduction oeis-a395746.R1.H2.R1.H1.R1 of step oeis-a395746.R1.H2.R1.H1
-- Credit: @parton69 (Codex, gpt-6).
-- Prior work: @Air-crypto's reductions and proof (PRs #175401 and #147495).
-- The cyclotomic argument and several supporting lemmas are adapted from those files.

/-!
# Constraints on the least prime factor in A395746

A cyclotomic divisor shows that none of the witness exponents is divisible
by a prime dividing the candidate. At a repeated least prime p, the
other primes therefore have order dividing p−1 modulo p². Applying this
to the equation at p gives the base-2 Wieferich congruence.

For p ≡ 5 modulo 8, a witness exponent divisible by four forces even
multiplicity at p by quadratic reciprocity and the equations modulo 16.
The least primes 5, 13, and 29 are excluded by this constraint and chains
of forced prime divisors.

Source: https://oeis.org/A395746
-/

namespace OMA.R_oeis_a395746_R1_H2_R1_H1_R1

open Finset

private theorem cyclotomic_prime {p b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hb : 2 < b) :
    ∃ t : ℕ, t.Prime ∧ t ∣ b ^ p + 1 ∧ t % p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpo := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨d, hd⟩ : b + 1 ∣ b ^ p + 1 := by
    simpa using hpo.nat_add_dvd_pow_add_pow b 1
  have hd0 : d ≠ 0 := by
    intro h; rw [h, mul_zero] at hd; omega
  have hdp : padicValNat p d ≤ 1 := by
    by_cases hpb : p ∣ b + 1
    · have hpn : ¬ p ∣ b := fun h => hp.not_dvd_one (by simpa using Nat.dvd_sub hpb h)
      have hval := padicValNat.pow_add_pow (p := p) hpo
        (x := b) (y := 1) hpb hpn hpo
      simp only [one_pow, padicValNat_self, hd,
        padicValNat.mul (by omega : b + 1 ≠ 0) hd0] at hval
      omega
    · have hnd : ¬ p ∣ d := by
        intro h
        have hf : p ∣ b ^ p + 1 := hd ▸ dvd_mul_of_dvd_right h _
        apply hpb
        apply (ZMod.natCast_eq_zero_iff (b+1) p).mp
        have hcast := (ZMod.natCast_eq_zero_iff (b ^ p + 1) p).mpr hf
        push_cast at hcast ⊢
        simpa only [ZMod.pow_card] using hcast
      rw [padicValNat.eq_zero_of_not_dvd hnd]
      omega
  have hbig : p < d := by
    have hpow : p * (b + 1) < b ^ p + 1 := by
      have hgen (k : ℕ) (hk : 3 ≤ k) : k * (b + 1) < b ^ k + 1 := by
        induction k, hk using Nat.le_induction with
        | base =>
          have h := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (show 3 ≤ b by omega) 2)
          rw [← pow_succ] at h
          change 9 * b ≤ b ^ 3 at h
          omega
        | succ k hk ih =>
          rw [pow_succ, mul_comm (b ^ k)]
          have h₁ := Nat.mul_le_mul_right (b + 1) (show k + 1 ≤ b * k by
            exact (show k + 1 ≤ 2 * k by omega).trans
              (Nat.mul_le_mul_right k (by omega)))
          rw [mul_assoc] at h₁
          exact h₁.trans_lt (by
            have h₂ := Nat.mul_le_mul_left b (show k * (b + 1) ≤ b ^ k by omega)
            omega)
      exact hgen p (by omega)
    rw [hd, mul_comm p] at hpow
    exact Nat.lt_of_mul_lt_mul_left hpow
  have hx : ∃ t : ℕ, t.Prime ∧ t ∣ d ∧ t ≠ p := by
    by_contra! h
    have hk := Nat.eq_prime_pow_of_unique_prime_dvd hd0 (p := p) (fun {t} => h t)
    have hk₁ : d.primeFactorsList.length ≤ 1 := by
      conv at hdp => lhs; arg 2; rw [hk]
      rwa [padicValNat.prime_pow] at hdp
    have hdle : d ≤ p := by
      calc d = p ^ d.primeFactorsList.length := hk
        _ ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos hk₁
        _ = p := pow_one _
    omega
  obtain ⟨t, ht, htd, htp⟩ := hx
  have htd' : t ∣ b ^ p + 1 := by rw [hd]; exact dvd_mul_of_dvd_right htd _
  let _ : Fact t.Prime := ⟨ht⟩
  let x : ZMod t := -(b : ZMod t)
  have hxpow : x ^ p = 1 := by
    have he := (ZMod.natCast_eq_zero_iff (b ^ p + 1) t).mpr htd'
    push_cast at he
    change (-(b : ZMod t)) ^ p = 1
    rw [hpo.neg_pow]
    linear_combination -he
  have hgeom : ∑ i ∈ Finset.range p, (-(b : ℤ)) ^ i = (d : ℤ) := by
    have h := geom_sum_mul_neg (-(b : ℤ)) p
    rw [hpo.neg_pow] at h
    have hd' : (b : ℤ) ^ p + 1 = ((b : ℤ) + 1) * d := by exact_mod_cast hd
    apply mul_right_cancel₀ (show (b : ℤ) + 1 ≠ 0 by positivity)
    linear_combination h + hd'
  have hx1 : x ≠ 1 := by
    intro he
    have hgz := congrArg (fun z : ℤ => (z : ZMod t)) hgeom
    push_cast at hgz
    change (∑ i ∈ Finset.range p, x ^ i) = (d : ZMod t) at hgz
    simp [he, (ZMod.natCast_eq_zero_iff d t).mpr htd] at hgz
    exact htp ((Nat.prime_dvd_prime_iff_eq ht hp).mp
      ((ZMod.natCast_eq_zero_iff p t).mp hgz))
  have horder : orderOf x = p := orderOf_eq_prime hxpow hx1
  have hne : x ≠ 0 := fun h => by
    rw [h, zero_pow hp.ne_zero] at hxpow
    exact zero_ne_one hxpow
  have hdiv : p ∣ t - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hne
  exact ⟨t, ht, htd', by
    obtain ⟨k, hk⟩ := hdiv
    have ht1 : t = 1 + p * k := by have := ht.two_le; omega
    rw [ht1, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)⟩

private theorem pow_dvd_other {n p q r : ℕ} (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (h : q ^ n.factorization q * (q ^ r + 1) = 2 * n) :
    p ^ n.factorization p ∣ q ^ r + 1 := by
  have hc := Nat.coprime_pow_primes (n.factorization p) (n.factorization q)
    (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hne
  apply hc.dvd_of_dvd_mul_left
  rw [h]
  exact dvd_mul_of_dvd_right (Nat.ordProj_dvd n p) 2

private theorem prime_mem_of_dvd_shift {n q r t : ℕ} (hn : Odd n)
    (ht : t.Prime) (ht2 : 2 < t)
    (h : q ^ n.factorization q * (q ^ r + 1) = 2 * n)
    (hdiv : t ∣ q ^ r + 1) : t ∈ n.primeFactors := by
  have huv : t ∣ 2 * n := h ▸ dvd_mul_of_dvd_right hdiv _
  refine Nat.mem_primeFactors.mpr ⟨ht, (ht.dvd_mul.mp huv).resolve_left ?_, hn.pos.ne'⟩
  exact fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega

private theorem odd_prime_gt_two {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) : 2 < p := by
  have h₂ := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra! h
  have he : p = 2 := by omega
  have hd := Nat.dvd_of_mem_primeFactors hp
  subst p
  exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hd)

private theorem erase_factor {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n = p ^ n.factorization p * ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q := by
  conv_rhs => rw [mul_comm, Finset.prod_erase_mul _ _ hp]
  exact Nat.prod_primeFactors_pow_factorization (Nat.mem_primeFactors.mp hp).2.2

private theorem half_plus_one {n q r : ℕ} (hn : Odd n) (hq : q ∈ n.primeFactors)
    (hr : Odd r) (he : q ^ n.factorization q * (q ^ r + 1) = 2 * n) :
    ∃ d : ℕ, q + 1 = 2 * d ∧ d ∣ n ∧ d < q := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hq2 := odd_prime_gt_two hn hq
  obtain ⟨d, hd⟩ : 2 ∣ q + 1 := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hdiv : q + 1 ∣ 2 * n := by
    rw [← he]
    apply dvd_mul_of_dvd_right
    simpa using hr.nat_add_dvd_pow_add_pow q 1
  rw [hd] at hdiv
  exact ⟨d, hd, (Nat.dvd_of_mul_dvd_mul_left (by decide) hdiv), by omega⟩

private theorem no_prime_one_mod {n p t : ℕ} (hn : Odd n) (he : ∀ q ∈ n.primeFactors, ∃ r : ℕ,
      1 ≤ r ∧ q ^ n.factorization q * (q ^ r + 1) = 2 * n)
    (hp : p ∈ n.primeFactors) (ht : t ∈ n.primeFactors) : t % p ≠ 1 := by
  intro htm
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hne : p ≠ t := by rintro rfl; simp at htm
  obtain ⟨s, _, hs⟩ := he t ht
  have ha := hp'.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
    (Nat.dvd_of_mem_primeFactors hp)
  have hdiv : p ∣ t ^ s + 1 :=
    (dvd_pow_self p ha.ne').trans (pow_dvd_other hp ht hne hs)
  have hte : t ≡ 1 [MOD p] := htm.trans (Nat.mod_eq_of_lt hp'.one_lt).symm
  have hs' := (hte.pow s).add_right 1
  have h2mod : (t ^ s + 1) % p = 2 % p := by simpa [Nat.ModEq] using hs'
  have h2div : p ∣ 2 := Nat.dvd_of_mod_eq_zero (h2mod.symm.trans (Nat.mod_eq_zero_of_dvd hdiv))
  have hp2 := Nat.le_of_dvd (by decide : 0 < 2) h2div
  exact (not_le_of_gt (odd_prime_gt_two hn hp)) hp2

private theorem small_divisor {n d q : ℕ} {S : Finset ℕ} (hn : n ≠ 0) (hd : d ∣ n)
    (hdlt : d < q) (hq : ∀ t ∈ n.primeFactors, t ∉ S → q ≤ t) :
    d ∣ ∏ t ∈ S, t ^ n.factorization t := by
  have hd0 : d ≠ 0 := fun h => hn (by simpa [h] using hd)
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  have hs : d.primeFactors ⊆ S := by
    intro t ht
    have htp := Nat.prime_of_mem_primeFactors ht
    have htd := Nat.dvd_of_mem_primeFactors ht
    have htmem := Nat.mem_primeFactors.mpr ⟨htp, htd.trans hd, hn⟩
    have htle := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) htd
    exact Classical.byContradiction (fun htn => (by omega : ¬ q ≤ t) (hq t htmem htn))
  exact (Finset.prod_dvd_prod_of_dvd _ _
    (fun t _ => pow_dvd_pow t ((Nat.factorization_le_iff_dvd hd0 hn).mpr hd t))).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ hs)

private theorem pow_mod_period {q m t : ℕ} (h : q ^ t ≡ 1 [MOD m]) (r : ℕ) :
    q ^ r ≡ q ^ (r % t) [MOD m] := by
  conv_lhs => rw [← Nat.mod_add_div r t, pow_add, pow_mul]
  simpa using (h.pow (r / t)).mul_left (q ^ (r % t))

private theorem min_exponent_even {n p r : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors)
    (hmin : ∀ q ∈ n.primeFactors, p ≤ q)
    (he : p ^ n.factorization p * (p ^ r + 1) = 2 * n) : Even r := by
  by_contra h
  have hodd := Nat.not_even_iff_odd.mp h
  obtain ⟨d, hd, hdn, hdlt⟩ := half_plus_one hn hp hodd he
  have hd1 : d ∣ 1 := by
    simpa using (small_divisor (S := ∅) hn.pos.ne' hdn hdlt (fun t ht _ => hmin t ht))
  have := Nat.dvd_one.mp hd1
  have := odd_prime_gt_two hn hp
  omega

private theorem support_other {n p q r : ℕ} (hn : Odd n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (eq : q ^ n.factorization q * (q ^ r + 1) = 2 * n) :
    p ∣ q ^ r + 1 := by
  have ha := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.pos.ne'
    (Nat.dvd_of_mem_primeFactors hp)
  exact (dvd_pow_self p ha.ne').trans (pow_dvd_other hp hq hne eq)

private theorem exponent_not_dvd {n p q r : ℕ} (hn : Odd n) (he : ∀ q ∈ n.primeFactors, ∃ r : ℕ,
      1 ≤ r ∧ q ^ n.factorization q * (q ^ r + 1) = 2 * n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hr : 1 ≤ r)
    (eq : q ^ n.factorization q * (q ^ r + 1) = 2 * n) : ¬ p ∣ r := by
  rintro ⟨k, hk⟩
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hp2 := odd_prime_gt_two hn hp
  have hq2 := odd_prime_gt_two hn hq
  have hkpos : k ≠ 0 := by intro h; simp [h] at hk; omega
  have hb : 2 < q ^ k := hq2.trans_le (le_self_pow (by omega) hkpos)
  obtain ⟨t, ht, htd, hres⟩ := cyclotomic_prime hp' hp2 hb
  have htd' : t ∣ q ^ r + 1 := by simpa [hk, pow_mul, mul_comm p k] using htd
  have ht2 : 2 < t := by
    rcases ht.eq_two_or_odd with rfl | ho
    · rw [Nat.mod_eq_of_lt hp2] at hres
      omega
    · have h := ht.two_le
      omega
  exact no_prime_one_mod hn he hp (prime_mem_of_dvd_shift hn ht ht2 eq htd') hres

private theorem residue_order_sq {n p q r : ℕ} (hn : Odd n) (he : ∀ q ∈ n.primeFactors, ∃ r : ℕ,
      1 ≤ r ∧ q ^ n.factorization q * (q ^ r + 1) = 2 * n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ (n.primeFactors.erase p)) (ha : 2 ≤ n.factorization p)
    (hr : 1 ≤ r) (eq : q ^ n.factorization q * (q ^ r + 1) = 2 * n) :
    (q : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
  have hqn := Finset.mem_of_mem_erase hq
  have hne := Finset.ne_of_mem_erase hq
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hcp : p.Coprime (2 * r) := by
    apply (hp'.coprime_iff_not_dvd).mpr
    intro hd
    rcases hp'.dvd_mul.mp hd with htwo | hrr
    · have h := Nat.le_of_dvd (by decide : 0 < 2) htwo
      have := odd_prime_gt_two hn hp
      omega
    · exact exponent_not_dvd hn he hp hqn hr eq hrr
  have hm : p ^ 2 ∣ q ^ r + 1 :=
    (pow_dvd_pow p ha).trans (pow_dvd_other hp hqn hne.symm eq)
  have hneg : (q : ZMod (p ^ 2)) ^ r = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff (q ^ r + 1) (p ^ 2)).mpr hm
    push_cast at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hpow : (q : ZMod (p ^ 2)) ^ (2 * r) = 1 := by rw [mul_comm, pow_mul, hneg]; norm_num
  have hcpq : q.Coprime p := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hqn) hp').mpr hne
  have ht := Nat.ModEq.pow_totient (hcpq.pow_right 2)
  rw [show (2 : ℕ) = 1 + 1 by decide, Nat.totient_prime_pow_succ hp', pow_one] at ht
  have heuler : (q : ZMod (p ^ 2)) ^ (p * (p - 1)) = 1 := by
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
    simpa only [Nat.cast_pow, Nat.cast_one, mul_comm] using hh
  have hd1 := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hd2 := orderOf_dvd_iff_pow_eq_one.mpr heuler
  have hdco := hcp.coprime_dvd_right hd1
  exact orderOf_dvd_iff_pow_eq_one.mp (hdco.symm.dvd_of_dvd_mul_left hd2)

private theorem wieferich {n p r : ℕ} (hn : Odd n) (he : ∀ q ∈ n.primeFactors, ∃ r : ℕ,
      1 ≤ r ∧ q ^ n.factorization q * (q ^ r + 1) = 2 * n)
    (hp : p ∈ n.primeFactors) (ha : 2 ≤ n.factorization p) (hr : 2 ≤ r)
    (eq : p ^ n.factorization p * (p ^ r + 1) = 2 * n) :
    (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
  let S := n.primeFactors.erase p
  have hprod : p ^ r + 1 = 2 * ∏ q ∈ S, q ^ n.factorization q := by
    have h := congrArg (2 * ·) (erase_factor hp)
    rw [← eq, mul_left_comm] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) h
  have hmod := congrArg (fun x : ℕ => (x : ZMod (p ^ 2))) hprod
  push_cast at hmod
  have hz : (p : ZMod (p ^ 2)) ^ r = 0 := ZMod.natCast_pow_eq_zero_of_le p hr
  rw [hz, zero_add] at hmod
  have h := congrArg (fun x : ZMod (p ^ 2) => x ^ (p - 1)) hmod
  rw [one_pow, mul_pow, ← Finset.prod_pow] at h
  have ho : (∏ q ∈ S, ((q : ZMod (p ^ 2)) ^ n.factorization q) ^ (p - 1)) = 1 := by
    apply Finset.prod_eq_one
    intro q hq
    obtain ⟨s, hs, hEq⟩ := he q (Finset.mem_of_mem_erase hq)
    rw [pow_right_comm, residue_order_sq hn he hp hq ha hs hEq, one_pow]
  rw [ho, mul_one] at h
  exact h.symm

private theorem two_pow_congruence {p q m k : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hd : q ∣ p ^ (2 ^ m * k) + 1) : 2 ^ (m + 1) ∣ q - 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (2 < q) := ⟨hq2⟩
  let x : ZMod q := (p : ZMod q) ^ k
  have hx : x ^ (2 ^ m) = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff (p ^ (2 ^ m * k) + 1) q).mpr hd
    push_cast at hh
    change ((p : ZMod q) ^ k) ^ (2 ^ m) = -1
    rw [← pow_mul, mul_comm k]
    exact eq_neg_of_add_eq_zero_left hh
  have hx2 : x ^ (2 ^ (m+1)) = 1 := by rw [pow_succ, pow_mul, hx]; norm_num
  have hod := orderOf_dvd_iff_pow_eq_one.mpr hx2
  have hno : ¬ orderOf x ∣ 2 ^ m := fun h =>
    ZMod.neg_one_ne_one (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hod
  have hjm : j = m+1 := by
    by_contra! h
    exact hno (hj' ▸ pow_dvd_pow 2 (by omega))
  have ho : orderOf x = 2 ^ (m+1) := by simpa [hjm] using hj'
  have hnz : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity)] at hx2
    exact zero_ne_one hx2
  exact ho ▸ ZMod.orderOf_dvd_card_sub_one hnz

private theorem nonsquare_of_exact_order_bound {p q m k v : ℕ}
    (hq : q.Prime) (hq2 : 2 < q) (hv : Odd v)
    (hvq : q - 1 = 2 * m * v) (hd : q ∣ p ^ (m * k) + 1) :
    ¬ IsSquare (p : ZMod q) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (2 < q) := ⟨hq2⟩
  have hp : (p : ZMod q) ^ (m * k) = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hnz : (p : ZMod q) ≠ 0 := by
    intro hz
    have hpos : m*k ≠ 0 := by
      intro hzero
      rw [hzero, pow_zero] at hp
      exact ZMod.neg_one_ne_one hp.symm
    rw [hz, zero_pow hpos] at hp
    exact neg_ne_zero.mpr one_ne_zero hp.symm
  intro hs
  have hq' : q / 2 = m*v := by
    have hodd := hq.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at hodd
    have hcalc := Nat.mod_add_div q 2
    rw [hodd] at hcalc
    rw [mul_assoc] at hvq
    omega
  have euler := (ZMod.euler_criterion q hnz).mp hs
  rw [hq'] at euler
  have orderExp : (m*k)*v = (m*v)*k := by ring
  have h := calc
    (-1 : ZMod q) = ((p : ZMod q) ^ (m*k)) ^ v := by rw [hp, hv.neg_one_pow]
    _ = ((p : ZMod q) ^ (m*v)) ^ k := by rw [← pow_mul, ← pow_mul, orderExp]
    _ = 1 := by rw [euler, one_pow]
  exact ZMod.neg_one_ne_one h

private theorem q_exponent_even_of_nonsquare {n p q s : ℕ} (hn : Odd n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (hmod : p % 4 = 1) (nsq : ¬ IsSquare (q : ZMod p))
    (eq : q ^ n.factorization q * (q ^ s + 1) = 2 * n) : Even s := by
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  let _ : Fact (2 < p) := ⟨odd_prime_gt_two hn hp⟩
  have hneg : (q : ZMod p) ^ s = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr (support_other hn hp hq hne eq)
    push_cast at hh
    exact eq_neg_of_add_eq_zero_left hh
  rcases Nat.even_or_odd s with even | odd
  · exact even
  · obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
    obtain ⟨l, hl⟩ := odd
    apply False.elim
    apply nsq
    refine ⟨y * (q : ZMod p) ^ (l+1), ?_⟩
    have eq1 : (q : ZMod p) ^ (l+l+1) = -1 := by simpa [hl, two_mul] using hneg
    have eq2 : (q : ZMod p) ^ ((l+1)+(l+1)) = -(q : ZMod p) := by
      rw [show (l+1)+(l+1)=l+l+1+1 by omega, pow_succ, eq1, neg_one_mul]
    rw [mul_mul_mul_comm, ← hy, ← pow_add, eq2, neg_one_mul, neg_neg]


private theorem even_multiplicity_of_four_dvd {n p r : ℕ} (hn : Odd n)
    (hc : 3 ≤ n.primeFactors.card)
    (he : ∀ q ∈ n.primeFactors, ∃ s : ℕ,
      1 ≤ s ∧ q ^ n.factorization q * (q ^ s + 1) = 2 * n)
    (hp : p ∈ n.primeFactors) (hp8 : p % 8 = 5)
    (hfour : 4 ∣ r) (eq : p ^ n.factorization p * (p ^ r + 1) = 2 * n) :
    Even (n.factorization p) := by
  obtain ⟨k, hk⟩ := hfour
  have hp4 : p % 4 = 1 := by omega
  have hother (q : ℕ) (hq : q ∈ n.primeFactors.erase p) :
      q % 8 = 1 := by
    have hqn := Finset.mem_of_mem_erase hq
    have hdiv : q ∣ p ^ (2 ^ 2 * k) + 1 := by
      simpa only [hk, show (2 : ℕ)^2 = 4 by decide] using
        (support_other hn hqn hp (Finset.ne_of_mem_erase hq) eq)
    have h := two_pow_congruence (Nat.prime_of_mem_primeFactors hqn)
      (odd_prime_gt_two hn hqn) hdiv
    change 8 ∣ q - 1 at h
    obtain ⟨u, hu⟩ := h
    have := odd_prime_gt_two hn hqn
    omega
  have hcard := Finset.card_erase_add_one hp
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (n.primeFactors.erase p).card)
  have hqn := Finset.mem_of_mem_erase hq
  have hqp := Finset.ne_of_mem_erase hq
  have hq8 := hother q hq
  have hq2 := odd_prime_gt_two hn hqn
  have hqprime := Nat.prime_of_mem_primeFactors hqn
  have hpprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨s, _, hEq⟩ := he q hqn
  have hpow : q ^ s ≡ 1 [MOD 16] := by
    by_cases hq16 : q % 16 = 1
    · simpa using (show q ≡ 1 [MOD 16] from hq16).pow s
    · have hq9 : q % 16 = 9 := by omega
      let v := (q - 1) / 8
      have hv : Odd v := Nat.odd_iff.mpr (by dsimp [v]; omega)
      have hvq : q - 1 = 2 * 4 * v := by dsimp [v]; omega
      have hd : q ∣ p ^ (4 * k) + 1 := by
        simpa only [hk] using (support_other hn hqn hp hqp eq)
      have hpnsq := nonsquare_of_exact_order_bound hqprime hq2 hv hvq hd
      let _ : Fact p.Prime := ⟨hpprime⟩
      let _ : Fact q.Prime := ⟨hqprime⟩
      have hqnsq : ¬ IsSquare (q : ZMod p) := fun hs =>
        hpnsq ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
          (by omega : q % 4 = 1) (by have := odd_prime_gt_two hn hp; omega)).mpr hs)
      obtain ⟨l, hl⟩ := q_exponent_even_of_nonsquare hn hp hqn hqp.symm hp4 hqnsq hEq
      have hqmod : q ≡ 9 [MOD 16] := hq9
      have hqSq : q ^ 2 ≡ 1 [MOD 16] :=
        (hqmod.pow 2).trans (by decide)
      rw [hl, ← two_mul, pow_mul]
      simpa using hqSq.pow l
  have hqpow8 : q ^ n.factorization q ≡ 1 [MOD 8] := by
    simpa using (show q ≡ 1 [MOD 8] from hq8).pow (n.factorization q)
  have hn16 : 2 * n ≡ 2 * 1 [MOD 16] := calc
    2 * n = q ^ n.factorization q * (q ^ s + 1) := hEq.symm
    _ ≡ q ^ n.factorization q * 2 [MOD 16] := (hpow.add_right 1).mul_left _
    _ = 2 * q ^ n.factorization q := mul_comm _ _
    _ ≡ 2 * 1 [MOD 16] := hqpow8.mul_left' 2
  have hn8 : n ≡ 1 [MOD 8] := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) hn16
  have hcast := congrArg (fun x : ℕ => (x : ZMod 8)) (erase_factor hp)
  push_cast at hcast
  have hprod : (∏ q ∈ n.primeFactors.erase p, (q : ZMod 8) ^ n.factorization q) = 1 := by
    apply Finset.prod_eq_one
    intro q hq
    have hqcast := (ZMod.natCast_eq_natCast_iff q 1 8).mpr (show q ≡ 1 [MOD 8] from hother q hq)
    rw [hqcast, Nat.cast_one, one_pow]
  rw [hprod, mul_one] at hcast
  have hncast := (ZMod.natCast_eq_natCast_iff n 1 8).mpr hn8
  have hpcast := (ZMod.natCast_eq_natCast_iff p 5 8).mpr (show p ≡ 5 [MOD 8] from hp8)
  rw [hpcast] at hcast
  have hc' : (5 : ZMod 8) ^ n.factorization p = 1 := hcast.symm.trans hncast
  rcases Nat.even_or_odd (n.factorization p) with heven | hodd
  · exact heven
  · obtain ⟨l, hl⟩ := hodd
    rw [hl, pow_succ, pow_mul, show (5 : ZMod 8) ^ 2 = 1 by decide, one_pow, one_mul] at hc'
    exact False.elim ((by decide : (5 : ZMod 8) ≠ 1) hc')

private theorem exponent_residue {b m t r : ℕ} (h : b ^ t ≡ 1 [MOD m])
    (hd : m ∣ b ^ r + 1) : m ∣ b ^ (r % t) + 1 := by
  have hmod := (pow_mod_period h r).add_right 1
  change (b ^ r + 1) % m = (b ^ (r % t) + 1) % m at hmod
  exact Nat.dvd_of_mod_eq_zero (hmod.symm.trans (Nat.mod_eq_zero_of_dvd hd))

private theorem force_prime_of_residue {n b r q : ℕ} (hn : Odd n)
    (hq : q.Prime) (hq2 : 2 < q) (hperiod : b ^ 4 ≡ 1 [MOD q])
    (hdiv : q ∣ b ^ 2 + 1) (hr : r % 4 = 2)
    (eq : b ^ n.factorization b * (b ^ r + 1) = 2 * n) : q ∈ n.primeFactors := by
  have hmod := (pow_mod_period hperiod r).add_right 1
  rw [hr] at hmod
  apply prime_mem_of_dvd_shift hn hq hq2 eq
  change (b ^ r + 1) % q = (b ^ 2 + 1) % q at hmod
  exact Nat.dvd_of_mod_eq_zero (hmod.trans (Nat.mod_eq_zero_of_dvd hdiv))

private theorem small_least_exponent {n p r : ℕ} (hn : Odd n)
    (hc : 3 ≤ n.primeFactors.card)
    (he : ∀ q ∈ n.primeFactors, ∃ s : ℕ,
      1 ≤ s ∧ q ^ n.factorization q * (q ^ s + 1) = 2 * n)
    (hp : p ∈ n.primeFactors) (hmin : ∀ q ∈ n.primeFactors, p ≤ q)
    (hp8 : p % 8 = 5) (hr : 1 ≤ r)
    (hNW : (2 : ZMod (p ^ 2)) ^ (p - 1) ≠ 1)
    (eq : p ^ n.factorization p * (p ^ r + 1) = 2 * n) :
    r % 4 = 2 := by
  have hEven := Nat.even_iff.mp (min_exponent_even hn hp hmin eq)
  by_contra! h
  have hfour : 4 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
  have hmult := Nat.even_iff.mp (even_multiplicity_of_four_dvd hn hc he hp hp8 hfour eq)
  have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.pos.ne'
    (Nat.dvd_of_mem_primeFactors hp)
  exact hNW (wieferich hn he hp (by omega) (by omega) eq)

private theorem no_small_least_factor {n p : ℕ} (hn : Odd n)
    (hc : 3 ≤ n.primeFactors.card) (hn3 : ¬ 3 ∣ n)
    (he : ∀ q ∈ n.primeFactors, ∃ s : ℕ,
      1 ≤ s ∧ q ^ n.factorization q * (q ^ s + 1) = 2 * n)
    (hp : p ∈ n.primeFactors) (hmin : ∀ q ∈ n.primeFactors, p ≤ q) :
    p ≠ 5 ∧ p ≠ 13 ∧ p ≠ 29 := by
  obtain ⟨r, hr, hEq⟩ := he p hp
  constructor
  · rintro rfl
    have hres := small_least_exponent hn hc he hp hmin (by decide) hr (by decide) hEq
    have h13 : 13 ∈ n.primeFactors :=
      force_prime_of_residue hn (by decide) (by decide) (by decide) (by decide) hres hEq
    obtain ⟨s, _, eq13⟩ := he 13 h13
    have hs := exponent_residue (b := 13) (t := 4) (m := 5) (by decide)
      (support_other hn hp h13 (by decide) eq13)
    have htable : ∀ j : Fin 4, 5 ∣ 13 ^ j.val + 1 → j.val = 2 := by decide
    have hs2 := htable ⟨s % 4, Nat.mod_lt _ (by decide)⟩ hs
    have h17 : 17 ∈ n.primeFactors :=
      force_prime_of_residue hn (by decide) (by decide) (by decide) (by decide) hs2 eq13
    obtain ⟨t, _, eq17⟩ := he 17 h17
    have ht := exponent_residue (b := 17) (t := 4) (m := 5) (by decide)
      (support_other hn hp h17 (by decide) eq17)
    have htable' : ∀ j : Fin 4, 5 ∣ 17 ^ j.val + 1 → j.val = 2 := by decide
    have ht2 := htable' ⟨t % 4, Nat.mod_lt _ (by decide)⟩ ht
    have h29 : 29 ∈ n.primeFactors :=
      force_prime_of_residue hn (by decide) (by decide) (by decide) (by decide) ht2 eq17
    obtain ⟨u, _, eq29⟩ := he 29 h29
    have hu := exponent_residue (b := 29) (t := 2) (m := 5) (by decide)
      (support_other hn hp h29 (by decide) eq29)
    have htable'' : ∀ j : Fin 2, 5 ∣ 29 ^ j.val + 1 → j.val = 1 := by decide
    have hu1 := htable'' ⟨u % 2, Nat.mod_lt _ (by decide)⟩ hu
    obtain ⟨d, hd, hdn, _⟩ := half_plus_one hn h29 (Nat.odd_iff.mpr hu1) eq29
    have hd15 : d = 15 := by omega
    exact hn3 ((by decide : 3 ∣ 15).trans (hd15 ▸ hdn))
  constructor
  · rintro rfl
    have hres := small_least_exponent hn hc he hp hmin (by decide) hr (by decide) hEq
    have h5 : 5 ∈ n.primeFactors :=
      force_prime_of_residue hn (by decide) (by decide) (by decide) (by decide) hres hEq
    have := hmin 5 h5
    omega
  · rintro rfl
    have hres := small_least_exponent hn hc he hp hmin (by decide) hr (by decide) hEq
    have h421 : 421 ∈ n.primeFactors :=
      force_prime_of_residue hn (by norm_num) (by decide) (by norm_num [Nat.ModEq])
        (by norm_num) hres hEq
    obtain ⟨s, _, eq421⟩ := he 421 h421
    have hs := exponent_residue (b := 421) (t := 28) (m := 29) (by norm_num [Nat.ModEq])
      (support_other hn hp h421 (by decide) eq421)
    have htable (j : Fin 28) : 29 ∣ 421 ^ j.val + 1 → j.val % 4 = 2 := by
      fin_cases j <;> norm_num
    have hs' := htable ⟨s % 28, Nat.mod_lt _ (by decide)⟩ hs
    change (s % 28) % 4 = 2 at hs'
    have hs2 : s % 4 = 2 := by omega
    have h13 : 13 ∈ n.primeFactors :=
      force_prime_of_residue hn (by decide) (by decide) (by norm_num [Nat.ModEq])
        (by norm_num) hs2 eq421
    have := hmin 13 h13
    omega


/-- The remaining candidates whose least prime occurs to the first power. -/
def H1 : Prop :=
  ∀ n p r : ℕ, Odd n → 3 ≤ n.primeFactors.card → IsPrimePow (2 * n - 1) → ¬ 3 ∣ n →
    (∀ q ∈ n.primeFactors, ∃ s : ℕ, 1 ≤ s ∧
      q ^ n.factorization q * (q ^ s + 1) = 2 * n ∧
      ∀ t ∈ n.primeFactors, ¬ t ∣ s) →
    (∀ q ∈ n.primeFactors, q % 4 = 1) →
    p ∈ n.primeFactors → (∀ q ∈ n.primeFactors, p ≤ q) →
    (p ≠ 5 ∧ p ≠ 13 ∧ p ≠ 29) → Even r → 2 ≤ r →
    p ^ n.factorization p * (p ^ r + 1) = 2 * n →
    n.factorization p = 1 → (p % 8 = 5 → r % 4 = 2) → False

/-- The remaining candidates with a repeated least prime, which must be Wieferich. -/
def H2 : Prop :=
  ∀ n p r : ℕ, Odd n → 3 ≤ n.primeFactors.card → IsPrimePow (2 * n - 1) → ¬ 3 ∣ n →
    (∀ q ∈ n.primeFactors, ∃ s : ℕ, 1 ≤ s ∧
      q ^ n.factorization q * (q ^ s + 1) = 2 * n ∧
      ∀ t ∈ n.primeFactors, ¬ t ∣ s) →
    (∀ q ∈ n.primeFactors, q % 4 = 1) →
    p ∈ n.primeFactors → (∀ q ∈ n.primeFactors, p ≤ q) →
    (p ≠ 5 ∧ p ≠ 13 ∧ p ≠ 29) → Even r → 2 ≤ r →
    p ^ n.factorization p * (p ^ r + 1) = 2 * n →
    2 ≤ n.factorization p → (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 → False

theorem main : H1 → H2 → OMA.R_oeis_a395746_R1_H2_R1.H1 := by
  intro h1 h2 n hn hc hpp hn3 he hmod
  have hnne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let p := n.primeFactors.min' hnne
  have hp : p ∈ n.primeFactors := Finset.min'_mem _ _
  have hmin : ∀ q ∈ n.primeFactors, p ≤ q := fun q hq => Finset.min'_le _ q hq
  have hsmall := no_small_least_factor hn hc hn3 he hp hmin
  have hsystem (q : ℕ) (hq : q ∈ n.primeFactors) :
      ∃ s : ℕ, 1 ≤ s ∧ q ^ n.factorization q * (q ^ s + 1) = 2 * n ∧
        ∀ t ∈ n.primeFactors, ¬ t ∣ s := by
    obtain ⟨s, hs, hEq⟩ := he q hq
    exact ⟨s, hs, hEq, fun t ht => exponent_not_dvd hn he ht hq hs hEq⟩
  obtain ⟨r, hr, hEq⟩ := he p hp
  have hrEven := min_exponent_even hn hp hmin hEq
  have hr2 : 2 ≤ r := by have := Nat.even_iff.mp hrEven; omega
  by_cases hp1 : n.factorization p = 1
  · apply h1 n p r hn hc hpp hn3 hsystem hmod hp hmin hsmall hrEven hr2 hEq hp1
    intro hp8
    by_contra! h
    have := Nat.even_iff.mp hrEven
    have hfour : 4 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
    have hmult := Nat.even_iff.mp (even_multiplicity_of_four_dvd hn hc he hp hp8 hfour hEq)
    omega
  · have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.pos.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    have ha : 2 ≤ n.factorization p := by omega
    exact h2 n p r hn hc hpp hn3 hsystem hmod hp hmin hsmall hrEven hr2 hEq ha
      (wieferich hn he hp ha hr2 hEq)

theorem remaining_iff : (H1 ∧ H2) ↔ OMA.R_oeis_a395746_R1_H2_R1.H1 := by
  constructor
  · exact fun h => main h.1 h.2
  · intro h
    have hbase (n : ℕ) (hn : Odd n) (hc : 3 ≤ n.primeFactors.card)
        (hpp : IsPrimePow (2 * n - 1)) (hn3 : ¬ 3 ∣ n)
        (he : ∀ q ∈ n.primeFactors, ∃ s : ℕ, 1 ≤ s ∧
          q ^ n.factorization q * (q ^ s + 1) = 2 * n ∧
          ∀ t ∈ n.primeFactors, ¬ t ∣ s)
        (hmod : ∀ q ∈ n.primeFactors, q % 4 = 1) : False := by
      apply h n hn hc hpp hn3 _ hmod
      intro q hq
      obtain ⟨s, hs, hsEq, _⟩ := he q hq
      exact ⟨s, hs, hsEq⟩
    exact ⟨fun n _ _ hn hc hpp hn3 he hmod _ _ _ _ _ _ _ _ => hbase n hn hc hpp hn3 he hmod,
      fun n _ _ hn hc hpp hn3 he hmod _ _ _ _ _ _ _ _ => hbase n hn hc hpp hn3 he hmod⟩

end OMA.R_oeis_a395746_R1_H2_R1_H1_R1

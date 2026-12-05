import OMAReductions.R_oeis_a380386_R1
import Mathlib

/-!
Each base has a witness in least-significant-digit order. The displayed prime
certificates check the modular order conditions and the square or cubic
Pocklington bound. The cubic case also excludes the factorization via its
discriminant. Every arithmetic check runs in the Lean kernel.

The witnesses concern existence through base 100. See the unbounded conjecture at
https://oeis.org/A380386.
-/

-- Credit: @Ho2ru

namespace PandigitalPrime

private theorem residual_ge_two {n q r : ℕ} (hn : 2 ≤ n) (hncomp : ¬ n.Prime)
    (hq : q.Prime) (hprod : n = q * r) : 2 ≤ r := by
  by_contra! h
  rcases (show r = 0 ∨ r = 1 by omega) with hz | ho
  · simp [hz] at hprod
    omega
  · apply hncomp
    rw [hprod, ho, mul_one]
    exact hq

private theorem divisor_form {f q : ℕ} (hq : q.Prime) (hdiv : f ∣ q - 1) :
    ∃ a : ℕ, 1 ≤ a ∧ q = a * f + 1 := by
  obtain ⟨a, ha⟩ := hdiv
  have hq2 := hq.two_le
  refine ⟨a, Nat.pos_of_ne_zero ?_, ?_⟩
  · intro h
    simp [h] at ha
    omega
  · rw [mul_comm] at ha
    omega

private theorem two_prime_factors {n f : ℕ} (hn : 2 ≤ n) (hncomp : ¬ n.Prime)
    (hcube : n < f ^ 3)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ n → f ∣ q - 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n = q * r := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨r, hqr⟩ := hqd
  refine ⟨q, r, hq, ?_, hqr⟩
  by_contra hr
  have hr2 := residual_ge_two hn hncomp hq hqr
  obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
  obtain ⟨w, hsw⟩ := hsd
  have hw2 := residual_ge_two hr2 hr hs hsw
  obtain ⟨t, ht, htd⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by omega)
  have hrd : r ∣ n := hqr ▸ dvd_mul_left r q
  have hwd : w ∣ r := hsw ▸ dvd_mul_left w s
  have lower (p : ℕ) (hp : p.Prime) (hpd : p ∣ n) : f ≤ p := by
    obtain ⟨a, ha, hpform⟩ := divisor_form hp (hdiv p hp hpd)
    calc
      f = 1 * f := (one_mul f).symm
      _ ≤ a * f := Nat.mul_le_mul_right f ha
      _ ≤ p := by omega
  have htw : t ≤ w := Nat.le_of_dvd (by omega) htd
  have hqw := lower q hq (Dvd.intro r hqr.symm)
  have hss := lower s hs ((Dvd.intro w hsw.symm).trans hrd)
  have htt := (lower t ht (htd.trans (hwd.trans hrd))).trans htw
  have hge : f ^ 3 ≤ n := by
    rw [hqr, hsw]
    simpa [pow_succ, mul_assoc] using Nat.mul_le_mul hqw (Nat.mul_le_mul hss htt)
  omega

/-- The cubic Pocklington criterion once the prime-divisor congruences have been certified. -/
theorem cubic_prime {n f : ℕ} (hn : 2 ≤ n) (hf : 1 < f) (hcube : n < f ^ 3)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ n → f ∣ q - 1)
    (hdisc : ∀ z : ℤ, z ^ 2 ≠
      (((n - 1) / f % f : ℕ) : ℤ) ^ 2 - 4 * (((n - 1) / f / f : ℕ) : ℤ)) :
    n.Prime := by
  by_contra hncomp
  obtain ⟨q, r, hq, hr, hqr⟩ := two_prime_factors hn hncomp hcube hdiv
  have hqd : q ∣ n := Dvd.intro r hqr.symm
  have hrd : r ∣ n := hqr ▸ dvd_mul_left r q
  obtain ⟨a, ha, hqa⟩ := divisor_form hq (hdiv q hq hqd)
  obtain ⟨b, hb, hrb⟩ := divisor_form hr (hdiv r hr hrd)
  have hexpanded : n = (a * b) * (f * f) + (a + b) * f + 1 := by
    rw [hqr, hqa, hrb]
    ring
  have hablt : a * b < f := by
    by_contra! hab
    have hle := Nat.mul_le_mul_right (f * f) hab
    nlinarith only [hexpanded, hcube, hle, Nat.zero_le ((a + b) * f)]
  have hsumle : a + b ≤ a * b + 1 := by
    have h := Nat.mul_le_mul_left (a - 1) (show 1 ≤ b by omega)
    zify [show 1 ≤ a by omega] at h ⊢
    nlinarith only [h]
  have hsumlt : a + b < f := by
    by_contra! h
    have heq : a * b + 1 = f := by omega
    have hsum : a + b = f := by omega
    rw [hsum] at hexpanded
    have hm := congrArg (fun k : ℕ => k * (f * f)) heq
    nlinarith only [hexpanded, hcube, hm]
  have hquot : (n - 1) / f = a + b + a * b * f := by
    have hpred : n - 1 = (a + b + a * b * f) * f := by
      have hcalc : (a + b + a * b * f) * f = (a * b) * (f * f) + (a + b) * f := by
        ring
      omega
    rw [hpred, Nat.mul_div_cancel _ (show 0 < f by omega)]
  have hmod : (n - 1) / f % f = a + b := by
    rw [hquot, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hsumlt]
  have hdiv' : (n - 1) / f / f = a * b := by
    rw [hquot, Nat.add_mul_div_right _ _ (show 0 < f by omega), Nat.div_eq_of_lt hsumlt]
    simp
  apply hdisc ((a : ℤ) - b)
  rw [hmod, hdiv']
  push_cast
  ring


end PandigitalPrime

namespace PandigitalPrime

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, a, e =>
      if e = 0 then 1 % m
      else
        let r := powModAux m fuel (a * a % m) (e / 2)
        if e % 2 = 0 then r else a * r % m

private theorem powModAux_lt (m : ℕ) (hm : 0 < m) (fuel a e : ℕ) :
    powModAux m fuel a e < m := by
  induction fuel generalizing a e with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel ih =>
    rw [powModAux]
    split
    · exact Nat.mod_lt _ hm
    · split
      · exact ih _ _
      · exact Nat.mod_lt _ hm

private theorem powModAux_modEq (m fuel a e : ℕ) (h : e < 2 ^ fuel) :
    powModAux m fuel a e ≡ a ^ e [MOD m] := by
  induction fuel generalizing a e with
  | zero =>
    have h0 : e = 0 := by simp at h; omega
    simp only [h0, powModAux, pow_zero]
    exact (Nat.mod_modEq _ _)
  | succ fuel ih =>
    rw [powModAux]
    by_cases he : e = 0
    · simpa [he] using (Nat.mod_modEq 1 m)
    rw [if_neg he]
    have hd : e / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    have hpow : powModAux m fuel (a * a % m) (e / 2) ≡ a ^ (2 * (e / 2)) [MOD m] := by
      rw [pow_mul, pow_two]
      exact (ih _ _ hd).trans ((Nat.mod_modEq (a * a) m).pow _)
    have he' := Nat.mod_add_div e 2
    split
    · rename_i hzero
      have hexp : 2 * (e / 2) = e := by omega
      simpa only [hexp] using hpow
    · rename_i hnz
      have hexp : e = 1 + 2 * (e / 2) := by omega
      conv_rhs => rw [hexp, pow_add, pow_one]
      exact (Nat.mod_modEq _ _).trans ((Nat.ModEq.refl a).mul hpow)

private def powMod (a e m : ℕ) : ℕ := powModAux m 1024 a e

private theorem powMod_eq {a e m : ℕ} (hm : 0 < m) (he : e < 2 ^ 1024) :
    powMod a e m = a ^ e % m := by
  have hlt := powModAux_lt m hm 1024 a e
  have hmod := powModAux_modEq m 1024 a e he
  simpa only [powMod, Nat.ModEq, Nat.mod_eq_of_lt hlt] using hmod

private theorem not_square_of_bounds {d : ℤ} {r : ℕ}
    (hlo : (r : ℤ) ^ 2 < d) (hhi : d < ((r : ℤ) + 1) ^ 2) :
    ∀ z : ℤ, z ^ 2 ≠ d := by
  intro z hz
  rw [← sq_abs] at hz
  rcases le_or_gt |z| (r : ℤ) with h | h
  · have hm := mul_le_mul h h (abs_nonneg z) (show 0 ≤ (r : ℤ) by positivity)
    nlinarith only [hlo, hz, hm]
  · have h' : (r : ℤ) + 1 ≤ |z| := by omega
    have hm := mul_le_mul h' h' (by positivity : 0 ≤ (r : ℤ) + 1) (abs_nonneg z)
    nlinarith only [hhi, hz, hm]

private theorem not_square_of_negative {d : ℤ} (hd : d < 0) :
    ∀ z : ℤ, z ^ 2 ≠ d := fun z h => (not_lt_of_ge (sq_nonneg z)) (h ▸ hd)

end PandigitalPrime

namespace PandigitalPrime

/-- Pocklington's order argument for a known factor of `n - 1`. For each
prime dividing `f`, its witness forces the full corresponding prime power
in `n - 1` to divide an element order modulo any prime divisor of `n`.
The reduced residues suffice for the coprimality checks. -/
theorem orderFactor_dvd_sub_one {n f : ℕ} (hn : 2 ≤ n) (hf : f ∣ n - 1)
    (witness : ∀ q ∈ f.primeFactors, ∃ a : ℕ, a ^ (n - 1) % n = 1 ∧
      Nat.gcd (a ^ ((n - 1) / q) % n - 1) n = 1)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) : f ∣ p - 1 := by
  have hn' : n - 1 ≠ 0 := by omega
  have hf' : f ≠ 0 := by
    intro hz
    exact hn' (zero_dvd_iff.mp (hz ▸ hf))
  have hp' : p - 1 ≠ 0 := by
    have := hp.two_le
    omega
  have hfactors := (Nat.factorization_le_iff_dvd hf' hn').mpr hf
  apply (Nat.factorization_le_iff_dvd hf' hp').mp
  intro q
  by_cases hq : q ∈ f.primeFactors
  · have hqdiv : q ∣ n - 1 := (Nat.mem_primeFactors.mp hq).2.1.trans hf
    obtain ⟨a, hpower, hgcd⟩ := witness q hq
    have hpowerMod : a ^ (n - 1) ≡ 1 [MOD n] := by
      simpa only [Nat.ModEq, Nat.one_mod_eq_one.mpr (show n ≠ 1 by omega)] using hpower
    let _ : Fact p.Prime := ⟨hp⟩
    have ha : (a : ZMod p) ^ (n - 1) = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff (a ^ (n - 1)) 1 p).mpr (hpowerMod.of_dvd hpn)
    have ha' : (a : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, zero_pow hn'] at ha
      exact zero_ne_one ha
    have hdivPower : (a : ZMod p) ^ ((n - 1) / q) ≠ 1 := by
      intro heq
      have heqMod : a ^ ((n - 1) / q) ≡ 1 [MOD p] :=
        (ZMod.natCast_eq_natCast_iff (a ^ ((n - 1) / q)) 1 p).mp
          (by simpa only [Nat.cast_pow, Nat.cast_one] using heq)
      have hrem := ((Nat.mod_modEq (a ^ ((n - 1) / q)) n).of_dvd hpn).trans heqMod
      have hcoprime : Nat.Coprime (a ^ ((n - 1) / q) % n - 1) n := hgcd
      exact (hp.coprime_iff_not_dvd.mp (hcoprime.symm.coprime_dvd_left hpn)) hrem.symm.dvd'
    obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one ha
    have horder' : orderOf (a : ZMod p) ≠ 0 := by
      intro hz
      exact hn' (by simpa [hz] using hc)
    have hc' : c ≠ 0 := by
      intro hz
      exact hn' (by simpa [hz] using hc)
    have hqc : ¬ q ∣ c := by
      intro hqc
      apply hdivPower
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [Nat.dvd_div_iff_mul_dvd hqdiv, hc]
      rw [mul_comm q]
      exact Nat.mul_dvd_mul_left _ hqc
    have hfactorEq : (n - 1).factorization q = (orderOf (a : ZMod p)).factorization q := by
      rw [hc, Nat.factorization_mul horder' hc', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hqc, add_zero]
    have horderDiv := ZMod.orderOf_dvd_card_sub_one ha'
    have horderFactors := (Nat.factorization_le_iff_dvd horder' hp').mpr horderDiv
    calc
      f.factorization q ≤ (n - 1).factorization q := hfactors q
      _ = (orderOf (a : ZMod p)).factorization q := hfactorEq
      _ ≤ (p - 1).factorization q := horderFactors q
  · have hzero : f.factorization q = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rw [hzero]
    exact Nat.zero_le _


end PandigitalPrime

namespace PandigitalPrime

private theorem square_prime {n f : ℕ} (hn : 2 ≤ n) (hbound : n < f ^ 2)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ n → f ∣ q - 1) : n.Prime := by
  by_contra hncomp
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨r, hqr⟩ := hqd
  have hr := residual_ge_two hn hncomp hq hqr
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
  have hrn : r ∣ n := hqr ▸ dvd_mul_left r q
  have lower (s : ℕ) (hs : s.Prime) (hsd : s ∣ n) : f ≤ s := by
    obtain ⟨a, ha, h⟩ := divisor_form hs (hdiv s hs hsd)
    rw [h]
    exact (by simpa using Nat.mul_le_mul_right f ha : f ≤ a * f).trans (Nat.le_succ _)
  have hqf := lower q hq (Dvd.intro r hqr.symm)
  have hrf := (lower p hp (hpd.trans hrn)).trans (Nat.le_of_dvd (by omega) hpd)
  exact (not_le_of_gt hbound) (by
    rw [hqr, pow_two]
    exact Nat.mul_le_mul hqf hrf)

private structure OrderFactor where
  prime : ℕ
  exponent : ℕ
  witness : ℕ
  proof : prime.Prime

private def knownFactor (rows : List OrderFactor) : ℕ :=
  (rows.map fun row => row.prime ^ row.exponent).prod

private theorem find_factor {q : ℕ} (hq : q.Prime) (rows : List OrderFactor)
    (hdiv : q ∣ knownFactor rows) : ∃ row ∈ rows, row.prime = q := by
  induction rows with
  | nil =>
    simp only [knownFactor, List.map_nil, List.prod_nil] at hdiv
    exact (hq.ne_one (Nat.dvd_one.mp hdiv)).elim
  | cons row rs ih =>
    change q ∣ row.prime ^ row.exponent * knownFactor rs at hdiv
    rcases hq.dvd_mul.mp hdiv with hfirst | hrest
    · have heq := (Nat.dvd_prime row.proof).mp (hq.dvd_of_dvd_pow hfirst)
      exact ⟨row, List.mem_cons_self, (heq.resolve_left hq.ne_one).symm⟩
    · obtain ⟨r, hr, heq⟩ := ih hrest
      exact ⟨r, List.mem_cons_of_mem _ hr, heq⟩

private def checkOrder (n : ℕ) (row : OrderFactor) : Bool :=
  let residue := powMod row.witness ((n - 1) / row.prime) n
  (powMod residue row.prime n == 1) && ((residue - 1).gcd n == 1)

private theorem checkOrder_sound {n f : ℕ} (rows : List OrderFactor)
    (hn : 2 ≤ n) (hsize : n < 2 ^ 1024) (hprod : knownFactor rows = f)
    (hf : (n - 1) % f = 0) (hchecks : rows.all (checkOrder n) = true) :
    ∀ q : ℕ, q.Prime → q ∣ n → f ∣ q - 1 := by
  intro q hq hqd
  refine orderFactor_dvd_sub_one hn (Nat.dvd_iff_mod_eq_zero.mpr hf) ?_ hq hqd
  intro p hp
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨r, hr, heq⟩ := find_factor hpp rows (hprod.symm ▸ hpd)
  subst p
  have hc := List.all_eq_true.mp hchecks _ hr
  change ((powMod (powMod r.witness ((n - 1) / r.prime) n) r.prime n == 1) &&
    ((powMod r.witness ((n - 1) / r.prime) n - 1).gcd n == 1)) = true at hc
  have hpn := hpd.trans (Nat.dvd_iff_mod_eq_zero.mpr hf)
  have hsmall : n - 1 < 2 ^ 1024 := by omega
  have hdivsmall : (n - 1) / r.prime < 2 ^ 1024 := lt_of_le_of_lt (Nat.div_le_self ..) hsmall
  have hpsmall : r.prime < 2 ^ 1024 :=
    (Nat.le_of_dvd (by omega) hpn).trans_lt hsmall
  simp only [Bool.and_eq_true, beq_iff_eq, powMod_eq (by omega : 0 < n) hpsmall,
    powMod_eq (by omega : 0 < n) hdivsmall] at hc
  refine ⟨r.witness, ?_, hc.2⟩
  simpa only [← Nat.pow_mod, ← pow_mul, Nat.div_mul_cancel hpn] using hc.1

private theorem replay_square {n f : ℕ} (rows : List OrderFactor)
    (hn : 2 ≤ n) (hsize : n < 2 ^ 1024) (hprod : knownFactor rows = f)
    (hf : (n - 1) % f = 0) (hchecks : rows.all (checkOrder n) = true)
    (hbound : n < f ^ 2) : n.Prime :=
  square_prime hn hbound (checkOrder_sound rows hn hsize hprod hf hchecks)

private def discriminant (n f : ℕ) : ℤ :=
  (((n - 1) / f % f : ℕ) : ℤ) ^ 2 - 4 * (((n - 1) / f / f : ℕ) : ℤ)

private theorem replay_cubic {n f r : ℕ} (rows : List OrderFactor)
    (hn : 2 ≤ n) (hsize : n < 2 ^ 1024) (hprod : knownFactor rows = f)
    (hf : (n - 1) % f = 0) (hchecks : rows.all (checkOrder n) = true)
    (hsmall : 1 < f) (hbound : n < f ^ 3)
    (hlo : (r : ℤ) ^ 2 < discriminant n f) (hhi : discriminant n f < ((r : ℤ) + 1) ^ 2) :
    n.Prime :=
  cubic_prime hn hsmall hbound (checkOrder_sound rows hn hsize hprod hf hchecks)
    (not_square_of_bounds hlo hhi)

private theorem replay_cubic_negative {n f : ℕ} (rows : List OrderFactor)
    (hn : 2 ≤ n) (hsize : n < 2 ^ 1024) (hprod : knownFactor rows = f)
    (hf : (n - 1) % f = 0) (hchecks : rows.all (checkOrder n) = true)
    (hsmall : 1 < f) (hbound : n < f ^ 3)
    (hneg : discriminant n f < 0) : n.Prime :=
  cubic_prime hn hsmall hbound (checkOrder_sound rows hn hsize hprod hf hchecks)
    (not_square_of_negative hneg)

end PandigitalPrime

namespace PandigitalPrime

open OMA.S_oeis_a380386

private theorem good_from_digits {n k p : ℕ} (ds : List ℕ) (hbase : 1 < n)
    (hnum : Nat.ofDigits n ds = k) (hsorted : List.insertionSort (· ≤ ·) ds = List.range n)
    (hlast : ds.getLast? ≠ some 0)
    (hquot : (if n % 2 = 0 then k else 2 * k) = (n - 1) * p)
    (hp : p.Prime) : Good n k := by
  have hperm : ds.Perm (List.range n) := hsorted ▸ (List.perm_insertionSort (· ≤ ·) ds).symm
  refine ⟨?_, ?_⟩
  · unfold IsPandigital
    rw [← hnum, Nat.digits_ofDigits n hbase ds]
    · exact hperm
    · intro d hd
      exact List.mem_range.mp (hperm.mem_iff.mp hd)
    · intro hn hzero
      apply hlast
      rw [List.getLast?_eq_getLast_of_ne_nil hn, hzero]
  · by_cases he : Even n
    · have hk : k = (n - 1) * p := by
        simpa only [if_pos (Nat.even_iff.mp he)] using hquot
      simp only [QuotientPrime, if_pos he]
      exact ⟨⟨p, hk⟩, by rwa [hk, Nat.mul_div_cancel_left _ (by omega)]⟩
    · have hk : 2 * k = (n - 1) * p := by
        simpa only [if_neg (fun h => he (Nat.even_iff.mpr h))] using hquot
      simp only [QuotientPrime, if_neg he]
      exact ⟨⟨p, hk⟩, by rwa [hk, Nat.mul_div_cancel_left _ (by omega)]⟩

end PandigitalPrime

namespace PandigitalPrime

open OMA.S_oeis_a380386

private theorem prime_2_small : Nat.Prime 2 := by norm_num
private theorem prime_3_small : Nat.Prime 3 := by norm_num
private theorem prime_5_small : Nat.Prime 5 := by norm_num
private theorem prime_7_small : Nat.Prime 7 := by norm_num
private theorem prime_11_small : Nat.Prime 11 := by norm_num
private theorem prime_13_small : Nat.Prime 13 := by norm_num
private theorem prime_17_small : Nat.Prime 17 := by norm_num
private theorem prime_19_small : Nat.Prime 19 := by norm_num
private theorem prime_23_small : Nat.Prime 23 := by norm_num
private theorem prime_29_small : Nat.Prime 29 := by norm_num
private theorem prime_31_small : Nat.Prime 31 := by norm_num
private theorem prime_37_small : Nat.Prime 37 := by norm_num
private theorem prime_41_small : Nat.Prime 41 := by norm_num
private theorem prime_43_small : Nat.Prime 43 := by norm_num
private theorem prime_53_small : Nat.Prime 53 := by norm_num
private theorem prime_59_small : Nat.Prime 59 := by norm_num
private theorem prime_61_small : Nat.Prime 61 := by norm_num
private theorem prime_67_small : Nat.Prime 67 := by norm_num
private theorem prime_71_small : Nat.Prime 71 := by norm_num
private theorem prime_73_small : Nat.Prime 73 := by norm_num
private theorem prime_79_small : Nat.Prime 79 := by norm_num
private theorem prime_83_small : Nat.Prime 83 := by norm_num
private theorem prime_89_small : Nat.Prime 89 := by norm_num
private theorem prime_97_small : Nat.Prime 97 := by norm_num
private theorem prime_101_small : Nat.Prime 101 := by norm_num
private theorem prime_103_small : Nat.Prime 103 := by norm_num
private theorem prime_107_small : Nat.Prime 107 := by norm_num
private theorem prime_109_small : Nat.Prime 109 := by norm_num
private theorem prime_113_small : Nat.Prime 113 := by norm_num
private theorem prime_127_small : Nat.Prime 127 := by norm_num
private theorem prime_131_small : Nat.Prime 131 := by norm_num
private theorem prime_137_small : Nat.Prime 137 := by norm_num
private theorem prime_139_small : Nat.Prime 139 := by norm_num
private theorem prime_149_small : Nat.Prime 149 := by norm_num
private theorem prime_157_small : Nat.Prime 157 := by norm_num
private theorem prime_163_small : Nat.Prime 163 := by norm_num
private theorem prime_167_small : Nat.Prime 167 := by norm_num
private theorem prime_173_small : Nat.Prime 173 := by norm_num
private theorem prime_181_small : Nat.Prime 181 := by norm_num
private theorem prime_191_small : Nat.Prime 191 := by norm_num
private theorem prime_193_small : Nat.Prime 193 := by norm_num
private theorem prime_197_small : Nat.Prime 197 := by norm_num
private theorem prime_199_small : Nat.Prime 199 := by norm_num
private theorem prime_211_small : Nat.Prime 211 := by norm_num
private theorem prime_223_small : Nat.Prime 223 := by norm_num
private theorem prime_233_small : Nat.Prime 233 := by norm_num
private theorem prime_239_small : Nat.Prime 239 := by norm_num
private theorem prime_241_small : Nat.Prime 241 := by norm_num
private theorem prime_257_small : Nat.Prime 257 := by norm_num
private theorem prime_263_small : Nat.Prime 263 := by norm_num
private theorem prime_269_small : Nat.Prime 269 := by norm_num
private theorem prime_271_small : Nat.Prime 271 := by norm_num
private theorem prime_277_small : Nat.Prime 277 := by norm_num
private theorem prime_281_small : Nat.Prime 281 := by norm_num
private theorem prime_283_small : Nat.Prime 283 := by norm_num
private theorem prime_293_small : Nat.Prime 293 := by norm_num
private theorem prime_307_small : Nat.Prime 307 := by norm_num
private theorem prime_313_small : Nat.Prime 313 := by norm_num
private theorem prime_317_small : Nat.Prime 317 := by norm_num
private theorem prime_331_small : Nat.Prime 331 := by norm_num
private theorem prime_337_small : Nat.Prime 337 := by norm_num
private theorem prime_347_small : Nat.Prime 347 := by norm_num
private theorem prime_349_small : Nat.Prime 349 := by norm_num
private theorem prime_353_small : Nat.Prime 353 := by norm_num
private theorem prime_367_small : Nat.Prime 367 := by norm_num
private theorem prime_373_small : Nat.Prime 373 := by norm_num
private theorem prime_379_small : Nat.Prime 379 := by norm_num
private theorem prime_383_small : Nat.Prime 383 := by norm_num
private theorem prime_389_small : Nat.Prime 389 := by norm_num
private theorem prime_397_small : Nat.Prime 397 := by norm_num
private theorem prime_401_small : Nat.Prime 401 := by norm_num
private theorem prime_409_small : Nat.Prime 409 := by norm_num
private theorem prime_421_small : Nat.Prime 421 := by norm_num
private theorem prime_433_small : Nat.Prime 433 := by norm_num
private theorem prime_439_small : Nat.Prime 439 := by norm_num
private theorem prime_449_small : Nat.Prime 449 := by norm_num
private theorem prime_457_small : Nat.Prime 457 := by norm_num
private theorem prime_463_small : Nat.Prime 463 := by norm_num
private theorem prime_467_small : Nat.Prime 467 := by norm_num
private theorem prime_491_small : Nat.Prime 491 := by norm_num
private theorem prime_523_small : Nat.Prime 523 := by norm_num
private theorem prime_541_small : Nat.Prime 541 := by norm_num
private theorem prime_547_small : Nat.Prime 547 := by norm_num
private theorem prime_557_small : Nat.Prime 557 := by norm_num
private theorem prime_563_small : Nat.Prime 563 := by norm_num
private theorem prime_569_small : Nat.Prime 569 := by norm_num
private theorem prime_571_small : Nat.Prime 571 := by norm_num
private theorem prime_577_small : Nat.Prime 577 := by norm_num
private theorem prime_587_small : Nat.Prime 587 := by norm_num
private theorem prime_593_small : Nat.Prime 593 := by norm_num
private theorem prime_599_small : Nat.Prime 599 := by norm_num
private theorem prime_601_small : Nat.Prime 601 := by norm_num
private theorem prime_631_small : Nat.Prime 631 := by norm_num
private theorem prime_641_small : Nat.Prime 641 := by norm_num
private theorem prime_653_small : Nat.Prime 653 := by norm_num
private theorem prime_659_small : Nat.Prime 659 := by norm_num
private theorem prime_661_small : Nat.Prime 661 := by norm_num
private theorem prime_673_small : Nat.Prime 673 := by norm_num
private theorem prime_701_small : Nat.Prime 701 := by norm_num
private theorem prime_709_small : Nat.Prime 709 := by norm_num
private theorem prime_751_small : Nat.Prime 751 := by norm_num
private theorem prime_757_small : Nat.Prime 757 := by norm_num
private theorem prime_761_small : Nat.Prime 761 := by norm_num
private theorem prime_769_small : Nat.Prime 769 := by norm_num
private theorem prime_773_small : Nat.Prime 773 := by norm_num
private theorem prime_821_small : Nat.Prime 821 := by norm_num
private theorem prime_827_small : Nat.Prime 827 := by norm_num
private theorem prime_829_small : Nat.Prime 829 := by norm_num
private theorem prime_839_small : Nat.Prime 839 := by norm_num
private theorem prime_853_small : Nat.Prime 853 := by norm_num
private theorem prime_859_small : Nat.Prime 859 := by norm_num
private theorem prime_881_small : Nat.Prime 881 := by norm_num
private theorem prime_883_small : Nat.Prime 883 := by norm_num
private theorem prime_937_small : Nat.Prime 937 := by norm_num
private theorem prime_941_small : Nat.Prime 941 := by norm_num
private theorem prime_967_small : Nat.Prime 967 := by norm_num
private theorem prime_971_small : Nat.Prime 971 := by norm_num
private theorem prime_1009_small : Nat.Prime 1009 := by norm_num
private theorem prime_1021_small : Nat.Prime 1021 := by norm_num
private theorem prime_1031_small : Nat.Prime 1031 := by norm_num
private theorem prime_1033_small : Nat.Prime 1033 := by norm_num
private theorem prime_1039_small : Nat.Prime 1039 := by norm_num
private theorem prime_1069_small : Nat.Prime 1069 := by norm_num
private theorem prime_1087_small : Nat.Prime 1087 := by norm_num
private theorem prime_1129_small : Nat.Prime 1129 := by norm_num
private theorem prime_1153_small : Nat.Prime 1153 := by norm_num
private theorem prime_1201_small : Nat.Prime 1201 := by norm_num
private theorem prime_1279_small : Nat.Prime 1279 := by norm_num
private theorem prime_1289_small : Nat.Prime 1289 := by norm_num
private theorem prime_1291_small : Nat.Prime 1291 := by norm_num
private theorem prime_1301_small : Nat.Prime 1301 := by norm_num
private theorem prime_1303_small : Nat.Prime 1303 := by norm_num
private theorem prime_1409_small : Nat.Prime 1409 := by norm_num
private theorem prime_1429_small : Nat.Prime 1429 := by norm_num
private theorem prime_1483_small : Nat.Prime 1483 := by norm_num
private theorem prime_1523_small : Nat.Prime 1523 := by norm_num
private theorem prime_1531_small : Nat.Prime 1531 := by norm_num
private theorem prime_1549_small : Nat.Prime 1549 := by norm_num
private theorem prime_1559_small : Nat.Prime 1559 := by norm_num
private theorem prime_1567_small : Nat.Prime 1567 := by norm_num
private theorem prime_1597_small : Nat.Prime 1597 := by norm_num
private theorem prime_1601_small : Nat.Prime 1601 := by norm_num
private theorem prime_1621_small : Nat.Prime 1621 := by norm_num
private theorem prime_1637_small : Nat.Prime 1637 := by norm_num
private theorem prime_1657_small : Nat.Prime 1657 := by norm_num
private theorem prime_1669_small : Nat.Prime 1669 := by norm_num
private theorem prime_1693_small : Nat.Prime 1693 := by norm_num
private theorem prime_1747_small : Nat.Prime 1747 := by norm_num
private theorem prime_1861_small : Nat.Prime 1861 := by norm_num
private theorem prime_1867_small : Nat.Prime 1867 := by norm_num
private theorem prime_1889_small : Nat.Prime 1889 := by norm_num
private theorem prime_1901_small : Nat.Prime 1901 := by norm_num
private theorem prime_1907_small : Nat.Prime 1907 := by norm_num
private theorem prime_1951_small : Nat.Prime 1951 := by norm_num
private theorem prime_1979_small : Nat.Prime 1979 := by norm_num
private theorem prime_1987_small : Nat.Prime 1987 := by norm_num
private theorem prime_2003_small : Nat.Prime 2003 := by norm_num
private theorem prime_2039_small : Nat.Prime 2039 := by norm_num
private theorem prime_2089_small : Nat.Prime 2089 := by norm_num
private theorem prime_2099_small : Nat.Prime 2099 := by norm_num
private theorem prime_2111_small : Nat.Prime 2111 := by norm_num
private theorem prime_2113_small : Nat.Prime 2113 := by norm_num
private theorem prime_2137_small : Nat.Prime 2137 := by norm_num
private theorem prime_2179_small : Nat.Prime 2179 := by norm_num
private theorem prime_2203_small : Nat.Prime 2203 := by norm_num
private theorem prime_2221_small : Nat.Prime 2221 := by norm_num
private theorem prime_2251_small : Nat.Prime 2251 := by norm_num
private theorem prime_2269_small : Nat.Prime 2269 := by norm_num
private theorem prime_2333_small : Nat.Prime 2333 := by norm_num
private theorem prime_2347_small : Nat.Prime 2347 := by norm_num
private theorem prime_2381_small : Nat.Prime 2381 := by norm_num
private theorem prime_2399_small : Nat.Prime 2399 := by norm_num
private theorem prime_2417_small : Nat.Prime 2417 := by norm_num
private theorem prime_2437_small : Nat.Prime 2437 := by norm_num
private theorem prime_2467_small : Nat.Prime 2467 := by norm_num
private theorem prime_2521_small : Nat.Prime 2521 := by norm_num
private theorem prime_2539_small : Nat.Prime 2539 := by norm_num
private theorem prime_2549_small : Nat.Prime 2549 := by norm_num
private theorem prime_2551_small : Nat.Prime 2551 := by norm_num
private theorem prime_2593_small : Nat.Prime 2593 := by norm_num
private theorem prime_2647_small : Nat.Prime 2647 := by norm_num
private theorem prime_2699_small : Nat.Prime 2699 := by norm_num
private theorem prime_2729_small : Nat.Prime 2729 := by norm_num
private theorem prime_2741_small : Nat.Prime 2741 := by norm_num
private theorem prime_2791_small : Nat.Prime 2791 := by norm_num
private theorem prime_2857_small : Nat.Prime 2857 := by norm_num
private theorem prime_2897_small : Nat.Prime 2897 := by norm_num
private theorem prime_2909_small : Nat.Prime 2909 := by norm_num
private theorem prime_2953_small : Nat.Prime 2953 := by norm_num
private theorem prime_2971_small : Nat.Prime 2971 := by norm_num
private theorem prime_2999_small : Nat.Prime 2999 := by norm_num
private theorem prime_3001_small : Nat.Prime 3001 := by norm_num
private theorem prime_3037_small : Nat.Prime 3037 := by norm_num
private theorem prime_3061_small : Nat.Prime 3061 := by norm_num
private theorem prime_3089_small : Nat.Prime 3089 := by norm_num
private theorem prime_3109_small : Nat.Prime 3109 := by norm_num
private theorem prime_3121_small : Nat.Prime 3121 := by norm_num
private theorem prime_3137_small : Nat.Prime 3137 := by norm_num
private theorem prime_3167_small : Nat.Prime 3167 := by norm_num
private theorem prime_3169_small : Nat.Prime 3169 := by norm_num
private theorem prime_3181_small : Nat.Prime 3181 := by norm_num
private theorem prime_3221_small : Nat.Prime 3221 := by norm_num
private theorem prime_3307_small : Nat.Prime 3307 := by norm_num
private theorem prime_3313_small : Nat.Prime 3313 := by norm_num
private theorem prime_3329_small : Nat.Prime 3329 := by norm_num
private theorem prime_3361_small : Nat.Prime 3361 := by norm_num
private theorem prime_3373_small : Nat.Prime 3373 := by norm_num
private theorem prime_3433_small : Nat.Prime 3433 := by norm_num
private theorem prime_3511_small : Nat.Prime 3511 := by norm_num
private theorem prime_3541_small : Nat.Prime 3541 := by norm_num
private theorem prime_3547_small : Nat.Prime 3547 := by norm_num
private theorem prime_3709_small : Nat.Prime 3709 := by norm_num
private theorem prime_3727_small : Nat.Prime 3727 := by norm_num
private theorem prime_3739_small : Nat.Prime 3739 := by norm_num
private theorem prime_3767_small : Nat.Prime 3767 := by norm_num
private theorem prime_3847_small : Nat.Prime 3847 := by norm_num
private theorem prime_3851_small : Nat.Prime 3851 := by norm_num
private theorem prime_3907_small : Nat.Prime 3907 := by norm_num
private theorem prime_4027_small : Nat.Prime 4027 := by norm_num
private theorem prime_4111_small : Nat.Prime 4111 := by norm_num
private theorem prime_4159_small : Nat.Prime 4159 := by norm_num
private theorem prime_4481_small : Nat.Prime 4481 := by norm_num
private theorem prime_4547_small : Nat.Prime 4547 := by norm_num
private theorem prime_4621_small : Nat.Prime 4621 := by norm_num
private theorem prime_4637_small : Nat.Prime 4637 := by norm_num
private theorem prime_4657_small : Nat.Prime 4657 := by norm_num
private theorem prime_4679_small : Nat.Prime 4679 := by norm_num
private theorem prime_4789_small : Nat.Prime 4789 := by norm_num
private theorem prime_4793_small : Nat.Prime 4793 := by norm_num
private theorem prime_4801_small : Nat.Prime 4801 := by norm_num
private theorem prime_4817_small : Nat.Prime 4817 := by norm_num
private theorem prime_5077_small : Nat.Prime 5077 := by norm_num
private theorem prime_5107_small : Nat.Prime 5107 := by norm_num
private theorem prime_5113_small : Nat.Prime 5113 := by norm_num
private theorem prime_5501_small : Nat.Prime 5501 := by norm_num
private theorem prime_5701_small : Nat.Prime 5701 := by norm_num
private theorem prime_5881_small : Nat.Prime 5881 := by norm_num
private theorem prime_5953_small : Nat.Prime 5953 := by norm_num
private theorem prime_6007_small : Nat.Prime 6007 := by norm_num
private theorem prime_6113_small : Nat.Prime 6113 := by norm_num
private theorem prime_6133_small : Nat.Prime 6133 := by norm_num
private theorem prime_6163_small : Nat.Prime 6163 := by norm_num
private theorem prime_6301_small : Nat.Prime 6301 := by norm_num
private theorem prime_6337_small : Nat.Prime 6337 := by norm_num
private theorem prime_6421_small : Nat.Prime 6421 := by norm_num
private theorem prime_6553_small : Nat.Prime 6553 := by norm_num
private theorem prime_6571_small : Nat.Prime 6571 := by norm_num
private theorem prime_6793_small : Nat.Prime 6793 := by norm_num
private theorem prime_6823_small : Nat.Prime 6823 := by norm_num
private theorem prime_7177_small : Nat.Prime 7177 := by norm_num
private theorem prime_7333_small : Nat.Prime 7333 := by norm_num
private theorem prime_7487_small : Nat.Prime 7487 := by norm_num
private theorem prime_8011_small : Nat.Prime 8011 := by norm_num
private theorem prime_8191_small : Nat.Prime 8191 := by norm_num
private theorem prime_8317_small : Nat.Prime 8317 := by norm_num
private theorem prime_8681_small : Nat.Prime 8681 := by norm_num
private theorem prime_8849_small : Nat.Prime 8849 := by norm_num
private theorem prime_8929_small : Nat.Prime 8929 := by norm_num
private theorem prime_9173_small : Nat.Prime 9173 := by norm_num
private theorem prime_9311_small : Nat.Prime 9311 := by norm_num
private theorem prime_9349_small : Nat.Prime 9349 := by norm_num
private theorem prime_9721_small : Nat.Prime 9721 := by norm_num
private theorem prime_9901_small : Nat.Prime 9901 := by norm_num
private theorem prime_9907_small : Nat.Prime 9907 := by norm_num
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_1 : Nat.Prime 10589 := by
  exact replay_square (f := 2647)
    [
      ⟨2647, 1, 2, prime_2647_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_2 : Nat.Prime 10597 := by
  exact replay_square (f := 883)
    [
      ⟨883, 1, 2, prime_883_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_3 : Nat.Prime 10651 := by
  exact replay_cubic (f := 71) (r := 7)
    [
      ⟨71, 1, 2, prime_71_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_4 : Nat.Prime 10729 := by
  exact replay_square (f := 149)
    [
      ⟨149, 1, 2, prime_149_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_5 : Nat.Prime 10753 := by
  exact replay_square (f := 512)
    [
      ⟨2, 9, 5, prime_2_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_6 : Nat.Prime 11833 := by
  exact replay_cubic_negative (f := 29)
    [
      ⟨29, 1, 2, prime_29_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_7 : Nat.Prime 12289 := by
  exact replay_square (f := 4096)
    [
      ⟨2, 12, 11, prime_2_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_8 : Nat.Prime 12671 := by
  exact replay_square (f := 181)
    [
      ⟨181, 1, 2, prime_181_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_9 : Nat.Prime 12781 := by
  exact replay_cubic (f := 71) (r := 37)
    [
      ⟨71, 1, 2, prime_71_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_10 : Nat.Prime 12821 := by
  exact replay_square (f := 641)
    [
      ⟨641, 1, 2, prime_641_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_11 : Nat.Prime 13171 := by
  exact replay_square (f := 439)
    [
      ⟨439, 1, 2, prime_439_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_12 : Nat.Prime 13513 := by
  exact replay_square (f := 563)
    [
      ⟨563, 1, 2, prime_563_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_13 : Nat.Prime 13649 := by
  exact replay_square (f := 853)
    [
      ⟨853, 1, 2, prime_853_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_14 : Nat.Prime 14051 := by
  exact replay_square (f := 281)
    [
      ⟨281, 1, 2, prime_281_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_15 : Nat.Prime 14939 := by
  exact replay_cubic (f := 97) (r := 56)
    [
      ⟨97, 1, 2, prime_97_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_16 : Nat.Prime 15121 := by
  exact replay_cubic (f := 27) (r := 17)
    [
      ⟨3, 3, 2, prime_3_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_17 : Nat.Prime 15193 := by
  exact replay_square (f := 211)
    [
      ⟨211, 1, 2, prime_211_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_18 : Nat.Prime 15737 := by
  exact replay_square (f := 281)
    [
      ⟨281, 1, 2, prime_281_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_19 : Nat.Prime 16447 := by
  exact replay_square (f := 2741)
    [
      ⟨2741, 1, 2, prime_2741_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_20 : Nat.Prime 17191 := by
  exact replay_square (f := 191)
    [
      ⟨191, 1, 2, prime_191_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_21 : Nat.Prime 17291 := by
  exact replay_square (f := 247)
    [
      ⟨13, 1, 2, prime_13_small⟩,
      ⟨19, 1, 2, prime_19_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_22 : Nat.Prime 17299 := by
  exact replay_square (f := 961)
    [
      ⟨31, 2, 2, prime_31_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_23 : Nat.Prime 17351 := by
  exact replay_square (f := 347)
    [
      ⟨347, 1, 2, prime_347_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_24 : Nat.Prime 17581 := by
  exact replay_square (f := 293)
    [
      ⟨293, 1, 2, prime_293_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_25 : Nat.Prime 17909 := by
  exact replay_cubic (f := 121) (r := 26)
    [
      ⟨11, 2, 2, prime_11_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_26 : Nat.Prime 18289 := by
  exact replay_cubic (f := 127) (r := 16)
    [
      ⟨127, 1, 2, prime_127_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_27 : Nat.Prime 18671 := by
  exact replay_square (f := 1867)
    [
      ⟨1867, 1, 2, prime_1867_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_28 : Nat.Prime 18749 := by
  exact replay_cubic (f := 109) (r := 62)
    [
      ⟨109, 1, 2, prime_109_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_29 : Nat.Prime 19001 := by
  exact replay_cubic (f := 125) (r := 26)
    [
      ⟨5, 3, 2, prime_5_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_30 : Nat.Prime 19121 := by
  exact replay_square (f := 239)
    [
      ⟨239, 1, 2, prime_239_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_31 : Nat.Prime 19423 := by
  exact replay_cubic (f := 83) (r := 67)
    [
      ⟨83, 1, 2, prime_83_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_32 : Nat.Prime 20641 := by
  exact replay_cubic (f := 43) (r := 2)
    [
      ⟨43, 1, 2, prime_43_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_33 : Nat.Prime 21179 := by
  exact replay_square (f := 10589)
    [
      ⟨10589, 1, 2, prime_1⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_34 : Nat.Prime 21491 := by
  exact replay_square (f := 307)
    [
      ⟨307, 1, 2, prime_307_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_35 : Nat.Prime 21601 := by
  exact replay_cubic_negative (f := 32)
    [
      ⟨2, 5, 7, prime_2_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_36 : Nat.Prime 21841 := by
  exact replay_square (f := 208)
    [
      ⟨2, 4, 11, prime_2_small⟩,
      ⟨13, 1, 2, prime_13_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_37 : Nat.Prime 23747 := by
  exact replay_square (f := 383)
    [
      ⟨383, 1, 2, prime_383_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_38 : Nat.Prime 24767 := by
  exact replay_cubic (f := 61) (r := 39)
    [
      ⟨61, 1, 2, prime_61_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_39 : Nat.Prime 25643 := by
  exact replay_square (f := 12821)
    [
      ⟨12821, 1, 2, prime_10⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_40 : Nat.Prime 26849 := by
  exact replay_square (f := 839)
    [
      ⟨839, 1, 2, prime_839_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_41 : Nat.Prime 27017 := by
  exact replay_square (f := 307)
    [
      ⟨307, 1, 2, prime_307_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_42 : Nat.Prime 28097 := by
  exact replay_square (f := 439)
    [
      ⟨439, 1, 2, prime_439_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_43 : Nat.Prime 28751 := by
  exact replay_square (f := 625)
    [
      ⟨5, 4, 2, prime_5_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_44 : Nat.Prime 29251 := by
  exact replay_cubic (f := 125) (r := 108)
    [
      ⟨5, 3, 2, prime_5_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_45 : Nat.Prime 29989 := by
  exact replay_cubic (f := 49) (r := 22)
    [
      ⟨7, 2, 2, prime_7_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_46 : Nat.Prime 30187 := by
  exact replay_cubic (f := 43) (r := 11)
    [
      ⟨43, 1, 2, prime_43_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_47 : Nat.Prime 30643 := by
  exact replay_square (f := 5107)
    [
      ⟨5107, 1, 2, prime_5107_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_48 : Nat.Prime 32941 := by
  exact replay_cubic (f := 61) (r := 51)
    [
      ⟨61, 1, 2, prime_61_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_49 : Nat.Prime 34141 := by
  exact replay_square (f := 569)
    [
      ⟨569, 1, 2, prime_569_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_50 : Nat.Prime 34327 := by
  exact replay_square (f := 1907)
    [
      ⟨1907, 1, 2, prime_1907_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_51 : Nat.Prime 34583 := by
  exact replay_square (f := 17291)
    [
      ⟨17291, 1, 2, prime_21⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_52 : Nat.Prime 35149 := by
  exact replay_cubic (f := 101) (r := 44)
    [
      ⟨101, 1, 2, prime_101_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_53 : Nat.Prime 36721 := by
  exact replay_square (f := 459)
    [
      ⟨3, 3, 3, prime_3_small⟩,
      ⟨17, 1, 2, prime_17_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_54 : Nat.Prime 37097 := by
  exact replay_square (f := 4637)
    [
      ⟨4637, 1, 2, prime_4637_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_55 : Nat.Prime 37117 := by
  exact replay_square (f := 1031)
    [
      ⟨1031, 1, 2, prime_1031_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_56 : Nat.Prime 38693 := by
  exact replay_square (f := 569)
    [
      ⟨569, 1, 2, prime_569_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_57 : Nat.Prime 38737 := by
  exact replay_square (f := 269)
    [
      ⟨269, 1, 3, prime_269_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_58 : Nat.Prime 40841 := by
  exact replay_square (f := 1021)
    [
      ⟨1021, 1, 2, prime_1021_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_59 : Nat.Prime 41761 := by
  exact replay_square (f := 928)
    [
      ⟨2, 5, 7, prime_2_small⟩,
      ⟨29, 1, 2, prime_29_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_60 : Nat.Prime 44773 := by
  exact replay_cubic (f := 41) (r := 23)
    [
      ⟨41, 1, 2, prime_41_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_61 : Nat.Prime 46337 := by
  exact replay_square (f := 256)
    [
      ⟨2, 8, 3, prime_2_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_62 : Nat.Prime 46441 := by
  exact replay_cubic_negative (f := 43)
    [
      ⟨43, 1, 2, prime_43_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_63 : Nat.Prime 47441 := by
  exact replay_square (f := 593)
    [
      ⟨593, 1, 2, prime_593_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_64 : Nat.Prime 48397 := by
  exact replay_cubic (f := 109) (r := 6)
    [
      ⟨109, 1, 2, prime_109_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_65 : Nat.Prime 48889 := by
  exact replay_cubic (f := 97) (r := 18)
    [
      ⟨97, 1, 2, prime_97_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_66 : Nat.Prime 49877 := by
  exact replay_square (f := 337)
    [
      ⟨337, 1, 2, prime_337_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_67 : Nat.Prime 51217 := by
  exact replay_cubic (f := 97) (r := 42)
    [
      ⟨97, 1, 2, prime_97_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_68 : Nat.Prime 52147 := by
  exact replay_square (f := 2897)
    [
      ⟨2897, 1, 2, prime_2897_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_69 : Nat.Prime 52963 := by
  exact replay_cubic (f := 97) (r := 60)
    [
      ⟨97, 1, 2, prime_97_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_70 : Nat.Prime 55009 := by
  exact replay_cubic (f := 191) (r := 96)
    [
      ⟨191, 1, 2, prime_191_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_71 : Nat.Prime 55117 := by
  exact replay_square (f := 1531)
    [
      ⟨1531, 1, 2, prime_1531_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_72 : Nat.Prime 56737 := by
  exact replay_cubic (f := 197) (r := 90)
    [
      ⟨197, 1, 2, prime_197_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_73 : Nat.Prime 58963 := by
  exact replay_square (f := 317)
    [
      ⟨317, 1, 2, prime_317_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_74 : Nat.Prime 59617 := by
  exact replay_cubic (f := 81) (r := 3)
    [
      ⟨3, 4, 2, prime_3_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_75 : Nat.Prime 61681 := by
  exact replay_square (f := 257)
    [
      ⟨257, 1, 3, prime_257_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_76 : Nat.Prime 64433 := by
  exact replay_square (f := 4027)
    [
      ⟨4027, 1, 2, prime_4027_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_77 : Nat.Prime 65537 := by
  exact replay_square (f := 65536)
    [
      ⟨2, 16, 3, prime_2_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_78 : Nat.Prime 65929 := by
  exact replay_cubic (f := 67) (r := 45)
    [
      ⟨67, 1, 2, prime_67_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_79 : Nat.Prime 67231 := by
  exact replay_cubic (f := 83) (r := 62)
    [
      ⟨83, 1, 2, prime_83_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_80 : Nat.Prime 67777 := by
  exact replay_square (f := 353)
    [
      ⟨353, 1, 2, prime_353_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_81 : Nat.Prime 69857 := by
  exact replay_cubic_negative (f := 59)
    [
      ⟨59, 1, 2, prime_59_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_82 : Nat.Prime 78193 := by
  exact replay_cubic (f := 181) (r := 69)
    [
      ⟨181, 1, 2, prime_181_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_83 : Nat.Prime 79481 := by
  exact replay_square (f := 1987)
    [
      ⟨1987, 1, 2, prime_1987_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_84 : Nat.Prime 83857 := by
  exact replay_square (f := 1747)
    [
      ⟨1747, 1, 2, prime_1747_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_85 : Nat.Prime 86311 := by
  exact replay_cubic (f := 137) (r := 81)
    [
      ⟨137, 1, 2, prime_137_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_86 : Nat.Prime 87881 := by
  exact replay_square (f := 2197)
    [
      ⟨13, 3, 2, prime_13_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_87 : Nat.Prime 90631 := by
  exact replay_cubic (f := 53) (r := 8)
    [
      ⟨53, 1, 2, prime_53_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_88 : Nat.Prime 91961 := by
  exact replay_cubic (f := 121) (r := 33)
    [
      ⟨11, 2, 2, prime_11_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_89 : Nat.Prime 92251 := by
  exact replay_cubic (f := 125) (r := 112)
    [
      ⟨5, 3, 2, prime_5_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_90 : Nat.Prime 93997 := by
  exact replay_square (f := 373)
    [
      ⟨373, 1, 2, prime_373_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_91 : Nat.Prime 100297 := by
  exact replay_cubic (f := 199) (r := 105)
    [
      ⟨199, 1, 2, prime_199_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_92 : Nat.Prime 111593 := by
  exact replay_square (f := 1073)
    [
      ⟨29, 1, 2, prime_29_small⟩,
      ⟨37, 1, 2, prime_37_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_93 : Nat.Prime 112031 := by
  exact replay_square (f := 659)
    [
      ⟨659, 1, 2, prime_659_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_94 : Nat.Prime 114451 := by
  exact replay_cubic (f := 109) (r := 68)
    [
      ⟨109, 1, 2, prime_109_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_95 : Nat.Prime 118757 := by
  exact replay_square (f := 2699)
    [
      ⟨2699, 1, 2, prime_2699_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_96 : Nat.Prime 124301 := by
  exact replay_cubic (f := 113) (r := 82)
    [
      ⟨113, 1, 2, prime_113_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_97 : Nat.Prime 126433 := by
  exact replay_square (f := 439)
    [
      ⟨439, 1, 2, prime_439_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_98 : Nat.Prime 132071 := by
  exact replay_cubic (f := 281) (r := 188)
    [
      ⟨281, 1, 2, prime_281_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_99 : Nat.Prime 135841 := by
  exact replay_cubic (f := 283) (r := 196)
    [
      ⟨283, 1, 2, prime_283_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_100 : Nat.Prime 152381 := by
  exact replay_square (f := 401)
    [
      ⟨401, 1, 2, prime_401_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_101 : Nat.Prime 155537 := by
  exact replay_square (f := 9721)
    [
      ⟨9721, 1, 2, prime_9721_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_102 : Nat.Prime 164471 := by
  exact replay_square (f := 16447)
    [
      ⟨16447, 1, 2, prime_19⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_103 : Nat.Prime 166541 := by
  exact replay_square (f := 757)
    [
      ⟨757, 1, 2, prime_757_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_104 : Nat.Prime 169471 := by
  exact replay_cubic (f := 269) (r := 91)
    [
      ⟨269, 1, 2, prime_269_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_105 : Nat.Prime 169553 := by
  exact replay_square (f := 10597)
    [
      ⟨10597, 1, 2, prime_2⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_106 : Nat.Prime 169639 := by
  exact replay_square (f := 577)
    [
      ⟨577, 1, 2, prime_577_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_107 : Nat.Prime 174061 := by
  exact replay_square (f := 967)
    [
      ⟨967, 1, 2, prime_967_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_108 : Nat.Prime 182773 := by
  exact replay_square (f := 5077)
    [
      ⟨5077, 1, 2, prime_5077_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_109 : Nat.Prime 185641 := by
  exact replay_cubic (f := 221) (r := 176)
    [
      ⟨13, 1, 2, prime_13_small⟩,
      ⟨17, 1, 2, prime_17_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_110 : Nat.Prime 187373 := by
  exact replay_cubic (f := 337) (r := 218)
    [
      ⟨337, 1, 2, prime_337_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_111 : Nat.Prime 189251 := by
  exact replay_square (f := 757)
    [
      ⟨757, 1, 2, prime_757_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_112 : Nat.Prime 189977 := by
  exact replay_square (f := 23747)
    [
      ⟨23747, 1, 2, prime_37⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_113 : Nat.Prime 189997 := by
  exact replay_cubic (f := 223) (r := 182)
    [
      ⟨223, 1, 3, prime_223_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_114 : Nat.Prime 190357 := by
  exact replay_square (f := 547)
    [
      ⟨547, 1, 2, prime_547_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_115 : Nat.Prime 230017 := by
  exact replay_square (f := 599)
    [
      ⟨599, 1, 2, prime_599_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_116 : Nat.Prime 231923 := by
  exact replay_square (f := 1901)
    [
      ⟨1901, 1, 2, prime_1901_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_117 : Nat.Prime 242633 := by
  exact replay_square (f := 2333)
    [
      ⟨2333, 1, 2, prime_2333_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_118 : Nat.Prime 249541 := by
  exact replay_square (f := 4159)
    [
      ⟨4159, 1, 2, prime_4159_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_119 : Nat.Prime 251191 := by
  exact replay_square (f := 2791)
    [
      ⟨2791, 1, 2, prime_2791_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_120 : Nat.Prime 259717 := by
  exact replay_square (f := 941)
    [
      ⟨941, 1, 2, prime_941_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_121 : Nat.Prime 296017 := by
  exact replay_square (f := 881)
    [
      ⟨881, 1, 2, prime_881_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_122 : Nat.Prime 316907 := by
  exact replay_square (f := 821)
    [
      ⟨821, 1, 2, prime_821_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_123 : Nat.Prime 378239 := by
  exact replay_square (f := 27017)
    [
      ⟨27017, 1, 2, prime_41⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_124 : Nat.Prime 381223 := by
  exact replay_square (f := 21179)
    [
      ⟨21179, 1, 2, prime_33⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_125 : Nat.Prime 387169 := by
  exact replay_cubic (f := 109) (r := 62)
    [
      ⟨109, 1, 2, prime_109_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_126 : Nat.Prime 389357 := by
  exact replay_square (f := 8849)
    [
      ⟨8849, 1, 2, prime_8849_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_127 : Nat.Prime 390001 := by
  exact replay_square (f := 625)
    [
      ⟨5, 4, 2, prime_5_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_128 : Nat.Prime 397153 := by
  exact replay_cubic (f := 197) (r := 45)
    [
      ⟨197, 1, 2, prime_197_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_129 : Nat.Prime 411211 := by
  exact replay_square (f := 1523)
    [
      ⟨1523, 1, 2, prime_1523_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_130 : Nat.Prime 423001 := by
  exact replay_cubic_negative (f := 125)
    [
      ⟨5, 3, 2, prime_5_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_131 : Nat.Prime 425641 := by
  exact replay_square (f := 3547)
    [
      ⟨3547, 1, 2, prime_3547_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_132 : Nat.Prime 579281 := by
  exact replay_cubic (f := 557) (r := 482)
    [
      ⟨557, 1, 2, prime_557_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_133 : Nat.Prime 635849 := by
  exact replay_square (f := 79481)
    [
      ⟨79481, 1, 2, prime_83⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_134 : Nat.Prime 644593 := by
  exact replay_square (f := 1033)
    [
      ⟨1033, 1, 2, prime_1033_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_135 : Nat.Prime 758599 := by
  exact replay_square (f := 126433)
    [
      ⟨126433, 1, 2, prime_97⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_136 : Nat.Prime 761429 := by
  exact replay_square (f := 190357)
    [
      ⟨190357, 1, 2, prime_114⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_137 : Nat.Prime 763183 := by
  exact replay_cubic (f := 673) (r := 460)
    [
      ⟨673, 1, 2, prime_673_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_138 : Nat.Prime 797161 := by
  exact replay_square (f := 949)
    [
      ⟨13, 1, 2, prime_13_small⟩,
      ⟨73, 1, 2, prime_73_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_139 : Nat.Prime 877531 := by
  exact replay_square (f := 29251)
    [
      ⟨29251, 1, 2, prime_44⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_140 : Nat.Prime 906767 := by
  exact replay_cubic (f := 271) (r := 93)
    [
      ⟨271, 1, 2, prime_271_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_141 : Nat.Prime 931837 := by
  exact replay_square (f := 4087)
    [
      ⟨61, 1, 2, prime_61_small⟩,
      ⟨67, 1, 2, prime_67_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_142 : Nat.Prime 1003259 := by
  exact replay_square (f := 7487)
    [
      ⟨7487, 1, 2, prime_7487_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_143 : Nat.Prime 1041863 := by
  exact replay_square (f := 30643)
    [
      ⟨30643, 1, 2, prime_47⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_144 : Nat.Prime 1118041 := by
  exact replay_square (f := 1331)
    [
      ⟨11, 3, 2, prime_11_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_145 : Nat.Prime 1128727 := by
  exact replay_cubic (f := 859) (r := 454)
    [
      ⟨859, 1, 2, prime_859_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_146 : Nat.Prime 1157209 := by
  exact replay_square (f := 3709)
    [
      ⟨3709, 1, 2, prime_3709_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_147 : Nat.Prime 1173511 := by
  exact replay_cubic (f := 1003) (r := 166)
    [
      ⟨17, 1, 2, prime_17_small⟩,
      ⟨59, 1, 2, prime_59_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_148 : Nat.Prime 1195121 := by
  exact replay_square (f := 14939)
    [
      ⟨14939, 1, 2, prime_15⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_149 : Nat.Prime 1198151 := by
  exact replay_cubic (f := 773) (r := 2)
    [
      ⟨773, 1, 2, prime_773_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_150 : Nat.Prime 1238411 := by
  exact replay_square (f := 2099)
    [
      ⟨2099, 1, 2, prime_2099_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_151 : Nat.Prime 1321981 := by
  exact replay_square (f := 2003)
    [
      ⟨2003, 1, 2, prime_2003_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_152 : Nat.Prime 1336337 := by
  exact replay_square (f := 83521)
    [
      ⟨17, 4, 2, prime_17_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_153 : Nat.Prime 1358411 := by
  exact replay_square (f := 135841)
    [
      ⟨135841, 1, 2, prime_99⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_154 : Nat.Prime 1366121 := by
  exact replay_square (f := 2009)
    [
      ⟨7, 2, 2, prime_7_small⟩,
      ⟨41, 1, 2, prime_41_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_155 : Nat.Prime 1460117 := by
  exact replay_square (f := 52147)
    [
      ⟨52147, 1, 2, prime_68⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_156 : Nat.Prime 1684387 := by
  exact replay_cubic (f := 181) (r := 73)
    [
      ⟨181, 1, 2, prime_181_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_157 : Nat.Prime 1743463 := by
  exact replay_cubic (f := 137) (r := 120)
    [
      ⟨137, 1, 2, prime_137_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_158 : Nat.Prime 1780003 := by
  exact replay_cubic (f := 277) (r := 54)
    [
      ⟨277, 1, 2, prime_277_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_159 : Nat.Prime 1839763 := by
  exact replay_cubic (f := 571) (r := 366)
    [
      ⟨571, 1, 2, prime_571_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_160 : Nat.Prime 1925393 := by
  exact replay_square (f := 17191)
    [
      ⟨17191, 1, 2, prime_20⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_161 : Nat.Prime 1935881 := by
  exact replay_square (f := 48397)
    [
      ⟨48397, 1, 2, prime_64⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_162 : Nat.Prime 1965277 := by
  exact replay_cubic (f := 587) (r := 412)
    [
      ⟨587, 1, 2, prime_587_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_163 : Nat.Prime 2074981 := by
  exact replay_square (f := 34583)
    [
      ⟨34583, 1, 2, prime_51⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_164 : Nat.Prime 2144269 := by
  exact replay_square (f := 8509)
    [
      ⟨67, 1, 2, prime_67_small⟩,
      ⟨127, 1, 2, prime_127_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_165 : Nat.Prime 2390243 := by
  exact replay_square (f := 1195121)
    [
      ⟨1195121, 1, 2, prime_148⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_166 : Nat.Prime 2625641 := by
  exact replay_cubic (f := 1601) (r := 38)
    [
      ⟨1601, 1, 2, prime_1601_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_167 : Nat.Prime 2861977 := by
  exact replay_square (f := 9173)
    [
      ⟨9173, 1, 2, prime_9173_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_168 : Nat.Prime 2918809 := by
  exact replay_square (f := 13513)
    [
      ⟨13513, 1, 2, prime_12⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_169 : Nat.Prime 2938213 := by
  exact replay_square (f := 4801)
    [
      ⟨4801, 1, 2, prime_4801_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_170 : Nat.Prime 3341101 := by
  exact replay_cubic (f := 1591) (r := 508)
    [
      ⟨37, 1, 2, prime_37_small⟩,
      ⟨43, 1, 2, prime_43_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_171 : Nat.Prime 3500201 := by
  exact replay_cubic (f := 1591) (r := 608)
    [
      ⟨37, 1, 2, prime_37_small⟩,
      ⟨43, 1, 2, prime_43_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_172 : Nat.Prime 3643963 := by
  exact replay_cubic (f := 1637) (r := 588)
    [
      ⟨1637, 1, 2, prime_1637_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_173 : Nat.Prime 3646021 := by
  exact replay_square (f := 8681)
    [
      ⟨8681, 1, 2, prime_8681_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_174 : Nat.Prime 3951127 := by
  exact replay_square (f := 3851)
    [
      ⟨3851, 1, 2, prime_3851_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_175 : Nat.Prime 4160941 := by
  exact replay_square (f := 9907)
    [
      ⟨9907, 1, 2, prime_9907_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_176 : Nat.Prime 4316489 := by
  exact replay_cubic (f := 271) (r := 209)
    [
      ⟨271, 1, 2, prime_271_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_177 : Nat.Prime 4353691 := by
  exact replay_cubic_negative (f := 167)
    [
      ⟨167, 1, 2, prime_167_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_178 : Nat.Prime 4454041 := by
  exact replay_square (f := 37117)
    [
      ⟨37117, 1, 2, prime_55⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_179 : Nat.Prime 4780487 := by
  exact replay_square (f := 2390243)
    [
      ⟨2390243, 1, 2, prime_165⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_180 : Nat.Prime 5157793 := by
  exact replay_square (f := 17909)
    [
      ⟨17909, 1, 2, prime_25⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_181 : Nat.Prime 5278001 := by
  exact replay_square (f := 3625)
    [
      ⟨5, 3, 2, prime_5_small⟩,
      ⟨29, 1, 2, prime_29_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_182 : Nat.Prime 5305987 := by
  exact replay_square (f := 4679)
    [
      ⟨4679, 1, 2, prime_4679_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_183 : Nat.Prime 5306113 := by
  exact replay_cubic (f := 256) (r := 246)
    [
      ⟨2, 8, 5, prime_2_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_184 : Nat.Prime 5308417 := by
  exact replay_square (f := 65536)
    [
      ⟨2, 16, 5, prime_2_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_185 : Nat.Prime 5601863 := by
  exact replay_square (f := 3541)
    [
      ⟨3541, 1, 2, prime_3541_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_186 : Nat.Prime 5823193 := by
  exact replay_square (f := 242633)
    [
      ⟨242633, 1, 2, prime_117⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_187 : Nat.Prime 5882353 := by
  exact replay_square (f := 2989)
    [
      ⟨7, 2, 2, prime_7_small⟩,
      ⟨61, 1, 2, prime_61_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_188 : Nat.Prime 6202687 := by
  exact replay_square (f := 6421)
    [
      ⟨6421, 1, 2, prime_6421_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_189 : Nat.Prime 6580633 := by
  exact replay_square (f := 16129)
    [
      ⟨127, 2, 2, prime_127_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_190 : Nat.Prime 7124839 := by
  exact replay_square (f := 169639)
    [
      ⟨169639, 1, 2, prime_106⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_191 : Nat.Prime 7502483 := by
  exact replay_square (f := 2857)
    [
      ⟨2857, 1, 2, prime_2857_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_192 : Nat.Prime 7603567 := by
  exact replay_cubic (f := 457) (r := 185)
    [
      ⟨457, 1, 2, prime_457_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_193 : Nat.Prime 8108731 := by
  exact replay_cubic (f := 211) (r := 7)
    [
      ⟨211, 1, 2, prime_211_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_194 : Nat.Prime 8194721 := by
  exact replay_square (f := 51217)
    [
      ⟨51217, 1, 2, prime_67⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_195 : Nat.Prime 9114257 := by
  exact replay_square (f := 24767)
    [
      ⟨24767, 1, 2, prime_38⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_196 : Nat.Prime 9147601 := by
  exact replay_square (f := 3267)
    [
      ⟨3, 3, 5, prime_3_small⟩,
      ⟨11, 2, 2, prime_11_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_197 : Nat.Prime 9477053 := by
  exact replay_square (f := 3089)
    [
      ⟨3089, 1, 2, prime_3089_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_198 : Nat.Prime 9579277 := by
  exact replay_square (f := 12671)
    [
      ⟨12671, 1, 2, prime_8⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_199 : Nat.Prime 10724429 := by
  exact replay_square (f := 18749)
    [
      ⟨18749, 1, 2, prime_28⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_200 : Nat.Prime 11361403 := by
  exact replay_cubic (f := 2111) (r := 1159)
    [
      ⟨2111, 1, 2, prime_2111_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_201 : Nat.Prime 12716981 := by
  exact replay_square (f := 635849)
    [
      ⟨635849, 1, 2, prime_133⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_202 : Nat.Prime 12892843 := by
  exact replay_cubic (f := 2549) (r := 2508)
    [
      ⟨2549, 1, 2, prime_2549_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_203 : Nat.Prime 13793071 := by
  exact replay_cubic (f := 2179) (r := 1971)
    [
      ⟨2179, 1, 2, prime_2179_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_204 : Nat.Prime 13830121 := by
  exact replay_cubic (f := 937) (r := 704)
    [
      ⟨937, 1, 2, prime_937_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_205 : Nat.Prime 14668471 := by
  exact replay_cubic (f := 467) (r := 119)
    [
      ⟨467, 1, 2, prime_467_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_206 : Nat.Prime 14703341 := by
  exact replay_square (f := 38693)
    [
      ⟨38693, 1, 2, prime_56⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_207 : Nat.Prime 14820649 := by
  exact replay_square (f := 26849)
    [
      ⟨26849, 1, 2, prime_40⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_208 : Nat.Prime 15018571 := by
  exact replay_cubic (f := 769) (r := 304)
    [
      ⟨769, 1, 2, prime_769_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_209 : Nat.Prime 16007041 := by
  exact replay_cubic (f := 397) (r := 222)
    [
      ⟨397, 1, 2, prime_397_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_210 : Nat.Prime 19440901 := by
  exact replay_square (f := 21601)
    [
      ⟨21601, 1, 2, prime_35⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_211 : Nat.Prime 20158363 := by
  exact replay_cubic (f := 3137) (r := 151)
    [
      ⟨3137, 1, 2, prime_3137_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_212 : Nat.Prime 21020917 := by
  exact replay_square (f := 13171)
    [
      ⟨13171, 1, 2, prime_11⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_213 : Nat.Prime 21523361 := by
  exact replay_square (f := 7913)
    [
      ⟨41, 1, 2, prime_41_small⟩,
      ⟨193, 1, 2, prime_193_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_214 : Nat.Prime 22367593 := by
  exact replay_cubic (f := 1039) (r := 747)
    [
      ⟨1039, 1, 2, prime_1039_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_215 : Nat.Prime 23706763 := by
  exact replay_square (f := 3951127)
    [
      ⟨3951127, 1, 2, prime_174⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_216 : Nat.Prime 23909861 := by
  exact replay_square (f := 91961)
    [
      ⟨91961, 1, 2, prime_88⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_217 : Nat.Prime 26438189 := by
  exact replay_cubic (f := 4793) (r := 722)
    [
      ⟨4793, 1, 2, prime_4793_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_218 : Nat.Prime 26605001 := by
  exact replay_cubic (f := 625) (r := 65)
    [
      ⟨5, 4, 2, prime_5_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_219 : Nat.Prime 27764777 := by
  exact replay_square (f := 14051)
    [
      ⟨14051, 1, 2, prime_14⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_220 : Nat.Prime 29185537 := by
  exact replay_square (f := 19001)
    [
      ⟨19001, 1, 2, prime_29⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_221 : Nat.Prime 29406683 := by
  exact replay_square (f := 14703341)
    [
      ⟨14703341, 1, 2, prime_206⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_222 : Nat.Prime 34497553 := by
  exact replay_cubic (f := 1559) (r := 301)
    [
      ⟨1559, 1, 2, prime_1559_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_223 : Nat.Prime 37642417 := by
  exact replay_square (f := 112031)
    [
      ⟨112031, 1, 2, prime_93⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_224 : Nat.Prime 40454321 := by
  exact replay_square (f := 13667)
    [
      ⟨79, 1, 2, prime_79_small⟩,
      ⟨173, 1, 2, prime_173_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_225 : Nat.Prime 40960001 := by
  exact replay_square (f := 65536)
    [
      ⟨2, 16, 3, prime_2_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_226 : Nat.Prime 42521761 := by
  exact replay_square (f := 15633)
    [
      ⟨3, 4, 2, prime_3_small⟩,
      ⟨193, 1, 2, prime_193_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_227 : Nat.Prime 45299521 := by
  exact replay_square (f := 6848)
    [
      ⟨2, 6, 13, prime_2_small⟩,
      ⟨107, 1, 2, prime_107_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_228 : Nat.Prime 48037081 := by
  exact replay_cubic (f := 4399) (r := 2121)
    [
      ⟨53, 1, 2, prime_53_small⟩,
      ⟨83, 1, 2, prime_83_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_229 : Nat.Prime 51887441 := by
  exact replay_square (f := 58963)
    [
      ⟨58963, 1, 2, prime_73⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_230 : Nat.Prime 52273153 := by
  exact replay_square (f := 8192)
    [
      ⟨2, 13, 5, prime_2_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_231 : Nat.Prime 61016803 := by
  exact replay_square (f := 132071)
    [
      ⟨132071, 1, 2, prime_98⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_232 : Nat.Prime 61282211 := by
  exact replay_cubic (f := 3739) (r := 1433)
    [
      ⟨3739, 1, 2, prime_3739_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_233 : Nat.Prime 63441701 := by
  exact replay_square (f := 90631)
    [
      ⟨90631, 1, 2, prime_87⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_234 : Nat.Prime 65655137 := by
  exact replay_cubic (f := 2113) (r := 1489)
    [
      ⟨2113, 1, 2, prime_2113_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_235 : Nat.Prime 71949307 := by
  exact replay_square (f := 83857)
    [
      ⟨83857, 1, 2, prime_84⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_236 : Nat.Prime 72116287 := by
  exact replay_cubic (f := 439) (r := 79)
    [
      ⟨439, 1, 2, prime_439_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_237 : Nat.Prime 88009573 := by
  exact replay_cubic (f := 3109) (r := 326)
    [
      ⟨3109, 1, 2, prime_3109_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_238 : Nat.Prime 99990001 := by
  exact replay_cubic (f := 625) (r := 608)
    [
      ⟨5, 4, 2, prime_5_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_239 : Nat.Prime 103826101 := by
  exact replay_cubic (f := 1009) (r := 990)
    [
      ⟨1009, 1, 2, prime_1009_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_240 : Nat.Prime 148681369 := by
  exact replay_cubic (f := 827) (r := 323)
    [
      ⟨827, 1, 2, prime_827_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_241 : Nat.Prime 148864489 := by
  exact replay_square (f := 6202687)
    [
      ⟨6202687, 1, 2, prime_188⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_242 : Nat.Prime 151203181 := by
  exact replay_cubic (f := 3329) (r := 2142)
    [
      ⟨3329, 1, 2, prime_3329_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_243 : Nat.Prime 152787077 := by
  exact replay_square (f := 2938213)
    [
      ⟨2938213, 1, 2, prime_169⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_244 : Nat.Prime 204104071 := by
  exact replay_cubic (f := 1429) (r := 1358)
    [
      ⟨1429, 1, 2, prime_1429_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_245 : Nat.Prime 223585979 := by
  exact replay_cubic (f := 1483) (r := 982)
    [
      ⟨1483, 1, 2, prime_1483_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_246 : Nat.Prime 237067631 := by
  exact replay_square (f := 23706763)
    [
      ⟨23706763, 1, 2, prime_215⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_247 : Nat.Prime 278995841 := by
  exact replay_square (f := 25643)
    [
      ⟨25643, 1, 2, prime_39⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_248 : Nat.Prime 284688451 := by
  exact replay_cubic (f := 1409) (r := 562)
    [
      ⟨1409, 1, 2, prime_1409_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_249 : Nat.Prime 287804929 := by
  exact replay_square (f := 187373)
    [
      ⟨187373, 1, 2, prime_110⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_250 : Nat.Prime 288351907 := by
  exact replay_square (f := 906767)
    [
      ⟨906767, 1, 2, prime_140⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_251 : Nat.Prime 303676561 := by
  exact replay_cubic (f := 12781) (r := 10978)
    [
      ⟨12781, 1, 2, prime_9⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_252 : Nat.Prime 327412201 := by
  exact replay_cubic (f := 2857) (r := 319)
    [
      ⟨2857, 1, 2, prime_2857_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_253 : Nat.Prime 399862669 := by
  exact replay_cubic (f := 2999) (r := 1375)
    [
      ⟨2999, 1, 2, prime_2999_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_254 : Nat.Prime 492723817 := by
  exact replay_cubic (f := 2137) (r := 1908)
    [
      ⟨2137, 1, 2, prime_2137_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_255 : Nat.Prime 513203147 := by
  exact replay_square (f := 761429)
    [
      ⟨761429, 1, 2, prime_136⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_256 : Nat.Prime 574995877 := by
  exact replay_cubic (f := 18157) (r := 13510)
    [
      ⟨67, 1, 2, prime_67_small⟩,
      ⟨271, 1, 2, prime_271_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_257 : Nat.Prime 594186727 := by
  exact replay_square (f := 231923)
    [
      ⟨231923, 1, 2, prime_116⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_258 : Nat.Prime 619256119 := by
  exact replay_square (f := 30187)
    [
      ⟨30187, 1, 2, prime_46⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_259 : Nat.Prime 700984481 := by
  exact replay_square (f := 32941)
    [
      ⟨32941, 1, 2, prime_48⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_260 : Nat.Prime 806668273 := by
  exact replay_square (f := 5601863)
    [
      ⟨5601863, 1, 2, prime_185⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_261 : Nat.Prime 877531001 := by
  exact replay_square (f := 877531)
    [
      ⟨877531, 1, 2, prime_139⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_262 : Nat.Prime 1003627171 := by
  exact replay_cubic (f := 3953) (r := 897)
    [
      ⟨59, 1, 2, prime_59_small⟩,
      ⟨67, 1, 2, prime_67_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_263 : Nat.Prime 1080018073 := by
  exact replay_cubic (f := 13649) (r := 10882)
    [
      ⟨13649, 1, 2, prime_13⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_264 : Nat.Prime 1176469537 := by
  exact replay_cubic (f := 4111) (r := 2516)
    [
      ⟨4111, 1, 2, prime_4111_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_265 : Nat.Prime 1429548667 := by
  exact replay_square (f := 154013)
    [
      ⟨233, 1, 2, prime_233_small⟩,
      ⟨661, 1, 2, prime_661_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_266 : Nat.Prime 1755062003 := by
  exact replay_square (f := 877531001)
    [
      ⟨877531001, 1, 2, prime_261⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_267 : Nat.Prime 2219645893 := by
  exact replay_square (f := 96389)
    [
      ⟨113, 1, 2, prime_113_small⟩,
      ⟨853, 1, 2, prime_853_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_268 : Nat.Prime 2659768739 := by
  exact replay_square (f := 1358411)
    [
      ⟨1358411, 1, 2, prime_153⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_269 : Nat.Prime 3155927329 := by
  exact replay_square (f := 644593)
    [
      ⟨644593, 1, 2, prime_134⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_270 : Nat.Prime 3298796957 := by
  exact replay_cubic (f := 1693) (r := 1540)
    [
      ⟨1693, 1, 2, prime_1693_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_271 : Nat.Prime 3396249127 := by
  exact replay_square (f := 87881)
    [
      ⟨87881, 1, 2, prime_86⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_272 : Nat.Prime 3574533119 := by
  exact replay_square (f := 425641)
    [
      ⟨425641, 1, 2, prime_131⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_273 : Nat.Prime 4091341129 := by
  exact replay_cubic (f := 5881) (r := 1729)
    [
      ⟨5881, 1, 2, prime_5881_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_274 : Nat.Prime 4278255361 := by
  exact replay_square (f := 65537)
    [
      ⟨65537, 1, 3, prime_77⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_275 : Nat.Prime 4316958421 := by
  exact replay_square (f := 71949307)
    [
      ⟨71949307, 1, 2, prime_235⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_276 : Nat.Prime 4589567533 := by
  exact replay_square (f := 189997)
    [
      ⟨189997, 1, 2, prime_113⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_277 : Nat.Prime 5515398991 := by
  exact replay_square (f := 61282211)
    [
      ⟨61282211, 1, 2, prime_232⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_278 : Nat.Prime 7332299803 := by
  exact replay_square (f := 1390273)
    [
      ⟨1087, 1, 2, prime_1087_small⟩,
      ⟨1279, 1, 2, prime_1279_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_279 : Nat.Prime 7383900661 := by
  exact replay_square (f := 2861977)
    [
      ⟨2861977, 1, 2, prime_167⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_280 : Nat.Prime 7532124931 := by
  exact replay_cubic (f := 3089) (r := 1147)
    [
      ⟨3089, 1, 2, prime_3089_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_281 : Nat.Prime 8281163311 := by
  exact replay_cubic (f := 37097) (r := 647)
    [
      ⟨37097, 1, 2, prime_54⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_282 : Nat.Prime 10380668653 := by
  exact replay_square (f := 288351907)
    [
      ⟨288351907, 1, 2, prime_250⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_283 : Nat.Prime 12088794187 := by
  exact replay_cubic (f := 78193) (r := 76408)
    [
      ⟨78193, 1, 2, prime_82⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_284 : Nat.Prime 12634453037 := by
  exact replay_square (f := 13793071)
    [
      ⟨13793071, 1, 2, prime_203⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_285 : Nat.Prime 12794050657 := by
  exact replay_square (f := 643823)
    [
      ⟨41, 2, 2, prime_41_small⟩,
      ⟨383, 1, 2, prime_383_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_286 : Nat.Prime 12883048757 := by
  exact replay_cubic (f := 36721) (r := 20346)
    [
      ⟨36721, 1, 2, prime_53⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_287 : Nat.Prime 14363289973 := by
  exact replay_cubic (f := 55009) (r := 41071)
    [
      ⟨55009, 1, 2, prime_70⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_288 : Nat.Prime 17973262759 := by
  exact replay_square (f := 2144269)
    [
      ⟨2144269, 1, 2, prime_164⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_289 : Nat.Prime 19009122241 := by
  exact replay_cubic (f := 49877) (r := 31980)
    [
      ⟨49877, 1, 2, prime_66⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_290 : Nat.Prime 24698067997 := by
  exact replay_cubic (f := 114451) (r := 101344)
    [
      ⟨114451, 1, 2, prime_94⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_291 : Nat.Prime 26938039969 := by
  exact replay_square (f := 4454041)
    [
      ⟨4454041, 1, 2, prime_178⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_292 : Nat.Prime 31401724537 := by
  exact replay_cubic (f := 8137) (r := 2189)
    [
      ⟨79, 1, 2, prime_79_small⟩,
      ⟨103, 1, 2, prime_103_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_293 : Nat.Prime 43301996651 := by
  exact replay_cubic (f := 80525) (r := 54595)
    [
      ⟨5, 2, 2, prime_5_small⟩,
      ⟨3221, 1, 2, prime_3221_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_294 : Nat.Prime 52849551301 := by
  exact replay_square (f := 1935881)
    [
      ⟨1935881, 1, 2, prime_161⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_295 : Nat.Prime 54519912973 := by
  exact replay_square (f := 72116287)
    [
      ⟨72116287, 1, 2, prime_236⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_296 : Nat.Prime 61583579977 := by
  exact replay_cubic (f := 118757) (r := 43539)
    [
      ⟨118757, 1, 2, prime_95⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_297 : Nat.Prime 64233455851 := by
  exact replay_square (f := 6206131)
    [
      ⟨1951, 1, 2, prime_1951_small⟩,
      ⟨3181, 1, 2, prime_3181_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_298 : Nat.Prime 77560776017 := by
  exact replay_square (f := 1157209)
    [
      ⟨1157209, 1, 2, prime_146⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_299 : Nat.Prime 128653413121 := by
  exact replay_cubic (f := 259717) (r := 235642)
    [
      ⟨259717, 1, 2, prime_120⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_300 : Nat.Prime 132277876039 := by
  exact replay_cubic (f := 17299) (r := 401)
    [
      ⟨17299, 1, 2, prime_22⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_301 : Nat.Prime 151333837273 := by
  exact replay_square (f := 389017)
    [
      ⟨73, 3, 2, prime_73_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_302 : Nat.Prime 189290001871 := by
  exact replay_cubic (f := 251191) (r := 251187)
    [
      ⟨251191, 1, 2, prime_119⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_303 : Nat.Prime 225200075257 := by
  exact replay_square (f := 13197379)
    [
      ⟨13, 3, 2, prime_13_small⟩,
      ⟨6007, 1, 2, prime_6007_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_304 : Nat.Prime 269481125189 := by
  exact replay_square (f := 1839763)
    [
      ⟨1839763, 1, 2, prime_159⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_305 : Nat.Prime 291448746019 := by
  exact replay_square (f := 1003259)
    [
      ⟨1003259, 1, 2, prime_142⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_306 : Nat.Prime 347165113597 := by
  exact replay_cubic (f := 70831) (r := 13976)
    [
      ⟨193, 1, 2, prime_193_small⟩,
      ⟨367, 1, 2, prime_367_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_307 : Nat.Prime 388510178491 := by
  exact replay_square (f := 4780487)
    [
      ⟨4780487, 1, 2, prime_179⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_308 : Nat.Prime 398959160491 := by
  exact replay_square (f := 7603567)
    [
      ⟨7603567, 1, 2, prime_192⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_309 : Nat.Prime 428698630543 := by
  exact replay_cubic (f := 45967) (r := 40891)
    [
      ⟨43, 1, 2, prime_43_small⟩,
      ⟨1069, 1, 2, prime_1069_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_310 : Nat.Prime 431358306217 := by
  exact replay_square (f := 17973262759)
    [
      ⟨17973262759, 1, 2, prime_288⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_311 : Nat.Prime 438668366137 := by
  exact replay_cubic (f := 33139) (r := 14762)
    [
      ⟨31, 1, 2, prime_31_small⟩,
      ⟨1069, 1, 2, prime_1069_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_312 : Nat.Prime 487824887233 := by
  exact replay_cubic (f := 28751) (r := 4141)
    [
      ⟨28751, 1, 3, prime_43⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_313 : Nat.Prime 501315600059 := by
  exact replay_square (f := 923393)
    [
      ⟨263, 1, 2, prime_263_small⟩,
      ⟨3511, 1, 2, prime_3511_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_314 : Nat.Prime 502628805631 := by
  exact replay_cubic (f := 8011) (r := 18)
    [
      ⟨8011, 1, 2, prime_8011_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_315 : Nat.Prime 703204309121 := by
  exact replay_cubic (f := 782464) (r := 116240)
    [
      ⟨2, 7, 3, prime_2_small⟩,
      ⟨6113, 1, 2, prime_6113_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_316 : Nat.Prime 708274611917 := by
  exact replay_square (f := 29185537)
    [
      ⟨29185537, 1, 2, prime_220⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_317 : Nat.Prime 792230162699 := by
  exact replay_cubic (f := 164471) (r := 47178)
    [
      ⟨164471, 1, 2, prime_102⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_318 : Nat.Prime 1224042175547 := by
  exact replay_square (f := 34497553)
    [
      ⟨34497553, 1, 2, prime_222⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_319 : Nat.Prime 1257935145769 := by
  exact replay_square (f := 1366121)
    [
      ⟨1366121, 1, 2, prime_154⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_320 : Nat.Prime 1484081330401 := by
  exact replay_cubic (f := 397153) (r := 162422)
    [
      ⟨397153, 1, 2, prime_128⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_321 : Nat.Prime 1598145042961 := by
  exact replay_square (f := 2219645893)
    [
      ⟨2219645893, 1, 2, prime_267⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_322 : Nat.Prime 2531279420881 := by
  exact replay_cubic (f := 67231) (r := 1118)
    [
      ⟨67231, 1, 2, prime_79⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_323 : Nat.Prime 2592514547891 := by
  exact replay_square (f := 5164063)
    [
      ⟨1531, 1, 2, prime_1531_small⟩,
      ⟨3373, 1, 2, prime_3373_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_324 : Nat.Prime 2726203114603 := by
  exact replay_square (f := 4589567533)
    [
      ⟨4589567533, 1, 2, prime_276⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_325 : Nat.Prime 2914487460191 := by
  exact replay_square (f := 291448746019)
    [
      ⟨291448746019, 1, 2, prime_305⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_326 : Nat.Prime 3360764507843 := by
  exact replay_square (f := 12634453037)
    [
      ⟨12634453037, 1, 2, prime_284⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_327 : Nat.Prime 3937230404603 := by
  exact replay_square (f := 619256119)
    [
      ⟨619256119, 1, 2, prime_258⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_328 : Nat.Prime 4328028093013 := by
  exact replay_cubic (f := 1041863) (r := 1028534)
    [
      ⟨1041863, 1, 2, prime_143⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_329 : Nat.Prime 4391645526973 := by
  exact replay_cubic (f := 59617) (r := 37320)
    [
      ⟨59617, 1, 2, prime_74⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_330 : Nat.Prime 4730148643201 := by
  exact replay_square (f := 492723817)
    [
      ⟨492723817, 1, 2, prime_254⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_331 : Nat.Prime 5069420686067 := by
  exact replay_square (f := 513203147)
    [
      ⟨513203147, 1, 2, prime_255⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_332 : Nat.Prime 5474177355769 := by
  exact replay_cubic (f := 166541) (r := 61270)
    [
      ⟨166541, 1, 2, prime_103⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_333 : Nat.Prime 6811553423393 := by
  exact replay_cubic (f := 316907) (r := 261086)
    [
      ⟨316907, 1, 2, prime_122⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_334 : Nat.Prime 7532880563687 := by
  exact replay_square (f := 3396249127)
    [
      ⟨3396249127, 1, 2, prime_271⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_335 : Nat.Prime 11681692691969 := by
  exact replay_square (f := 1755062003)
    [
      ⟨1755062003, 1, 2, prime_266⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_336 : Nat.Prime 11973062652431 := by
  exact replay_square (f := 26438189)
    [
      ⟨26438189, 1, 2, prime_217⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_337 : Nat.Prime 20165801764421 := by
  exact replay_square (f := 77560776017)
    [
      ⟨77560776017, 1, 2, prime_298⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_338 : Nat.Prime 23568984894673 := by
  exact replay_cubic (f := 469273) (r := 12252)
    [
      ⟨7, 2, 2, prime_7_small⟩,
      ⟨61, 1, 2, prime_61_small⟩,
      ⟨157, 1, 2, prime_157_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_339 : Nat.Prime 33232924804801 := by
  exact replay_square (f := 5764801)
    [
      ⟨7, 8, 2, prime_7_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_340 : Nat.Prime 35571508524949 := by
  exact replay_square (f := 269481125189)
    [
      ⟨269481125189, 1, 2, prime_304⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_341 : Nat.Prime 39062493750001 := by
  exact replay_cubic (f := 390625) (r := 390608)
    [
      ⟨5, 8, 2, prime_5_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_342 : Nat.Prime 40913646267161 := by
  exact replay_cubic (f := 2918809) (r := 2342003)
    [
      ⟨2918809, 1, 2, prime_168⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_343 : Nat.Prime 46557071205773 := by
  exact replay_square (f := 148864489)
    [
      ⟨148864489, 1, 2, prime_241⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_344 : Nat.Prime 48893642129509 := by
  exact replay_square (f := 93560591)
    [
      ⟨4817, 1, 2, prime_4817_small⟩,
      ⟨19423, 1, 2, prime_31⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_345 : Nat.Prime 70930159351591 := by
  exact replay_cubic (f := 5823193) (r := 534243)
    [
      ⟨5823193, 1, 2, prime_186⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_346 : Nat.Prime 75118313082913 := by
  exact replay_square (f := 29406683)
    [
      ⟨29406683, 1, 2, prime_221⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_347 : Nat.Prime 188565401138641 := by
  exact replay_cubic (f := 1062631) (r := 1054693)
    [
      ⟨571, 1, 2, prime_571_small⟩,
      ⟨1861, 1, 2, prime_1861_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_348 : Nat.Prime 214819392573451 := by
  exact replay_cubic (f := 1567991) (r := 587732)
    [
      ⟨769, 1, 2, prime_769_small⟩,
      ⟨2039, 1, 2, prime_2039_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_349 : Nat.Prime 217967978938807 := by
  exact replay_square (f := 24239947)
    [
      ⟨3847, 1, 2, prime_3847_small⟩,
      ⟨6301, 1, 2, prime_6301_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_350 : Nat.Prime 230512752775793 := by
  exact replay_cubic (f := 4353691) (r := 702219)
    [
      ⟨4353691, 1, 2, prime_177⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_351 : Nat.Prime 256899187214321 := by
  exact replay_cubic (f := 100297) (r := 100070)
    [
      ⟨100297, 1, 2, prime_91⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_352 : Nat.Prime 314764645700629 := by
  exact replay_square (f := 2914487460191)
    [
      ⟨2914487460191, 1, 2, prime_325⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_353 : Nat.Prime 450393067843421 := by
  exact replay_cubic (f := 1128727) (r := 586828)
    [
      ⟨1128727, 1, 2, prime_145⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_354 : Nat.Prime 497170117203343 := by
  exact replay_square (f := 7532880563687)
    [
      ⟨7532880563687, 1, 2, prime_334⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_355 : Nat.Prime 578377180801087 := by
  exact replay_cubic (f := 8108731) (r := 6457857)
    [
      ⟨8108731, 1, 2, prime_193⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_356 : Nat.Prime 597747428754241 := by
  exact replay_cubic (f := 7502483) (r := 4648449)
    [
      ⟨7502483, 1, 2, prime_191⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_357 : Nat.Prime 631605762582253 := by
  exact replay_square (f := 1224042175547)
    [
      ⟨1224042175547, 1, 2, prime_318⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_358 : Nat.Prime 698747003500519 := by
  exact replay_square (f := 792230162699)
    [
      ⟨792230162699, 1, 2, prime_317⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_359 : Nat.Prime 1251825476547829 := by
  exact replay_square (f := 2659768739)
    [
      ⟨2659768739, 1, 2, prime_268⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_360 : Nat.Prime 1674882874058629 := by
  exact replay_cubic (f := 763183) (r := 450790)
    [
      ⟨763183, 1, 2, prime_137⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_361 : Nat.Prime 2146061676589373 := by
  exact replay_square (f := 278995841)
    [
      ⟨278995841, 1, 2, prime_247⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_362 : Nat.Prime 2613254664274129 := by
  exact replay_square (f := 2592514547891)
    [
      ⟨2592514547891, 1, 2, prime_323⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_363 : Nat.Prime 3245800161914113 := by
  exact replay_square (f := 4316958421)
    [
      ⟨4316958421, 1, 2, prime_275⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_364 : Nat.Prime 4543753614603737 := by
  exact replay_square (f := 3360764507843)
    [
      ⟨3360764507843, 1, 2, prime_326⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_365 : Nat.Prime 5674949876590853 := by
  exact replay_square (f := 431358306217)
    [
      ⟨431358306217, 1, 2, prime_310⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_366 : Nat.Prime 9999999900000001 := by
  exact replay_cubic (f := 390625) (r := 390368)
    [
      ⟨5, 8, 2, prime_5_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_367 : Nat.Prime 13792549970953951 := by
  exact replay_cubic (f := 1565725) (r := 281251)
    [
      ⟨5, 2, 2, prime_5_small⟩,
      ⟨7, 1, 2, prime_7_small⟩,
      ⟨23, 1, 2, prime_23_small⟩,
      ⟨389, 1, 2, prime_389_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_368 : Nat.Prime 14953600092444053 := by
  exact replay_cubic (f := 11361403) (r := 9614138)
    [
      ⟨11361403, 1, 2, prime_200⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_369 : Nat.Prime 15079886164976821 := by
  exact replay_cubic (f := 9477053) (r := 8532088)
    [
      ⟨9477053, 1, 2, prime_197⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_370 : Nat.Prime 16369565454656497 := by
  exact replay_cubic (f := 61016803) (r := 24212419)
    [
      ⟨61016803, 1, 2, prime_231⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_371 : Nat.Prime 32794195186634267 := by
  exact replay_cubic (f := 1464551) (r := 458726)
    [
      ⟨11, 1, 2, prime_11_small⟩,
      ⟨211, 1, 2, prime_211_small⟩,
      ⟨631, 1, 2, prime_631_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_372 : Nat.Prime 33650556823009369 := by
  exact replay_square (f := 10380668653)
    [
      ⟨10380668653, 1, 2, prime_282⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_373 : Nat.Prime 47136393394099381 := by
  exact replay_cubic (f := 1743463) (r := 192518)
    [
      ⟨1743463, 1, 2, prime_157⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_374 : Nat.Prime 128497516527933481 := by
  exact replay_square (f := 46557071205773)
    [
      ⟨46557071205773, 1, 2, prime_343⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_375 : Nat.Prime 172507579403449211 := by
  exact replay_square (f := 7532124931)
    [
      ⟨7532124931, 1, 2, prime_280⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_376 : Nat.Prime 630248674632718751 := by
  exact replay_cubic (f := 47045881) (r := 35438545)
    [
      ⟨19, 6, 2, prime_19_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_377 : Nat.Prime 726973864941728783 := by
  exact replay_cubic (f := 207555679) (r := 181657793)
    [
      ⟨3167, 1, 2, prime_3167_small⟩,
      ⟨65537, 1, 2, prime_77⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_378 : Nat.Prime 1197268485042862079 := by
  exact replay_square (f := 72146833973)
    [
      ⟨189251, 1, 2, prime_111⟩,
      ⟨381223, 1, 2, prime_124⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_379 : Nat.Prime 1803553521644860763 := by
  exact replay_square (f := 16934894747)
    [
      ⟨44773, 1, 2, prime_60⟩,
      ⟨378239, 1, 2, prime_123⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_380 : Nat.Prime 1839583234392114259 := by
  exact replay_square (f := 708274611917)
    [
      ⟨708274611917, 1, 2, prime_316⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_381 : Nat.Prime 4181187209978456663 := by
  exact replay_square (f := 5069420686067)
    [
      ⟨5069420686067, 1, 2, prime_331⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_382 : Nat.Prime 46201749740007590951 := by
  exact replay_cubic (f := 63528953) (r := 39091158)
    [
      ⟨6823, 1, 2, prime_6823_small⟩,
      ⟨9311, 1, 2, prime_9311_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_383 : Nat.Prime 65146074834464892721 := by
  exact replay_cubic (f := 192977581) (r := 65853950)
    [
      ⟨4621, 1, 2, prime_4621_small⟩,
      ⟨41761, 1, 2, prime_59⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_384 : Nat.Prime 216426422597383291561 := by
  exact replay_square (f := 1803553521644860763)
    [
      ⟨1803553521644860763, 1, 2, prime_379⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_385 : Nat.Prime 653752803048777282547 := by
  exact replay_cubic (f := 12883048757) (r := 12096047306)
    [
      ⟨12883048757, 1, 2, prime_286⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_386 : Nat.Prime 1721800359638219406869 := by
  exact replay_cubic (f := 103015327) (r := 93442514)
    [
      ⟨3001, 1, 2, prime_3001_small⟩,
      ⟨34327, 1, 2, prime_50⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_387 : Nat.Prime 1809873235795386729241 := by
  exact replay_cubic (f := 3299634817) (r := 767754097)
    [
      ⟨3541, 1, 2, prime_3541_small⟩,
      ⟨931837, 1, 2, prime_141⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_388 : Nat.Prime 13596996771196629406141 := by
  exact replay_cubic (f := 48182820) (r := 16628026)
    [
      ⟨2, 2, 2, prime_2_small⟩,
      ⟨3, 1, 5, prime_3_small⟩,
      ⟨5, 1, 2, prime_5_small⟩,
      ⟨7, 1, 2, prime_7_small⟩,
      ⟨89, 1, 2, prime_89_small⟩,
      ⟨1289, 1, 2, prime_1289_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_389 : Nat.Prime 50714860157015837694913 := by
  exact replay_cubic (f := 29747623867) (r := 9222786716)
    [
      ⟨13, 6, 2, prime_13_small⟩,
      ⟨6163, 1, 2, prime_6163_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_390 : Nat.Prime 60955261504033468318601 := by
  exact replay_cubic (f := 8079837949) (r := 5630504982)
    [
      ⟨10651, 1, 2, prime_3⟩,
      ⟨758599, 1, 2, prime_135⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_391 : Nat.Prime 110600744313672403540147 := by
  exact replay_cubic (f := 50051641) (r := 28920688)
    [
      ⟨1669, 1, 2, prime_1669_small⟩,
      ⟨29989, 1, 2, prime_45⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_392 : Nat.Prime 143914955231593824825961 := by
  exact replay_cubic (f := 10541831249) (r := 126956584)
    [
      ⟨67777, 1, 2, prime_80⟩,
      ⟨155537, 1, 2, prime_101⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_393 : Nat.Prime 756192586517314789488787 := by
  exact replay_cubic (f := 237067631) (r := 218663606)
    [
      ⟨237067631, 1, 2, prime_246⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_394 : Nat.Prime 1003194641876926805774543 := by
  exact replay_square (f := 1839583234392114259)
    [
      ⟨1839583234392114259, 1, 2, prime_380⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_395 : Nat.Prime 1126223781314339980867121 := by
  exact replay_square (f := 1598145042961)
    [
      ⟨1598145042961, 1, 2, prime_321⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_396 : Nat.Prime 1213939654212866714363539 := by
  exact replay_cubic (f := 108038129) (r := 95256329)
    [
      ⟨709, 1, 2, prime_709_small⟩,
      ⟨152381, 1, 2, prime_100⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_397 : Nat.Prime 144977362200937151889166433 := by
  exact replay_square (f := 14953600092444053)
    [
      ⟨14953600092444053, 1, 2, prime_368⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_398 : Nat.Prime 463309778121312213874407241 := by
  exact replay_cubic (f := 7581764081) (r := 5656898276)
    [
      ⟨40841, 1, 2, prime_58⟩,
      ⟨185641, 1, 2, prime_109⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_399 : Nat.Prime 11463647624290208286409671611 := by
  exact replay_cubic (f := 415293746561) (r := 379293776022)
    [
      ⟨353, 1, 2, prime_353_small⟩,
      ⟨1176469537, 1, 2, prime_264⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_400 : Nat.Prime 27913525668819735815130683617 := by
  exact replay_square (f := 4181187209978456663)
    [
      ⟨4181187209978456663, 1, 2, prime_381⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_401 : Nat.Prime 921984669352791301309404415933 := by
  exact replay_cubic (f := 3937230404603) (r := 154485409815)
    [
      ⟨3937230404603, 1, 2, prime_327⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_402 : Nat.Prime 30422250277711952766385917860951 := by
  exact replay_cubic (f := 290581440373) (r := 268005368884)
    [
      ⟨7, 4, 3, prime_7_small⟩,
      ⟨349, 1, 2, prime_349_small⟩,
      ⟨577, 1, 2, prime_577_small⟩,
      ⟨601, 1, 2, prime_601_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_403 : Nat.Prime 52040292466647262388141225410561 := by
  exact replay_cubic (f := 1099511627776) (r := 1099511621214)
    [
      ⟨2, 40, 7, prime_2_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_404 : Nat.Prime 61425365346268562608764173218561 := by
  exact replay_square (f := 7837433594376961)
    [
      ⟨97, 8, 2, prime_97_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_405 : Nat.Prime 3729518676468375178192088051583817 := by
  exact replay_cubic (f := 2274292001503) (r := 1258453659890)
    [
      ⟨31, 1, 2, prime_31_small⟩,
      ⟨313, 1, 2, prime_313_small⟩,
      ⟨601, 1, 2, prime_601_small⟩,
      ⟨390001, 1, 2, prime_127⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_406 : Nat.Prime 6469595919378453429313276292686783 := by
  exact replay_square (f := 653752803048777282547)
    [
      ⟨653752803048777282547, 1, 2, prime_385⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_407 : Nat.Prime 9509650025438586372881147237860723 := by
  exact replay_square (f := 144977362200937151889166433)
    [
      ⟨144977362200937151889166433, 1, 2, prime_397⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_408 : Nat.Prime 11864834461794868035655496536817033 := by
  exact replay_cubic (f := 631605762582253) (r := 603342131887870)
    [
      ⟨631605762582253, 1, 2, prime_357⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_409 : Nat.Prime 59971660151844038480837495782546213 := by
  exact replay_cubic (f := 99246114928149463) (r := 8795429246648945)
    [
      ⟨27764777, 1, 2, prime_219⟩,
      ⟨3574533119, 1, 2, prime_272⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_410 : Nat.Prime 151781091873369897640449438202247191 := by
  exact replay_cubic (f := 36468393241447) (r := 9978487007225)
    [
      ⟨2539, 1, 2, prime_2539_small⟩,
      ⟨14363289973, 1, 2, prime_287⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_411 : Nat.Prime 15953328527907340608124546484068152187 := by
  exact replay_cubic (f := 38306096309989) (r := 181946399282)
    [
      ⟨6553, 1, 2, prime_6553_small⟩,
      ⟨7333, 1, 2, prime_7333_small⟩,
      ⟨797161, 1, 2, prime_138⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_412 : Nat.Prime 212417351292359465781488867284732977449 := by
  exact replay_cubic (f := 4543753614603737) (r := 2373263853398077)
    [
      ⟨4543753614603737, 1, 2, prime_364⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_413 : Nat.Prime 159078753859566839283947917551263710781341 := by
  exact replay_cubic (f := 50605141611530521) (r := 11220047517138243)
    [
      ⟨88009573, 1, 2, prime_237⟩,
      ⟨574995877, 1, 2, prime_256⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_414 : Nat.Prime 3667656857020596460458672672309322170525613 := by
  exact replay_cubic (f := 224582672237149) (r := 201916964824634)
    [
      ⟨2137, 1, 2, prime_2137_small⟩,
      ⟨93997, 1, 2, prime_90⟩,
      ⟨1118041, 1, 2, prime_144⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_415 : Nat.Prime 423746628825757810583848581127700861565685607 := by
  exact replay_cubic (f := 13792549970953951) (r := 11952860001568313)
    [
      ⟨13792549970953951, 1, 2, prime_367⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_416 : Nat.Prime 767872825182179482854063981878684021402021281 := by
  exact replay_cubic (f := 14321622259968071) (r := 11894490465197318)
    [
      ⟨2521, 1, 2, prime_2521_small⟩,
      ⟨17351, 1, 2, prime_23⟩,
      ⟨327412201, 1, 2, prime_252⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_417 : Nat.Prime 46809137565713679574637541860091776703723909151 := by
  exact replay_cubic (f := 67818976712913137) (r := 20270937818225389)
    [
      ⟨257, 1, 2, prime_257_small⟩,
      ⟨61681, 1, 2, prime_75⟩,
      ⟨4278255361, 1, 2, prime_274⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_418 : Nat.Prime 103990301985771101185373023587315582110640236881 := by
  exact replay_cubic (f := 98071356186062321) (r := 52322089373933923)
    [
      ⟨8191, 1, 2, prime_8191_small⟩,
      ⟨11973062652431, 1, 2, prime_336⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_419 : Nat.Prime 291988683777146415621243587818039063487848752001 := by
  exact replay_cubic (f := 630248674632718751) (r := 630248674631003999)
    [
      ⟨630248674632718751, 1, 2, prime_376⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_420 : Nat.Prime 3961307917121941698668897629678283136704905543841 := by
  exact replay_cubic (f := 8120221521789455297) (r := 5840407752530615058)
    [
      ⟨1889, 1, 2, prime_1889_small⟩,
      ⟨6113, 1, 2, prime_6113_small⟩,
      ⟨703204309121, 1, 2, prime_315⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_421 : Nat.Prime 87151919706882100392202571923203551857929994374761 := by
  exact replay_cubic (f := 2386422469488342289) (r := 1095777775719909220)
    [
      ⟨47441, 1, 2, prime_63⟩,
      ⟨1336337, 1, 2, prime_152⟩,
      ⟨37642417, 1, 2, prime_223⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_422 : Nat.Prime 32948379540849127570282570331592978484970987101857451 := by
  exact replay_cubic (f := 307064008860877805927633) (r := 278369125230133174181863)
    [
      ⟨1780003, 1, 2, prime_158⟩,
      ⟨172507579403449211, 1, 2, prime_375⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_423 : Nat.Prime 524139724163493122628487989317481897314648863055082659 := by
  exact replay_cubic (f := 925812071575390189) (r := 877287939460635248)
    [
      ⟨271, 1, 2, prime_271_small⟩,
      ⟨541, 1, 2, prime_541_small⟩,
      ⟨2467, 1, 2, prime_2467_small⟩,
      ⟨46441, 1, 2, prime_62⟩,
      ⟨55117, 1, 2, prime_71⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_424 : Nat.Prime 315503833685720071026251836423099646884476429206847759649 := by
  exact replay_cubic (f := 147019261521062011099) (r := 146468852601119847936)
    [
      ⟨67, 1, 2, prime_67_small⟩,
      ⟨73, 1, 2, prime_73_small⟩,
      ⟨127, 1, 2, prime_127_small⟩,
      ⟨199, 1, 2, prime_199_small⟩,
      ⟨92251, 1, 2, prime_89⟩,
      ⟨12892843, 1, 2, prime_202⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_425 : Nat.Prime 1316467710992258456745857344094800551327903563005308369871 := by
  exact replay_cubic (f := 41114646246982559389) (r := 26763045521466091008)
    [
      ⟨163, 1, 2, prime_163_small⟩,
      ⟨1483, 1, 2, prime_1483_small⟩,
      ⟨169471, 1, 2, prime_104⟩,
      ⟨1003627171, 1, 2, prime_262⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_426 : Nat.Prime 1928430267091490264736040525135702350109379767886938576602001 := by
  exact replay_cubic (f := 160549811192797576621) (r := 103217021274289107102)
    [
      ⟨2089, 1, 2, prime_2089_small⟩,
      ⟨2347, 1, 2, prime_2347_small⟩,
      ⟨1684387, 1, 2, prime_156⟩,
      ⟨19440901, 1, 2, prime_210⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_427 : Nat.Prime 103174080888347538441002069392510658944022953461241917242355203 := by
  exact replay_cubic (f := 10372825987173605655419) (r := 410967346468961257491)
    [
      ⟨1979, 1, 2, prime_1979_small⟩,
      ⟨5501, 1, 2, prime_5501_small⟩,
      ⟨17581, 1, 2, prime_24⟩,
      ⟨20641, 1, 2, prime_32⟩,
      ⟨2625641, 1, 2, prime_166⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_428 : Nat.Prime 1677717829130493942322264591397763099667479730690068199331562893 := by
  exact replay_cubic (f := 23844884529247980866311) (r := 7629291117174087617627)
    [
      ⟨7, 2, 2, prime_7_small⟩,
      ⟨491, 1, 2, prime_491_small⟩,
      ⟨4547, 1, 2, prime_4547_small⟩,
      ⟨217967978938807, 1, 2, prime_349⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_429 : Nat.Prime 32528005311226162850925078256777948082130648697032939379705579321 := by
  exact replay_cubic (f := 158242799944298524849291) (r := 37229706602310763562769)
    [
      ⟨29, 2, 2, prime_29_small⟩,
      ⟨761, 1, 2, prime_761_small⟩,
      ⟨4111, 1, 2, prime_4111_small⟩,
      ⟨579281, 1, 2, prime_132⟩,
      ⟨103826101, 1, 2, prime_239⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_430 : Nat.Prime 934536611277909395951820333952277800337624614068849091035878321393 := by
  exact replay_cubic (f := 42562624950956787038027) (r := 34308091062827951814267)
    [
      ⟨1460117, 1, 2, prime_155⟩,
      ⟨7124839, 1, 2, prime_190⟩,
      ⟨4091341129, 1, 2, prime_273⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_431 : Nat.Prime 83050688872181792062911510280689447476301196161748956451938490287421 := by
  exact replay_cubic (f := 71764219853391431019249) (r := 45152307832198353154623)
    [
      ⟨3, 3, 2, prime_3_small⟩,
      ⟨37, 1, 2, prime_37_small⟩,
      ⟨73, 1, 2, prime_73_small⟩,
      ⟨109, 1, 2, prime_109_small⟩,
      ⟨593, 1, 2, prime_593_small⟩,
      ⟨829, 1, 2, prime_829_small⟩,
      ⟨1567, 1, 2, prime_1567_small⟩,
      ⟨1951, 1, 2, prime_1951_small⟩,
      ⟨6007, 1, 2, prime_6007_small⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_432 : Nat.Prime 206586836737502013970903007785076631063114756114380352221822936424001 := by
  exact replay_cubic (f := 666410076531485750871161) (r := 563564782674971151178139)
    [
      ⟨4481, 1, 2, prime_4481_small⟩,
      ⟨3341101, 1, 2, prime_170⟩,
      ⟨3500201, 1, 2, prime_171⟩,
      ⟨12716981, 1, 2, prime_201⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_433 : Nat.Prime 36418198922191148384735805165834453882723431812612738843065183936099691 := by
  exact replay_cubic (f := 364826533120335804459271793) (r := 4106728375777361130984060)
    [
      ⟨3037, 1, 2, prime_3037_small⟩,
      ⟨6337, 1, 2, prime_6337_small⟩,
      ⟨4316489, 1, 2, prime_176⟩,
      ⟨4391645526973, 1, 2, prime_329⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_434 : Nat.Prime 5567472029768271422620132220415216454192775862577088142094801134920196577 := by
  exact replay_cubic (f := 17685091062448609007021704507) (r := 892742412846950113833768802)
    [
      ⟨35571508524949, 1, 2, prime_340⟩,
      ⟨497170117203343, 1, 2, prime_354⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_435 : Nat.Prime 229871103678200716630047767399986386313670306364951566821896551617025530771 := by
  exact replay_cubic (f := 17357342234794265124018959302433) (r := 918832754437164322589140874430)
    [
      ⟨9114257, 1, 2, prime_195⟩,
      ⟨14820649, 1, 2, prime_207⟩,
      ⟨128497516527933481, 1, 2, prime_374⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_436 : Nat.Prime 36131245185867635814784593015648683957307663236864868592149169629717865084751 := by
  exact replay_cubic (f := 593406762692990594074114625) (r := 462179064155062590342987658)
    [
      ⟨5, 3, 2, prime_5_small⟩,
      ⟨83, 1, 2, prime_83_small⟩,
      ⟨191, 1, 2, prime_191_small⟩,
      ⟨269, 1, 2, prime_269_small⟩,
      ⟨881, 1, 2, prime_881_small⟩,
      ⟨4160941, 1, 2, prime_175⟩,
      ⟨303676561, 1, 2, prime_251⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_437 : Nat.Prime 105369881354722709329022184220560452960186665311315334677545972470563407040289 := by
  exact replay_cubic (f := 20547720105208480267494889193) (r := 8705824022654667089022773178)
    [
      ⟨389357, 1, 2, prime_126⟩,
      ⟨132277876039, 1, 2, prime_300⟩,
      ⟨398959160491, 1, 2, prime_308⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_438 : Nat.Prime 970275787162263228952297229136518897996634579984766928492849652577363428692591 := by
  exact replay_cubic (f := 793727345848223607399970561) (r := 754586431857996000586281860)
    [
      ⟨8929, 1, 2, prime_8929_small⟩,
      ⟨5306113, 1, 2, prime_183⟩,
      ⟨5308417, 1, 2, prime_184⟩,
      ⟨3155927329, 1, 2, prime_269⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_439 : Nat.Prime 683759372789835994464618730742017228304094835291820920204345055901995106834831601 := by
  exact replay_cubic (f := 16476927898008667784203190681) (r := 11688292544881787236661567849)
    [
      ⟨409, 1, 2, prime_409_small⟩,
      ⟨1201, 1, 2, prime_1201_small⟩,
      ⟨5953, 1, 2, prime_5953_small⟩,
      ⟨169553, 1, 2, prime_105⟩,
      ⟨33232924804801, 1, 2, prime_339⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_440 : Nat.Prime 1794793457558728068881896380589101991122424128407905197767108407160765177758155523 := by
  exact replay_cubic (f := 24221933100705617677845724979) (r := 23146280267249651993775282103)
    [
      ⟨7, 2, 2, prime_7_small⟩,
      ⟨29, 1, 2, prime_29_small⟩,
      ⟨43, 1, 3, prime_43_small⟩,
      ⟨379, 1, 2, prime_379_small⟩,
      ⟨421, 1, 2, prime_421_small⟩,
      ⟨883, 1, 2, prime_883_small⟩,
      ⟨1069, 1, 2, prime_1069_small⟩,
      ⟨2437, 1, 2, prime_2437_small⟩,
      ⟨1080018073, 1, 2, prime_263⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_441 : Nat.Prime 7573342771994130615522569017449106969771683171811814657814243611224093474194720211 := by
  exact replay_cubic (f := 102802033563754437373958144175277) (r := 64321634326057639852437000584653)
    [
      ⟨8281163311, 1, 2, prime_281⟩,
      ⟨24698067997, 1, 2, prime_290⟩,
      ⟨502628805631, 1, 2, prime_314⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_442 : Nat.Prime 21348140167133761170539158776171764285447908373030397806884888227206957952290135011 := by
  exact replay_cubic (f := 3085615151316849226816762391) (r := 2245259713276466359715956692)
    [
      ⟨157, 1, 2, prime_157_small⟩,
      ⟨2551, 1, 2, prime_2551_small⟩,
      ⟨3061, 1, 2, prime_3061_small⟩,
      ⟨64433, 1, 2, prime_76⟩,
      ⟨39062493750001, 1, 2, prime_341⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_443 : Nat.Prime 22454730656982860254307792152198666690387273269658830428162185793387331088819332166561 := by
  exact replay_cubic (f := 1286438570786698378315115921551) (r := 134617057618314276115349671796)
    [
      ⟨1301, 1, 2, prime_1301_small⟩,
      ⟨2551, 1, 2, prime_2551_small⟩,
      ⟨46337, 1, 2, prime_61⟩,
      ⟨56737, 1, 2, prime_72⟩,
      ⟨182773, 1, 2, prime_108⟩,
      ⟨806668273, 1, 2, prime_260⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_444 : Nat.Prime 2549955578325731985101334915512737934923356251491790967642638028053871179845824859822531 := by
  exact replay_cubic (f := 764930168004513983584975783883) (r := 189632201634779389150270818501)
    [
      ⟨21841, 1, 2, prime_36⟩,
      ⟨52963, 1, 2, prime_69⟩,
      ⟨152787077, 1, 2, prime_243⟩,
      ⟨4328028093013, 1, 2, prime_328⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_445 : Nat.Prime 602386427009706828267467277624641778917595217325503393354599211950359940275065961741173153 := by
  exact replay_cubic (f := 5632462671133079983029899158332089) (r := 4580889984531068048621640017012333)
    [
      ⟨23909861, 1, 2, prime_216⟩,
      ⟨11681692691969, 1, 2, prime_335⟩,
      ⟨20165801764421, 1, 2, prime_337⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_446 : Nat.Prime 22072768788243387720078356380680413454226870081957517392831081985366519770622586585554033729 := by
  exact replay_cubic (f := 15243604656924937311783552775681) (r := 14225561591407027340816135624803)
    [
      ⟨20158363, 1, 2, prime_211⟩,
      ⟨756192586517314789488787, 1, 2, prime_393⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_447 : Nat.Prime 1482415826315420327762157173284043928536051066446908858883967526632429413872261868747190615617 := by
  exact replay_cubic (f := 946471801420492222593586971842381) (r := 775206787169605762160768373592781)
    [
      ⟨193, 1, 2, prime_193_small⟩,
      ⟨2971, 1, 2, prime_2971_small⟩,
      ⟨3727, 1, 2, prime_3727_small⟩,
      ⟨65929, 1, 2, prime_78⟩,
      ⟨111593, 1, 2, prime_92⟩,
      ⟨6580633, 1, 2, prime_189⟩,
      ⟨9147601, 1, 2, prime_196⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_448 : Nat.Prime 440885266636079809478725190411924658921819910961494206728738646169783800556504876216396709300227 := by
  exact replay_cubic (f := 5304421833816191451470734434588539) (r := 4886917139648667470603462790307149)
    [
      ⟨673, 1, 2, prime_673_small⟩,
      ⟨701, 1, 2, prime_701_small⟩,
      ⟨3137, 1, 2, prime_3137_small⟩,
      ⟨3767, 1, 2, prime_3767_small⟩,
      ⟨15737, 1, 2, prime_18⟩,
      ⟨1925393, 1, 2, prime_160⟩,
      ⟨31401724537, 1, 2, prime_292⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_449 : Nat.Prime 95427857677648601774351679690940664027170031133298594470481833868062305828520505153008694117962001 := by
  exact replay_cubic (f := 2565536828653177139574828196021375) (r := 511277180812844031261379542993775)
    [
      ⟨5, 3, 2, prime_5_small⟩,
      ⟨577, 1, 2, prime_577_small⟩,
      ⟨3307, 1, 2, prime_3307_small⟩,
      ⟨18289, 1, 2, prime_26⟩,
      ⟨387169, 1, 2, prime_125⟩,
      ⟨5278001, 1, 2, prime_181⟩,
      ⟨287804929, 1, 2, prime_249⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_450 : Nat.Prime 20972434873627609005812020933268476055612907837392276464881887671805235341328751553866662206677685431 := by
  exact replay_cubic (f := 423746628825757810583848581127700861565685607) (r := 244024745366485369551047819347155457030541200)
    [
      ⟨423746628825757810583848581127700861565685607, 1, 2, prime_415⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_451 : Nat.Prime 6934465402961792831292691284321041462544398804976681260151289130798113799898021770381617722081048579361 := by
  exact replay_cubic (f := 3031325686850768058954073647182670589) (r := 2047035889273438213688348975272303481)
    [
      ⟨1674882874058629, 1, 2, prime_360⟩,
      ⟨1809873235795386729241, 1, 2, prime_387⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_452 : Nat.Prime 254478924858457274946105041204673610131180354501464611776377008260054451378706974933417217522988135105659 := by
  exact replay_cubic (f := 244286622031823466841315429812825203) (r := 41215364913434757787576700746361271)
    [
      ⟨523, 1, 2, prime_523_small⟩,
      ⟨1621, 1, 2, prime_1621_small⟩,
      ⟨3541, 1, 2, prime_3541_small⟩,
      ⟨411211, 1, 2, prime_129⟩,
      ⟨1198151, 1, 2, prime_149⟩,
      ⟨3646021, 1, 2, prime_173⟩,
      ⟨45299521, 1, 2, prime_227⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_453 : Nat.Prime 228565333935952209205562915884940064688668919424904723710717944689141965949804041642606956245262238263013641 := by
  exact replay_cubic (f := 3258303984546646439448553828469446493) (r := 1241650591364396626623991548732143117)
    [
      ⟨97, 1, 2, prime_97_small⟩,
      ⟨131, 1, 2, prime_131_small⟩,
      ⟨211, 1, 2, prime_211_small⟩,
      ⟨463, 1, 2, prime_463_small⟩,
      ⟨523, 1, 2, prime_523_small⟩,
      ⟨21491, 1, 2, prime_34⟩,
      ⟨1238411, 1, 2, prime_150⟩,
      ⟨188565401138641, 1, 2, prime_347⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_454 : Nat.Prime 3148423182636893819142384447294482192739142287900567557430904593679677350811876710650595269750096993603031701 := by
  exact replay_cubic (f := 26216006067407508849418714758552850501) (r := 5467077089722648076363935419190223569)
    [
      ⟨7, 2, 3, prime_7_small⟩,
      ⟨97, 1, 2, prime_97_small⟩,
      ⟨331, 1, 2, prime_331_small⟩,
      ⟨3907, 1, 2, prime_3907_small⟩,
      ⟨1321981, 1, 2, prime_151⟩,
      ⟨15018571, 1, 2, prime_208⟩,
      ⟨214819392573451, 1, 2, prime_348⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_455 : Nat.Prime 1842143918882474671184168929416340047146378681787677218452589917442904436621822145477801132499930744648680091009 := by
  exact replay_cubic (f := 3850293395788627436840379937676593522627) (r := 2719557228322989925477881706735078085791)
    [
      ⟨3907, 1, 2, prime_3907_small⟩,
      ⟨4621, 1, 2, prime_4621_small⟩,
      ⟨34141, 1, 2, prime_49⟩,
      ⟨16007041, 1, 2, prime_209⟩,
      ⟨7383900661, 1, 2, prime_279⟩,
      ⟨52849551301, 1, 2, prime_294⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_456 : Nat.Prime 151576178993433214420493478360877289573071352517791295192066707929196965517715758606124985701002705121246808617961 := by
  exact replay_cubic (f := 455225636005796410197034360684143057993) (r := 279576577556140973671982591877358007974)
    [
      ⟨3, 4, 2, prime_3_small⟩,
      ⟨37, 1, 2, prime_37_small⟩,
      ⟨73, 1, 2, prime_73_small⟩,
      ⟨97, 1, 2, prime_97_small⟩,
      ⟨109, 1, 2, prime_109_small⟩,
      ⟨241, 1, 2, prime_241_small⟩,
      ⟨257, 1, 2, prime_257_small⟩,
      ⟨433, 1, 2, prime_433_small⟩,
      ⟨577, 1, 2, prime_577_small⟩,
      ⟨673, 1, 2, prime_673_small⟩,
      ⟨38737, 1, 2, prime_57⟩,
      ⟨487824887233, 1, 2, prime_312⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_457 : Nat.Prime 33305299107288365571691527325343564713180951874554180800886820724692266689996979043524124633558394997945521541313881 := by
  exact replay_cubic (f := 676181730846877023410657093067606795389) (r := 206182690897327521768907727966830545243)
    [
      ⟨971, 1, 2, prime_971_small⟩,
      ⟨2399, 1, 2, prime_2399_small⟩,
      ⟨18671, 1, 2, prime_27⟩,
      ⟨174061, 1, 2, prime_107⟩,
      ⟨2074981, 1, 2, prime_163⟩,
      ⟨151203181, 1, 2, prime_242⟩,
      ⟨284688451, 1, 2, prime_248⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_458 : Nat.Prime 474123148335595607136016536487561022567923891873229826114467816766095118225238126737900623037398009480993402383747951 := by
  exact replay_cubic (f := 61148151005483400694492218355566380008201) (r := 57927217146174139130723403858720805746733)
    [
      ⟨2251, 1, 2, prime_2251_small⟩,
      ⟨124301, 1, 2, prime_96⟩,
      ⟨4730148643201, 1, 2, prime_330⟩,
      ⟨46201749740007590951, 1, 2, prime_382⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_459 : Nat.Prime 979626829934223574051366307072180492137759279070155098002547187486282466516054019166141551905029480417301621983735987841 := by
  exact replay_cubic (f := 40614061162934043348156230948405823544448) (r := 26589949166629269474266417244139335536996)
    [
      ⟨2, 7, 3, prime_2_small⟩,
      ⟨97, 1, 2, prime_97_small⟩,
      ⟨193, 1, 2, prime_193_small⟩,
      ⟨353, 1, 2, prime_353_small⟩,
      ⟨449, 1, 2, prime_449_small⟩,
      ⟨937, 1, 2, prime_937_small⟩,
      ⟨1153, 1, 2, prime_1153_small⟩,
      ⟨2417, 1, 2, prime_2417_small⟩,
      ⟨2593, 1, 2, prime_2593_small⟩,
      ⟨10753, 1, 2, prime_5⟩,
      ⟨28097, 1, 2, prime_42⟩,
      ⟨52273153, 1, 2, prime_230⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_460 : Nat.Prime 450028578129885627108753963339966118099415082502236080869280699845998649158460912855558323860008962512298013807838391632207 := by
  exact replay_cubic (f := 30866423592315112458413776243586544154018982083699) (r := 16509131042952703757896967542043704224940939371797)
    [
      ⟨3245800161914113, 1, 2, prime_363⟩,
      ⟨9509650025438586372881147237860723, 1, 2, prime_407⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_461 : Nat.Prime 22882108540675127056947454825969010710823985114356263219548016300966604615732848192764775487747182188772891766844930648358721 := by
  exact replay_cubic (f := 254891080990985232444393416139668868212628421) (r := 130361535003224636431464582346432532077785694)
    [
      ⟨2381, 1, 2, prime_2381_small⟩,
      ⟨3329, 1, 2, prime_3329_small⟩,
      ⟨100297, 1, 2, prime_91⟩,
      ⟨65655137, 1, 2, prime_234⟩,
      ⟨19009122241, 1, 2, prime_289⟩,
      ⟨256899187214321, 1, 2, prime_351⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_462 : Nat.Prime 830660536414506504798505876369249501305782288608856085131097165913065209603676305898247649950229847478712590056093539972061263 := by
  exact replay_cubic (f := 8055979078342632413397284515145255827146478315021) (r := 6124826655318323133402011681302503286398073538072)
    [
      ⟨61583579977, 1, 2, prime_296⟩,
      ⟨2146061676589373, 1, 2, prime_361⟩,
      ⟨60955261504033468318601, 1, 2, prime_390⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_463 : Nat.Prime 5847618918510460319802206850552731253083432445478960955097040448349694801785056343460082743523771457936386506295929459098435798871 := by
  exact replay_cubic (f := 122521461285305435031455162566409562050634139) (r := 64898907121338711831456638544868887951294783)
    [
      ⟨211, 1, 2, prime_211_small⟩,
      ⟨269, 1, 2, prime_269_small⟩,
      ⟨883, 1, 2, prime_883_small⟩,
      ⟨2221, 1, 2, prime_2221_small⟩,
      ⟨3851, 1, 2, prime_3851_small⟩,
      ⟨21020917, 1, 2, prime_212⟩,
      ⟨13596996771196629406141, 1, 2, prime_388⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_464 : Nat.Prime 138235035512607217896572644906203484175434146182745135545777866564840294129408691758318531927039434064737754747866508525671900102311 := by
  exact replay_cubic (f := 66348207511497021257273335150289320043951201) (r := 43361833714526532069011176600006100637224466)
    [
      ⟨7, 3, 2, prime_7_small⟩,
      ⟨751, 1, 2, prime_751_small⟩,
      ⟨937, 1, 2, prime_937_small⟩,
      ⟨1559, 1, 2, prime_1559_small⟩,
      ⟨5113, 1, 2, prime_5113_small⟩,
      ⟨6133, 1, 2, prime_6133_small⟩,
      ⟨5157793, 1, 2, prime_180⟩,
      ⟨148681369, 1, 2, prime_240⟩,
      ⟨7332299803, 1, 2, prime_278⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_465 : Nat.Prime 147436629116958711666211885511795959608586095459846250780575137775072578284243539913255856972279100576388925925160029377321102665057561 := by
  exact replay_cubic (f := 1443461364320090512071019850909421627219360375007) (r := 864624301608464219828934593306262925609390072833)
    [
      ⟨3037, 1, 2, prime_3037_small⟩,
      ⟨4789, 1, 2, prime_4789_small⟩,
      ⟨9349, 1, 2, prime_9349_small⟩,
      ⟨15193, 1, 2, prime_17⟩,
      ⟨14668471, 1, 2, prime_205⟩,
      ⟨151333837273, 1, 2, prime_301⟩,
      ⟨314764645700629, 1, 2, prime_352⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_466 : Nat.Prime 3411895611702868731187488853505298131682220991169322163244239061975064452534195288100122525619170263857514314328016129085129084185884383 := by
  exact replay_cubic (f := 97560769997625636503982807444871857208869008056843) (r := 22858578573231280390984280046134960975583706701107)
    [
      ⟨15079886164976821, 1, 2, prime_369⟩,
      ⟨6469595919378453429313276292686783, 1, 2, prime_406⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_467 : Nat.Prime 2423437914390863789204232043120620261606038492469809489987198635512313359568207971827320747200137449799060061468771779942397342028457687249 := by
  exact replay_cubic (f := 226526004309683331215565278781914705221636468787) (r := 48811214033609807816355840955854434975968791421)
    [
      ⟨7, 2, 2, prime_7_small⟩,
      ⟨29, 1, 2, prime_29_small⟩,
      ⟨61, 1, 2, prime_61_small⟩,
      ⟨73, 1, 2, prime_73_small⟩,
      ⟨97, 1, 2, prime_97_small⟩,
      ⟨109, 1, 2, prime_109_small⟩,
      ⟨127, 1, 2, prime_127_small⟩,
      ⟨1597, 1, 2, prime_1597_small⟩,
      ⟨2953, 1, 2, prime_2953_small⟩,
      ⟨3313, 1, 2, prime_3313_small⟩,
      ⟨4657, 1, 2, prime_4657_small⟩,
      ⟨5701, 1, 2, prime_5701_small⟩,
      ⟨6793, 1, 2, prime_6793_small⟩,
      ⟨423001, 1, 2, prime_130⟩,
      ⟨22367593, 1, 2, prime_214⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_468 : Nat.Prime 813544441216153968977874022491698446019488295049791074736149382656465172863098859551110753579578295767101881070150914826681831818122507304401 := by
  exact replay_cubic (f := 2712622758086095637022413771217300441161968776641) (r := 2510679210235817680698166425560735776147056917078)
    [
      ⟨37, 2, 2, prime_37_small⟩,
      ⟨1657, 1, 2, prime_1657_small⟩,
      ⟨1951, 1, 2, prime_1951_small⟩,
      ⟨2909, 1, 2, prime_2909_small⟩,
      ⟨5701, 1, 2, prime_5701_small⟩,
      ⟨35149, 1, 2, prime_52⟩,
      ⟨64233455851, 1, 2, prime_297⟩,
      ⟨16369565454656497, 1, 2, prime_370⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_469 : Nat.Prime 309366615294833278698115360378068700808205647716636898126432276439716513020417066930464698340447442250975477443121902449417481676117284478955991 := by
  exact replay_cubic (f := 83050688872181792062911510280689447476301196161748956451938490287421) (r := 25009192639167824563869610701485887315693338617188080534085983826217)
    [
      ⟨83050688872181792062911510280689447476301196161748956451938490287421, 1, 2, prime_431⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_470 : Nat.Prime 37070062193930789885619750001941695938434876283239081269162451077687815248138841826794093590965034025224829412744327590196169808616391628444021741 := by
  exact replay_cubic (f := 6762867161585762209663775067036848067052665726199) (r := 3576071486332013888321383755973227779895900915331)
    [
      ⟨6163, 1, 2, prime_6163_small⟩,
      ⟨48889, 1, 2, prime_65⟩,
      ⟨1965277, 1, 2, prime_162⟩,
      ⟨225200075257, 1, 2, prime_303⟩,
      ⟨50714860157015837694913, 1, 2, prime_389⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_471 : Nat.Prime 4844199736817603450383183011832117891924486114540470052523551878818555435642997429061262907644416122188017493590810946652726506818160254854654744001 := by
  exact replay_cubic (f := 26399879787888499631851400352334076110592108484421) (r := 25801500566952793128599515520803626900647799140863)
    [
      ⟨3121, 1, 2, prime_3121_small⟩,
      ⟨3169, 1, 2, prime_3169_small⟩,
      ⟨6163, 1, 2, prime_6163_small⟩,
      ⟨10729, 1, 2, prime_4⟩,
      ⟨12289, 1, 2, prime_7⟩,
      ⟨204104071, 1, 2, prime_244⟩,
      ⟨12794050657, 1, 2, prime_285⟩,
      ⟨1257935145769, 1, 2, prime_319⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_472 : Nat.Prime 1423172591630225917953761673709301003763013926688025702077371863675045450242763990229071405250472683076902637093644201568472182192990913287882535737603 := by
  exact replay_cubic (f := 76351531790118604477185610377245229434887527164561401) (r := 44667798259235270161150356389817608714605300251026289)
    [
      ⟨40454321, 1, 2, prime_224⟩,
      ⟨40960001, 1, 2, prime_225⟩,
      ⟨40913646267161, 1, 2, prime_342⟩,
      ⟨1126223781314339980867121, 1, 2, prime_395⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_473 : Nat.Prime 482019535663157393936787880432971506426123205826266807009668552076728022121445279904181165269661579480003436620531249261996102399612352754094583030033201 := by
  exact replay_cubic (f := 404299250652611624967452349987689652481172803457477778881) (r := 222601097747241389873422102135433807546084424335260588157)
    [
      ⟨8194721, 1, 2, prime_194⟩,
      ⟨21523361, 1, 2, prime_213⟩,
      ⟨42521761, 1, 2, prime_226⟩,
      ⟨700984481, 1, 2, prime_259⟩,
      ⟨128653413121, 1, 2, prime_299⟩,
      ⟨597747428754241, 1, 2, prime_356⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_474 : Nat.Prime 81973420610992889542289629967185036468500245080991717584495496130399012782010584419867242008458364345943016925904878010289563292091640360613524531988177303 := by
  exact replay_cubic (f := 36131245185867635814784593015648683957307663236864868592149169629717865084751) (r := 28631012505429912057327769547729942672062926879676515115423168011865074203239)
    [
      ⟨36131245185867635814784593015648683957307663236864868592149169629717865084751, 1, 2, prime_436⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_475 : Nat.Prime 12273828943173463412703537729519277596165491875880631017142239985414402861388600386311958408796292066903192704809659802507582979248464903561202050426796067201 := by
  exact replay_cubic (f := 2382058751822449893953274843079917532861923995200844981) (r := 940292713180392593929024283845040616453226911896248931)
    [
      ⟨19121, 1, 2, prime_30⟩,
      ⟨26605001, 1, 2, prime_218⟩,
      ⟨48037081, 1, 2, prime_228⟩,
      ⟨450393067843421, 1, 2, prime_353⟩,
      ⟨216426422597383291561, 1, 2, prime_384⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_476 : Nat.Prime 3752070007557550212579652377080710642301842799952185814906188007794186504467124901487299448714588031498838091187060845434318879349932641260887899369380726480211 := by
  exact replay_cubic (f := 1260183145734159072765370361333037264084947454330141421) (r := 489762948067688801828772372114517024318560415638558117)
    [
      ⟨337, 1, 2, prime_337_small⟩,
      ⟨367, 1, 2, prime_367_small⟩,
      ⟨2269, 1, 2, prime_2269_small⟩,
      ⟨296017, 1, 2, prime_121⟩,
      ⟨3643963, 1, 2, prime_172⟩,
      ⟨9579277, 1, 2, prime_198⟩,
      ⟨347165113597, 1, 2, prime_306⟩,
      ⟨1251825476547829, 1, 2, prime_359⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_477 : Nat.Prime 2031250361640631374689824440322330850919496140639313807387143050331341874276146815753546472262319419347709138975121569808215812427778728870508273603701531617615881 := by
  exact replay_cubic (f := 478808182709474826064808576969341026039846917600147821831) (r := 457115417610465444696534890376913894309938339577526656548)
    [
      ⟨653, 1, 2, prime_653_small⟩,
      ⟨2437, 1, 2, prime_2437_small⟩,
      ⟨3109, 1, 2, prime_3109_small⟩,
      ⟨3739, 1, 2, prime_3739_small⟩,
      ⟨3298796957, 1, 2, prime_270⟩,
      ⟨54519912973, 1, 2, prime_295⟩,
      ⟨143914955231593824825961, 1, 2, prime_392⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_478 : Nat.Prime 91473794420847144955779075765904742401251866785213086632425559667219947740149951538321091757640025045339679797768363054792123327069831696739631040923732920488217251 := by
  exact replay_cubic (f := 1794793457558728068881896380589101991122424128407905197767108407160765177758155523) (r := 711978789084785277287436135518674190933848483009646322057779371427618055086171105)
    [
      ⟨1794793457558728068881896380589101991122424128407905197767108407160765177758155523, 1, 2, prime_440⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_479 : Nat.Prime 10657356926608815785227117560809883664477547790384534483059195779033039193828075440534484320585976132695446191187365277744876376094716020600949409568479822370327153409 := by
  exact replay_cubic (f := 417438055412714609143520017786284564935105474521166035051) (r := 13232725323808917891819130012924646599953813820386632154)
    [
      ⟨594186727, 1, 2, prime_257⟩,
      ⟨1429548667, 1, 2, prime_265⟩,
      ⟨428698630543, 1, 2, prime_309⟩,
      ⟨438668366137, 1, 2, prime_311⟩,
      ⟨2613254664274129, 1, 2, prime_362⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_480 : Nat.Prime 9209593500622616511874653549588816534587859797552559517028734987516517135454731679556356587312534520562153959430999155839836863999299127235272346488502201451503371534391 := by
  exact replay_cubic (f := 5926230907491849875448278292626174058725387688515300586631) (r := 1166157423437708666292893198131345707686620173630381957612)
    [
      ⟨859, 1, 2, prime_859_small⟩,
      ⟨1129, 1, 2, prime_1129_small⟩,
      ⟨1549, 1, 2, prime_1549_small⟩,
      ⟨2729, 1, 2, prime_2729_small⟩,
      ⟨3433, 1, 2, prime_3433_small⟩,
      ⟨10724429, 1, 2, prime_199⟩,
      ⟨32794195186634267, 1, 2, prime_371⟩,
      ⟨1197268485042862079, 1, 2, prime_378⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_481 : Nat.Prime 2105436938637341011065942144464596830767948651973103208354687039925522055379809652078576725622354517985981401574780309457037589807880600319973797820378387753867478539113337 := by
  exact replay_cubic (f := 7573342771994130615522569017449106969771683171811814657814243611224093474194720211) (r := 3625115501458842123078239693749092752441401951803110310094062809991659827069954334)
    [
      ⟨7573342771994130615522569017449106969771683171811814657814243611224093474194720211, 1, 2, prime_441⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_482 : Nat.Prime 666789279137339422470484786866264096620292020894905531016998075794171461157777940374488338164243488154943830106874115595969043509593976785065294714793648564090863305893329117 := by
  exact replay_cubic (f := 152265978105594239997104132399846961403371633237337901058713) (r := 17530723414017356023115468722045158949514586630339753528354)
    [
      ⟨1003194641876926805774543, 1, 2, prime_394⟩,
      ⟨151781091873369897640449438202247191, 1, 2, prime_410⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_483 : Nat.Prime 289532820757985208215420962698858403784211630695597976183360767855508638746218726916369963751690485244985556225098152377286851236938910923486484009521041247751832244770901350831 := by
  exact replay_cubic (f := 7647560408439614595592922403808005092645559449082079638417112627814341) (r := 2766715316155063830517868528246412951937427762651746166612755629221793)
    [
      ⟨189290001871, 1, 2, prime_302⟩,
      ⟨388510178491, 1, 2, prime_307⟩,
      ⟨103990301985771101185373023587315582110640236881, 1, 2, prime_418⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_484 : Nat.Prime 34867780232461647331053388048340331565461673095369557834183330194331422720357481822666426340835631759925614999945587105005103674881704414175443130720862132274332208822158885519541 := by
  exact replay_cubic (f := 28319453866313665630260609191654352059536034090699422179976393607) (r := 22168633613849474958878916510753331519169507348847507231417553822)
    [
      ⟨70930159351591, 1, 2, prime_345⟩,
      ⟨33650556823009369, 1, 2, prime_372⟩,
      ⟨11864834461794868035655496536817033, 1, 2, prime_408⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_485 : Nat.Prime 14491994409546234824017971485114582373824042917339395212253825954697547520252309136760441508610168969252959959731244318181270717308806818939742312244006361264452098803447412053441601 := by
  exact replay_cubic (f := 214859096666459413443933862040581282158715518665898352780184299) (r := 8526217050810540064901452696152986770455918000053653394699704)
    [
      ⟨51887441, 1, 2, prime_229⟩,
      ⟨2726203114603, 1, 2, prime_324⟩,
      ⟨5474177355769, 1, 2, prime_332⟩,
      ⟨48893642129509, 1, 2, prime_344⟩,
      ⟨5674949876590853, 1, 2, prime_365⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_486 : Nat.Prime 1334692690662073588485929661417335679211832033901960648342180519802942736194090708330151633474041072962348834554681895739273475915756071776668417687385787600324530395834720240429848531 := by
  exact replay_cubic (f := 37728453030451016484666271695669383701223784688725972812348683) (r := 29711411427856630849125290638775960603237384952823877467406038)
    [
      ⟨2203, 1, 2, prime_2203_small⟩,
      ⟨5305987, 1, 2, prime_182⟩,
      ⟨63441701, 1, 2, prime_233⟩,
      ⟨223585979, 1, 2, prime_245⟩,
      ⟨12088794187, 1, 2, prime_283⟩,
      ⟨26938039969, 1, 2, prime_291⟩,
      ⟨698747003500519, 1, 2, prime_358⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_487 : Nat.Prime 1065949904343323628932731379259942751227635753484583489868592250482045431174173109960995716844517609155188645708510533026626788746479242097233027644914204248246724001608560230838742528127 := by
  exact replay_cubic (f := 138998176904935795451972268393319233563587865398722611825464201) (r := 17654462002106193915603928979054301340501309898108975868136254)
    [
      ⟨86311, 1, 2, prime_85⟩,
      ⟨5515398991, 1, 2, prime_277⟩,
      ⟨291988683777146415621243587818039063487848752001, 1, 2, prime_419⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_488 : Nat.Prime 82177939845062865643826237232435104359160458911433258711476909566297369179584278358933822609731302158233040253869441526102504722767137384265400349685342860899715670648004738280495361510111 := by
  exact replay_cubic (f := 1794705885472971054753887297032033696109234794058860904421148691) (r := 925058187829054556701578216602276091824802266514067500021756338)
    [
      ⟨17, 1, 2, prime_17_small⟩,
      ⟨41, 1, 2, prime_41_small⟩,
      ⟨67, 1, 2, prime_67_small⟩,
      ⟨97, 1, 2, prime_97_small⟩,
      ⟨137, 1, 2, prime_137_small⟩,
      ⟨139, 1, 2, prime_139_small⟩,
      ⟨337, 1, 2, prime_337_small⟩,
      ⟨709, 1, 2, prime_709_small⟩,
      ⟨1303, 1, 2, prime_1303_small⟩,
      ⟨7177, 1, 2, prime_7177_small⟩,
      ⟨11833, 1, 2, prime_6⟩,
      ⟨15121, 1, 2, prime_16⟩,
      ⟨52040292466647262388141225410561, 1, 2, prime_403⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_489 : Nat.Prime 9325994764114772827893519483778853072195233981055515334653804273371318144300687767875704578316196640693172658469827384450163172778736632693184963876297913745551725040597149461231545423165601 := by
  exact replay_cubic (f := 3992100190872260491982478750126739968715636346960728786486009321) (r := 1489180591246825387734229885682670867557817358345349295140868542)
    [
      ⟨189977, 1, 2, prime_112⟩,
      ⟨1484081330401, 1, 2, prime_320⟩,
      ⟨230512752775793, 1, 2, prime_350⟩,
      ⟨61425365346268562608764173218561, 1, 2, prime_404⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_490 : Nat.Prime 11503118781262974912194939364703430259959162690726696065198453167535692114883245698386856205308407051415122911097518445733051670848276472831984055743944838748873016333547100877639665464017501371 := by
  exact replay_cubic (f := 3094539985017469710882923229139305256696318722322343766018424519469) (r := 1456962435931140338588020879274205610109528874063218134311320334625)
    [
      ⟨3361, 1, 2, prime_3361_small⟩,
      ⟨8317, 1, 2, prime_8317_small⟩,
      ⟨230017, 1, 2, prime_115⟩,
      ⟨2531279420881, 1, 2, prime_322⟩,
      ⟨6811553423393, 1, 2, prime_333⟩,
      ⟨27913525668819735815130683617, 1, 2, prime_400⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_491 : Nat.Prime 2159354945237371084771118259275167639796585330657734807915384941337247463740986798342454551705672191926149531601847956650223346344642585846832706723677083193601338573140850992063709374386951747621 := by
  exact replay_cubic (f := 411040868136971015868954824892451959418532534019066708836232908785) (r := 283135422968320393089371129636254374421361248838406174649922990706)
    [
      ⟨5, 1, 2, prime_5_small⟩,
      ⟨7, 2, 2, prime_7_small⟩,
      ⟨1677717829130493942322264591397763099667479730690068199331562893, 1, 2, prime_428⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_492 : Nat.Prime 126851983945203361650001114215272041601725545717983618757479589237877203805490985141641601630335698630965549746133299493835279677453347769403776965876192015360257072291144003964353307893319159124013 := by
  exact replay_cubic (f := 12642424860703242050267072922748939305699471267060280324078602457421) (r := 11382188548070798299928940914249004482678775780789056293484146537083)
    [
      ⟨17, 2, 2, prime_17_small⟩,
      ⟨353, 1, 2, prime_353_small⟩,
      ⟨449, 1, 2, prime_449_small⟩,
      ⟨641, 1, 2, prime_641_small⟩,
      ⟨1409, 1, 2, prime_1409_small⟩,
      ⟨9901, 1, 2, prime_9901_small⟩,
      ⟨69857, 1, 2, prime_81⟩,
      ⟨5882353, 1, 2, prime_187⟩,
      ⟨99990001, 1, 2, prime_238⟩,
      ⟨75118313082913, 1, 2, prime_346⟩,
      ⟨9999999900000001, 1, 2, prime_366⟩
    ] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
private theorem good_2 : ∃ k : ℕ, Good 2 k := by
  refine ⟨2, ?_⟩
  exact good_from_digits [0, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_2_small
set_option maxRecDepth 12000 in
private theorem good_3 : ∃ k : ℕ, Good 3 k := by
  refine ⟨19, ?_⟩
  exact good_from_digits [1, 0, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_19_small
set_option maxRecDepth 12000 in
private theorem good_4 : ∃ k : ℕ, Good 4 k := by
  refine ⟨177, ?_⟩
  exact good_from_digits [1, 0, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_59_small
set_option maxRecDepth 12000 in
private theorem good_5 : ∃ k : ℕ, Good 5 k := by
  refine ⟨2582, ?_⟩
  exact good_from_digits [2, 1, 3, 0, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_1291_small
set_option maxRecDepth 12000 in
private theorem good_6 : ∃ k : ℕ, Good 6 k := by
  refine ⟨32855, ?_⟩
  exact good_from_digits [5, 3, 0, 2, 1, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_6571_small
set_option maxRecDepth 12000 in
private theorem good_7 : ∃ k : ℕ, Good 7 k := by
  refine ⟨748623, ?_⟩
  exact good_from_digits [1, 0, 4, 5, 3, 2, 6]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_118
set_option maxRecDepth 12000 in
private theorem good_8 : ∃ k : ℕ, Good 8 k := by
  refine ⟨8214577, ?_⟩
  exact good_from_digits [1, 6, 0, 4, 5, 2, 7, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_147
set_option maxRecDepth 12000 in
private theorem good_9 : ∃ k : ℕ, Good 9 k := by
  refine ⟨55320484, ?_⟩
  exact good_from_digits [4, 8, 3, 6, 7, 0, 5, 2, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_204
set_option maxRecDepth 12000 in
private theorem good_10 : ∃ k : ℕ, Good 10 k := by
  refine ⟨3598764021, ?_⟩
  exact good_from_digits [1, 2, 0, 4, 6, 7, 8, 9, 5, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_253
set_option maxRecDepth 12000 in
private theorem good_11 : ∃ k : ℕ, Good 11 k := by
  refine ⟨216509983255, ?_⟩
  exact good_from_digits [5, 6, 10, 1, 7, 2, 4, 0, 9, 3, 8]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_293
set_option maxRecDepth 12000 in
private theorem good_12 : ∃ k : ℕ, Good 12 k := by
  refine ⟨5514471600649, ?_⟩
  exact good_from_digits [1, 2, 3, 11, 6, 4, 9, 10, 8, 0, 5, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_313
set_option maxRecDepth 12000 in
private theorem good_13 : ∃ k : ℕ, Good 13 k := by
  refine ⟨141413909368038, ?_⟩
  exact good_from_digits [8, 5, 9, 2, 1, 12, 4, 7, 3, 10, 11, 0, 6]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_338
set_option maxRecDepth 12000 in
private theorem good_14 : ∃ k : ℕ, Good 14 k := by
  refine ⟨7518903350414131, ?_⟩
  exact good_from_digits [11, 2, 13, 3, 5, 7, 4, 1, 12, 0, 10, 8, 6, 9]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_355
set_option maxRecDepth 12000 in
private theorem good_15 : ∃ k : ℕ, Good 15 k := by
  refine ⟨329954753758695667, ?_⟩
  exact good_from_digits [7, 9, 14, 12, 13, 6, 10, 3, 5, 0, 2, 1, 8, 4, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_373
set_option maxRecDepth 12000 in
private theorem good_16 : ∃ k : ℕ, Good 16 k := by
  refine ⟨10904607974125931745, ?_⟩
  exact good_from_digits [1, 14, 12, 0, 11, 10, 8, 6, 13, 2, 3, 15, 4, 5, 7, 9]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_377
set_option maxRecDepth 12000 in
private theorem good_17 : ∃ k : ℕ, Good 17 k := by
  refine ⟨521168598675719141768, ?_⟩
  exact good_from_digits [8, 14, 7, 11, 0, 13, 15, 4, 6, 2, 9, 5, 16, 3, 1, 12, 10]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_383
set_option maxRecDepth 12000 in
private theorem good_18 : ∃ k : ℕ, Good 18 k := by
  refine ⟨29270606113849729916773, ?_⟩
  exact good_from_digits [1, 16, 11, 5, 3, 8, 17, 10, 4, 15, 2, 6, 12, 14, 9, 0, 7, 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_386
set_option maxRecDepth 12000 in
private theorem good_19 : ∃ k : ℕ, Good 19 k := by
  refine ⟨995406698823051631861323, ?_⟩
  exact good_from_digits [6, 15, 1, 16, 14, 5, 0, 7, 8, 12, 3, 17, 2, 4, 13, 18, 11, 10, 9]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_391
set_option maxRecDepth 12000 in
private theorem good_20 : ∃ k : ℕ, Good 20 k := by
  refine ⟨23064853430044467572907241, ?_⟩
  exact good_from_digits [1, 2, 8, 13, 10, 16, 5, 0, 12, 15, 17, 18, 11, 6, 9, 3, 14, 19, 7, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_396
set_option maxRecDepth 12000 in
private theorem good_21 : ∃ k : ℕ, Good 21 k := by
  refine ⟨4633097781213122138744072410, ?_⟩
  exact good_from_digits [10, 18, 8, 19, 5, 9, 0, 3, 6, 7, 4, 2, 12, 1, 15, 11, 20, 17, 14, 13, 16]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_398
set_option maxRecDepth 12000 in
private theorem good_22 : ∃ k : ℕ, Good 22 k := by
  refine ⟨240736600110094374014603103831, ?_⟩
  exact good_from_digits [19, 20, 13, 7, 3, 9, 21, 4, 16, 10, 6, 1, 2, 8, 14, 18, 12, 0, 17, 5, 11, 15]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_399
set_option maxRecDepth 12000 in
private theorem good_23 : ∃ k : ℕ, Good 23 k := by
  refine ⟨10141831362880704314403448575263, ?_⟩
  exact good_from_digits [4, 0, 2, 7, 13, 10, 5, 16, 8, 1, 19, 18, 22, 20, 15, 9, 12, 17, 6, 14, 21, 3, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_401
set_option maxRecDepth 12000 in
private theorem good_24 : ∃ k : ℕ, Good 24 k := by
  refine ⟨699711756387374913626876110801873, ?_⟩
  exact good_from_digits [1, 22, 7, 23, 18, 17, 15, 20, 13, 19, 9, 11, 21, 2, 16, 0, 5, 6, 8, 3, 10, 4, 14, 12]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_402
set_option maxRecDepth 12000 in
private theorem good_25 : ∃ k : ℕ, Good 25 k := by
  refine ⟨44754224117620502138305056619005804, ?_⟩
  exact good_from_digits [4, 7, 9, 16, 19, 22, 11, 0, 21, 18, 1, 10, 20, 17, 15, 8, 5, 2, 13, 24, 3, 6, 23, 14, 12]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_405
set_option maxRecDepth 12000 in
private theorem good_26 : ∃ k : ℕ, Good 26 k := by
  refine ⟨1499291503796100962020937394563655325, ?_⟩
  exact good_from_digits [1, 2, 20, 25, 7, 22, 10, 13, 21, 11, 9, 17, 19, 23, 24, 5, 0, 18, 3, 15, 12, 4, 14, 16, 8, 6]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_409
set_option maxRecDepth 12000 in
private theorem good_27 : ∃ k : ℕ, Good 27 k := by
  refine ⟨207393270862795427905619104292885978431, ?_⟩
  exact good_from_digits [13, 15, 9, 22, 26, 8, 24, 7, 20, 21, 3, 1, 10, 14, 11, 17, 4, 0, 18, 2, 19, 6, 5, 23, 25, 16, 12]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_411
set_option maxRecDepth 12000 in
private theorem good_28 : ∃ k : ℕ, Good 28 k := by
  refine ⟨5735268484893705576100199416687790391123, ?_⟩
  exact good_from_digits [19, 8, 10, 25, 0, 20, 13, 26, 24, 22, 6, 16, 9, 12, 15, 17, 2, 27, 7, 14, 1, 3, 5, 21, 11, 18, 23, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_412
set_option maxRecDepth 12000 in
private theorem good_29 : ∃ k : ℕ, Good 29 k := by
  refine ⟨2227102554033935749975270845717691950938774, ?_⟩
  exact good_from_digits [3, 2, 22, 10, 8, 21, 1, 23, 15, 11, 9, 0, 16, 24, 14, 26, 6, 18, 20, 7, 27, 5, 13, 17, 19, 28, 12, 4, 25]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_413
set_option maxRecDepth 12000 in
private theorem good_30 : ∃ k : ℕ, Good 30 k := by
  refine ⟨106362048853597297353301507496970342945242777, ?_⟩
  exact good_from_digits [17, 2, 23, 26, 22, 19, 5, 16, 9, 8, 18, 4, 29, 1, 27, 12, 6, 3, 7, 10, 24, 13, 20, 21, 11, 25, 0, 28, 14, 15]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_414
set_option maxRecDepth 12000 in
private theorem good_31 : ∃ k : ℕ, Good 31 k := by
  refine ⟨11518092377732692242810959728180260321030319215, ?_⟩
  exact good_from_digits [15, 23, 13, 29, 5, 6, 22, 4, 9, 30, 12, 3, 11, 16, 2, 10, 7, 17, 1, 25, 24, 8, 26, 21, 0, 18, 27, 19, 14, 28, 20]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_416
set_option maxRecDepth 12000 in
private theorem good_32 : ∃ k : ℕ, Good 32 k := by
  refine ⟨1451083264537124066813763797662845077815441183681, ?_⟩
  exact good_from_digits [1, 30, 20, 14, 10, 6, 19, 27, 8, 15, 3, 26, 18, 9, 7, 0, 29, 2, 11, 17, 21, 25, 12, 4, 23, 16, 28, 5, 13, 22, 24, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_417
set_option maxRecDepth 12000 in
private theorem good_33 : ∃ k : ℕ, Good 33 k := by
  refine ⟨63380926673951067178702362074852530187278488701456, ?_⟩
  exact good_from_digits [2, 24, 18, 28, 0, 15, 5, 29, 10, 12, 25, 21, 31, 9, 13, 26, 30, 8, 14, 4, 32, 17, 27, 3, 22, 20, 7, 11, 1, 23, 19, 6, 16]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_420
set_option maxRecDepth 12000 in
private theorem good_34 : ∃ k : ℕ, Good 34 k := by
  refine ⟨2876013350327109312942684873465717211311689814367113, ?_⟩
  exact good_from_digits [31, 23, 5, 13, 32, 27, 24, 19, 29, 15, 0, 16, 11, 21, 3, 7, 25, 2, 28, 20, 1, 6, 9, 14, 4, 18, 33, 17, 22, 12, 30, 26, 10, 8]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_421
set_option maxRecDepth 12000 in
private theorem good_35 : ∃ k : ℕ, Good 35 k := by
  refine ⟨560122452194435168694803695637080634244506780731576667, ?_⟩
  exact good_from_digits [2, 4, 29, 31, 9, 23, 28, 34, 18, 19, 1, 14, 8, 10, 21, 22, 7, 32, 30, 5, 3, 25, 11, 6, 0, 16, 15, 33, 20, 26, 24, 13, 12, 27, 17]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_422
set_option maxRecDepth 12000 in
private theorem good_36 : ∃ k : ℕ, Good 36 k := by
  refine ⟨18344890345722259291997079626111866406012710206927893065, ?_⟩
  exact good_from_digits [1, 2, 16, 20, 24, 27, 0, 10, 26, 12, 21, 3, 30, 22, 31, 18, 28, 29, 33, 34, 19, 15, 11, 8, 35, 25, 9, 23, 14, 32, 5, 13, 4, 17, 7, 6]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_423
set_option maxRecDepth 12000 in
private theorem good_37 : ∃ k : ℕ, Good 37 k := by
  refine ⟨5679069006342961278472533055615793643920575725723259673682, ?_⟩
  exact good_from_digits [18, 2, 31, 26, 16, 11, 35, 24, 4, 0, 23, 14, 30, 7, 8, 27, 15, 3, 17, 34, 5, 10, 20, 25, 1, 12, 32, 36, 13, 22, 6, 29, 28, 9, 21, 33, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_424
set_option maxRecDepth 12000 in
private theorem good_38 : ∃ k : ℕ, Good 38 k := by
  refine ⟨48709305306713562899596721731507620399132431831196409685227, ?_⟩
  exact good_from_digits [11, 26, 5, 20, 3, 28, 21, 8, 35, 33, 0, 25, 6, 22, 13, 19, 30, 23, 36, 10, 32, 17, 34, 9, 16, 29, 2, 4, 37, 12, 31, 15, 24, 18, 7, 14, 27, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_425
set_option maxRecDepth 12000 in
private theorem good_39 : ∃ k : ℕ, Good 39 k := by
  refine ⟨36640175074738315029984769977578344652078215589851832955438019, ?_⟩
  exact good_from_digits [19, 33, 5, 29, 23, 31, 36, 25, 17, 28, 32, 38, 30, 16, 24, 4, 3, 27, 1, 18, 20, 9, 15, 7, 2, 13, 21, 10, 6, 0, 8, 22, 14, 34, 35, 11, 37, 26, 12]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_426
set_option maxRecDepth 12000 in
private theorem good_40 : ∃ k : ℕ, Good 40 k := by
  refine ⟨4023789154645553999199080706307915698816895184988434772451852917, ?_⟩
  exact good_from_digits [37, 2, 8, 0, 29, 4, 3, 17, 24, 7, 23, 33, 14, 11, 5, 20, 9, 18, 27, 26, 1, 38, 31, 39, 10, 35, 36, 22, 15, 32, 16, 6, 25, 28, 34, 19, 30, 21, 12, 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_427
set_option maxRecDepth 12000 in
private theorem good_41 : ∃ k : ℕ, Good 41 k := by
  refine ⟨650560106224523257018501565135558961642612973940658787594111586420, ?_⟩
  exact good_from_digits [6, 26, 9, 15, 27, 7, 3, 32, 21, 30, 5, 23, 36, 16, 11, 2, 18, 0, 12, 39, 34, 14, 31, 25, 13, 33, 37, 8, 19, 10, 35, 17, 4, 24, 29, 38, 22, 40, 28, 1, 20]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_429
set_option maxRecDepth 12000 in
private theorem good_42 : ∃ k : ℕ, Good 42 k := by
  refine ⟨38316001062394285234024633692043389813842609176822812732471011177113, ?_⟩
  exact good_from_digits [1, 2, 29, 36, 41, 26, 34, 23, 20, 4, 13, 3, 14, 9, 35, 25, 24, 19, 33, 11, 31, 39, 40, 12, 5, 0, 15, 7, 18, 21, 37, 28, 38, 27, 32, 6, 16, 17, 22, 8, 30, 10]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_430
set_option maxRecDepth 12000 in
private theorem good_43 : ∃ k : ℕ, Good 43 k := by
  refine ⟨4338323571487542293388963163486609252325409878401987396658281664904021, ?_⟩
  exact good_from_digits [36, 19, 23, 4, 27, 9, 3, 20, 16, 35, 25, 13, 37, 31, 0, 41, 30, 2, 24, 14, 6, 34, 8, 38, 15, 33, 39, 22, 26, 7, 17, 29, 5, 11, 42, 1, 12, 40, 18, 28, 21, 32, 10]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_432
set_option maxRecDepth 12000 in
private theorem good_44 : ∃ k : ℕ, Good 44 k := by
  refine ⟨1565982553654219380543639622130881516957107567942347770251802909252286713, ?_⟩
  exact good_from_digits [1, 42, 24, 11, 36, 9, 12, 8, 30, 22, 15, 3, 39, 5, 6, 27, 23, 25, 0, 29, 17, 10, 41, 2, 19, 32, 7, 34, 31, 35, 13, 21, 28, 40, 4, 38, 37, 16, 20, 18, 43, 14, 26, 33]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_433
set_option maxRecDepth 12000 in
private theorem good_45 : ∃ k : ℕ, Good 45 k := by
  refine ⟨122484384654901971297642908849134761992241068976695939126085624968244324694, ?_⟩
  exact good_from_digits [34, 38, 8, 16, 43, 18, 41, 0, 4, 15, 20, 32, 30, 19, 27, 7, 31, 11, 21, 42, 5, 35, 10, 6, 36, 28, 1, 26, 3, 44, 40, 29, 24, 12, 14, 25, 17, 37, 13, 33, 23, 2, 39, 9, 22]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_434
set_option maxRecDepth 12000 in
private theorem good_46 : ∃ k : ℕ, Good 46 k := by
  refine ⟨10344199665519032248352149532999387384115163786422820506985344822766148884695, ?_⟩
  exact good_from_digits [43, 2, 0, 4, 7, 8, 18, 9, 16, 21, 42, 25, 33, 34, 28, 10, 13, 14, 40, 6, 26, 22, 30, 1, 44, 45, 41, 38, 37, 27, 36, 29, 24, 3, 20, 12, 11, 17, 35, 32, 31, 5, 39, 19, 23, 15]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_435
set_option maxRecDepth 12000 in
private theorem good_47 : ∃ k : ℕ, Good 47 k := by
  refine ⟨2423507271158622314567510237072890418084293302160252697583557366822958361926647, ?_⟩
  exact good_from_digits [23, 45, 1, 12, 0, 33, 37, 28, 2, 25, 8, 7, 14, 4, 5, 10, 27, 16, 3, 20, 11, 40, 22, 31, 15, 34, 46, 13, 9, 18, 44, 21, 38, 39, 32, 42, 41, 36, 19, 30, 43, 26, 35, 6, 24, 17, 29]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_437
set_option maxRecDepth 12000 in
private theorem good_48 : ∃ k : ℕ, Good 48 k := by
  refine ⟨45602961996626371760757969769416388205841825259284045639163933671136081148551777, ?_⟩
  exact good_from_digits [1, 2, 18, 32, 44, 16, 6, 22, 9, 26, 37, 8, 28, 27, 35, 33, 36, 13, 47, 42, 23, 7, 30, 43, 45, 46, 29, 15, 3, 31, 41, 25, 38, 21, 10, 39, 19, 20, 12, 14, 11, 34, 0, 5, 24, 40, 17, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_438
set_option maxRecDepth 12000 in
private theorem good_49 : ∃ k : ℕ, Good 49 k := by
  refine ⟨16410224946956063867150849537808413479298276047003702084904281341647882564035958424, ?_⟩
  exact good_from_digits [36, 34, 23, 47, 32, 0, 46, 39, 26, 21, 28, 33, 3, 35, 6, 10, 19, 11, 7, 30, 17, 4, 5, 40, 24, 14, 25, 1, 16, 48, 2, 9, 22, 27, 20, 15, 45, 13, 42, 38, 29, 37, 41, 18, 31, 44, 43, 8, 12]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_439
set_option maxRecDepth 12000 in
private theorem good_50 : ∃ k : ℕ, Good 50 k := by
  refine ⟨1046058868189554297356418780032416449986947510278489492537359523133140939662216615539, ?_⟩
  exact good_from_digits [39, 10, 46, 32, 4, 19, 38, 2, 8, 18, 33, 37, 6, 42, 9, 14, 29, 26, 49, 36, 27, 25, 1, 28, 15, 34, 3, 17, 45, 30, 11, 47, 41, 31, 16, 12, 43, 7, 40, 35, 20, 23, 0, 13, 22, 24, 48, 21, 44, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_442
set_option maxRecDepth 12000 in
private theorem good_51 : ∃ k : ℕ, Good 51 k := by
  refine ⟨561368266424571506357694803804966667259681831741470760704054644834683277220483304164025, ?_⟩
  exact good_from_digits [25, 50, 26, 5, 3, 22, 11, 9, 48, 10, 29, 42, 18, 19, 49, 16, 7, 14, 15, 4, 17, 44, 37, 38, 20, 27, 0, 45, 47, 28, 39, 41, 2, 40, 21, 8, 32, 31, 1, 34, 43, 36, 35, 46, 33, 6, 13, 12, 30, 24, 23]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_443
set_option maxRecDepth 12000 in
private theorem good_52 : ∃ k : ℕ, Good 52 k := by
  refine ⟨130047734494612331240168080691149634681091168826081339349774539430747430172137067850949081, ?_⟩
  exact good_from_digits [1, 50, 47, 37, 9, 15, 46, 7, 23, 48, 30, 43, 51, 10, 24, 22, 34, 31, 13, 33, 26, 40, 6, 35, 19, 12, 49, 2, 4, 14, 42, 36, 5, 44, 28, 3, 21, 8, 0, 41, 27, 29, 17, 20, 38, 18, 25, 11, 45, 16, 32, 39]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_444
set_option maxRecDepth 12000 in
private theorem good_53 : ∃ k : ℕ, Good 53 k := by
  refine ⟨15662047102252377534954149218240686251857475650463088227219579510709358447151715005270501978, ?_⟩
  exact good_from_digits [26, 42, 35, 2, 0, 20, 6, 29, 16, 12, 3, 7, 31, 41, 37, 14, 9, 22, 51, 25, 44, 47, 19, 24, 39, 48, 18, 10, 17, 50, 52, 32, 46, 23, 36, 40, 49, 45, 21, 11, 15, 38, 43, 30, 1, 27, 8, 5, 33, 28, 13, 4, 34]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_445
set_option maxRecDepth 12000 in
private theorem good_54 : ∃ k : ℕ, Good 54 k := by
  refine ⟨1169856745776899549164152888176061913074024114343748421820047345224425547842997089034363787637, ?_⟩
  exact good_from_digits [1, 2, 32, 41, 49, 39, 28, 42, 46, 43, 40, 18, 31, 9, 34, 53, 48, 26, 24, 20, 47, 30, 15, 16, 50, 8, 36, 51, 52, 21, 12, 4, 14, 25, 11, 7, 10, 13, 35, 22, 44, 19, 0, 5, 27, 29, 33, 6, 23, 38, 37, 3, 45, 17]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_446
set_option maxRecDepth 12000 in
private theorem good_55 : ∃ k : ℕ, Good 55 k := by
  refine ⟨40025227310516348849578243678669186070473378794066539189867123219075594174551070456174146621659, ?_⟩
  exact good_from_digits [24, 42, 18, 39, 12, 36, 35, 32, 0, 41, 21, 11, 31, 49, 34, 3, 6, 28, 47, 2, 9, 29, 17, 38, 30, 14, 46, 50, 1, 8, 15, 22, 54, 13, 33, 43, 23, 5, 20, 51, 48, 26, 7, 52, 45, 25, 37, 16, 27, 53, 44, 19, 40, 10, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_447
set_option maxRecDepth 12000 in
private theorem good_56 : ∃ k : ℕ, Good 56 k := by
  refine ⟨24248689664984389521329885472655856240700095102882181370080625539338109030607768191901819011512485, ?_⟩
  exact good_from_digits [53, 2, 16, 46, 27, 50, 4, 43, 7, 6, 25, 15, 10, 24, 26, 55, 3, 44, 42, 34, 22, 36, 37, 14, 20, 23, 47, 38, 1, 54, 39, 9, 28, 5, 51, 12, 48, 49, 30, 40, 45, 31, 29, 0, 52, 11, 13, 21, 33, 19, 18, 41, 35, 32, 8, 17]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_448
set_option maxRecDepth 12000 in
private theorem good_57 : ∃ k : ℕ, Good 57 k := by
  refine ⟨2671980014974160849681847031346338592760760871732360645173491348305744563198574144284243435302936028, ?_⟩
  exact good_from_digits [37, 54, 55, 46, 43, 2, 52, 16, 31, 35, 56, 51, 11, 14, 29, 9, 6, 22, 24, 7, 33, 36, 17, 8, 19, 41, 4, 26, 25, 15, 3, 10, 13, 21, 0, 5, 45, 42, 27, 47, 50, 34, 32, 49, 23, 20, 39, 48, 28, 18, 53, 40, 44, 38, 1, 30, 12]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_449
set_option maxRecDepth 12000 in
private theorem good_58 : ∃ k : ℕ, Good 58 k := by
  refine ⟨1195428787796773713331285193196303135169935746731359758498267597292898414455738838570399745780628069567, ?_⟩
  exact good_from_digits [55, 56, 42, 38, 34, 37, 7, 10, 57, 44, 5, 40, 45, 48, 35, 3, 26, 41, 6, 49, 30, 43, 4, 32, 39, 33, 46, 29, 21, 1, 2, 15, 19, 23, 20, 50, 47, 0, 13, 52, 17, 12, 9, 22, 54, 31, 16, 51, 8, 27, 14, 53, 25, 18, 24, 11, 28, 36]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_450
set_option maxRecDepth 12000 in
private theorem good_59 : ∃ k : ℕ, Good 59 k := by
  refine ⟨201099496685891992107488047245310202413787565344323756544387384793145300197042631341066913940350408801469, ?_⟩
  exact good_from_digits [6, 36, 18, 19, 22, 3, 14, 1, 54, 28, 12, 58, 31, 8, 21, 45, 26, 42, 48, 35, 49, 24, 11, 7, 17, 38, 52, 56, 55, 44, 2, 40, 5, 57, 4, 30, 46, 0, 27, 50, 37, 13, 32, 16, 10, 23, 9, 34, 47, 51, 41, 20, 29, 25, 43, 53, 33, 15, 39]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_451
set_option maxRecDepth 12000 in
private theorem good_60 : ∃ k : ℕ, Good 60 k := by
  refine ⟨15014256566648979221820197431075742997739640915586412094806243487343212631343711521071615833856299971233881, ?_⟩
  exact good_from_digits [1, 58, 44, 12, 43, 42, 32, 6, 36, 45, 4, 5, 10, 46, 59, 50, 52, 19, 37, 8, 35, 30, 33, 48, 28, 20, 38, 3, 34, 41, 57, 2, 15, 47, 16, 17, 27, 53, 23, 14, 55, 54, 49, 13, 0, 9, 7, 40, 22, 51, 24, 29, 26, 11, 31, 39, 21, 56, 25, 18]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_452
set_option maxRecDepth 12000 in
private theorem good_61 : ∃ k : ℕ, Good 61 k := by
  refine ⟨6856960018078566276166887476548201940660067582747141711321538340674258978494121249278208687357867147890409230, ?_⟩
  exact good_from_digits [8, 22, 41, 36, 20, 54, 26, 33, 12, 17, 51, 13, 35, 3, 18, 31, 21, 46, 60, 53, 4, 11, 1, 55, 10, 37, 45, 16, 32, 58, 30, 38, 19, 24, 40, 6, 34, 27, 48, 43, 9, 47, 25, 57, 42, 29, 39, 14, 0, 7, 56, 49, 59, 5, 50, 23, 15, 44, 28, 2, 52]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_453
set_option maxRecDepth 12000 in
private theorem good_62 : ∃ k : ℕ, Good 62 k := by
  refine ⟨192053814140850522967685451284963413757087679561934621003285180214460318399524479349686311454755916609784933761, ?_⟩
  exact good_from_digits [41, 20, 24, 46, 3, 5, 60, 22, 30, 43, 16, 2, 13, 4, 52, 61, 10, 42, 7, 49, 44, 26, 29, 6, 36, 11, 47, 21, 38, 34, 28, 33, 37, 15, 58, 56, 1, 39, 31, 18, 45, 59, 48, 57, 9, 0, 51, 19, 54, 12, 17, 35, 32, 55, 25, 50, 14, 40, 23, 27, 53, 8]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_454
set_option maxRecDepth 12000 in
private theorem good_63 : ∃ k : ℕ, Good 63 k := by
  refine ⟨57106461485356714806709236811906541461537739135417993772030287440730037535276486509811835107497853084109082821279, ?_⟩
  exact good_from_digits [5, 52, 10, 1, 18, 19, 4, 48, 46, 20, 24, 29, 17, 49, 7, 56, 53, 12, 11, 28, 22, 23, 54, 21, 62, 2, 32, 3, 27, 25, 31, 26, 36, 61, 44, 43, 58, 14, 16, 42, 38, 33, 45, 13, 55, 6, 9, 50, 51, 34, 40, 39, 8, 41, 0, 60, 30, 59, 35, 37, 57, 47, 15]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_455
set_option maxRecDepth 12000 in
private theorem good_64 : ∃ k : ℕ, Good 64 k := by
  refine ⟨9549299276586292508491089136735269243103495208620851597100202599539408827616092792185874099163170422638548942931543, ?_⟩
  exact good_from_digits [23, 25, 20, 26, 29, 51, 41, 62, 11, 21, 43, 37, 24, 7, 9, 47, 6, 59, 33, 35, 63, 27, 14, 53, 61, 50, 46, 55, 39, 19, 31, 48, 13, 40, 17, 8, 34, 12, 22, 1, 57, 4, 30, 28, 0, 36, 49, 10, 42, 52, 60, 45, 58, 56, 54, 16, 38, 2, 3, 18, 5, 44, 32, 15]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_456
set_option maxRecDepth 12000 in
private theorem good_65 : ∃ k : ℕ, Good 65 k := by
  refine ⟨1065769571433227698294128874410994070821790459985733785628378263190152534079903329392771988273868639934256689322044192, ?_⟩
  exact good_from_digits [7, 19, 22, 45, 12, 46, 36, 51, 25, 23, 58, 40, 59, 15, 44, 0, 60, 29, 3, 53, 33, 34, 48, 56, 50, 9, 43, 37, 38, 2, 57, 63, 54, 17, 42, 18, 28, 13, 39, 41, 6, 24, 5, 49, 20, 64, 4, 35, 61, 11, 31, 30, 16, 8, 14, 55, 21, 27, 26, 62, 32, 47, 52, 1, 10]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_457
set_option maxRecDepth 12000 in
private theorem good_66 : ∃ k : ℕ, Good 66 k := by
  refine ⟨30818004641813714463841074871691466466915052971759938697440408089796182684640478237963540497430870616264571154943616815, ?_⟩
  exact good_from_digits [17, 19, 62, 42, 31, 20, 22, 52, 2, 5, 3, 4, 34, 11, 15, 13, 44, 39, 28, 18, 41, 10, 8, 30, 0, 60, 63, 32, 61, 40, 54, 58, 14, 16, 48, 33, 38, 6, 45, 7, 51, 21, 26, 37, 47, 24, 55, 57, 35, 65, 53, 49, 36, 27, 59, 56, 50, 64, 46, 12, 29, 23, 25, 9, 43, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_458
set_option maxRecDepth 12000 in
private theorem good_67 : ∃ k : ℕ, Good 67 k := by
  refine ⟨32327685387829377943695088133381956240546056209315118234084057187047321395029782632482671212865972853770953525463287598753, ?_⟩
  exact good_from_digits [20, 27, 39, 8, 22, 12, 59, 63, 36, 24, 26, 50, 5, 31, 13, 11, 37, 6, 28, 21, 51, 0, 34, 25, 47, 56, 64, 18, 65, 4, 43, 14, 33, 57, 17, 58, 44, 54, 7, 3, 30, 42, 40, 16, 61, 35, 53, 55, 29, 60, 38, 45, 15, 66, 32, 41, 19, 10, 2, 48, 1, 62, 23, 52, 46, 49, 9]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_459
set_option maxRecDepth 12000 in
private theorem good_68 : ∃ k : ℕ, Good 68 k := by
  refine ⟨30151914734702337016286515543777729912660810527649817418241806889681909493616881161322407698620600488323966925125172239357869, ?_⟩
  exact good_from_digits [53, 14, 12, 36, 46, 33, 37, 0, 38, 15, 44, 51, 48, 42, 39, 5, 18, 63, 2, 45, 10, 7, 26, 32, 59, 66, 11, 40, 13, 6, 9, 20, 24, 64, 3, 55, 31, 21, 34, 30, 67, 29, 52, 23, 16, 19, 25, 28, 62, 49, 4, 65, 22, 57, 60, 41, 35, 8, 1, 56, 27, 54, 61, 58, 47, 43, 17, 50]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_460
set_option maxRecDepth 12000 in
private theorem good_69 : ∃ k : ℕ, Good 69 k := by
  refine ⟨777991690382954319936213464082946364168015493888112949464632554232864556934916838554002366583404194418278320072727642044196514, ?_⟩
  exact good_from_digits [56, 65, 61, 60, 36, 13, 26, 14, 29, 63, 38, 50, 31, 10, 49, 28, 24, 9, 52, 23, 62, 46, 17, 2, 0, 41, 15, 48, 21, 33, 57, 67, 34, 64, 32, 3, 25, 55, 42, 54, 39, 5, 30, 18, 37, 58, 19, 40, 44, 59, 16, 45, 6, 22, 51, 66, 68, 27, 53, 20, 47, 35, 11, 1, 12, 8, 43, 4, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_461
set_option maxRecDepth 12000 in
private theorem good_70 : ∃ k : ℕ, Good 70 k := by
  refine ⟨57315577012600948831096905469478215590098977914011069874045704448001499462653665106979087846565859476031168713870454258072227147, ?_⟩
  exact good_from_digits [67, 14, 39, 15, 9, 24, 46, 32, 29, 7, 0, 17, 59, 1, 4, 19, 51, 5, 12, 34, 28, 43, 66, 56, 22, 6, 61, 11, 48, 38, 44, 42, 36, 20, 16, 53, 30, 54, 60, 45, 23, 37, 40, 62, 69, 52, 10, 68, 65, 50, 18, 64, 57, 35, 41, 26, 3, 13, 47, 63, 8, 58, 21, 31, 25, 27, 33, 49, 55, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_462
set_option maxRecDepth 12000 in
private theorem good_71 : ∃ k : ℕ, Good 71 k := by
  refine ⟨204666662147866111193077239769345593857920135591763633428396415692239318062476972021102896023332001027773527720357531068445252960485, ?_⟩
  exact good_from_digits [18, 32, 21, 42, 6, 3, 70, 37, 48, 50, 54, 58, 36, 68, 47, 39, 51, 1, 63, 30, 29, 62, 56, 57, 55, 65, 66, 53, 61, 60, 43, 46, 44, 25, 11, 35, 38, 49, 28, 64, 67, 0, 33, 22, 20, 16, 12, 34, 2, 23, 31, 19, 69, 7, 40, 41, 8, 14, 13, 15, 5, 4, 17, 9, 10, 27, 24, 26, 45, 59, 52]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_463
set_option maxRecDepth 12000 in
private theorem good_72 : ∃ k : ℕ, Good 72 k := by
  refine ⟨9814687521395112470656657788340447376455824378974904623750228526103660883188017114840615766819799818596380587098522105322704907264081, ?_⟩
  exact good_from_digits [1, 2, 63, 34, 28, 71, 64, 39, 10, 14, 3, 49, 45, 25, 17, 6, 62, 12, 60, 4, 23, 36, 51, 42, 50, 41, 18, 24, 33, 19, 27, 16, 40, 5, 56, 58, 69, 70, 8, 37, 43, 0, 7, 32, 61, 57, 68, 22, 26, 46, 54, 65, 9, 59, 11, 67, 48, 35, 20, 29, 21, 30, 53, 47, 38, 52, 44, 55, 31, 66, 15, 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_464
set_option maxRecDepth 12000 in
private theorem good_73 : ∃ k : ℕ, Good 73 k := by
  refine ⟨5307718648210513619983627878424654545909099436554465028100704959902612818232767436877210851002047620750001333305761057583559695942072196, ?_⟩
  exact good_from_digits [11, 22, 10, 35, 24, 5, 20, 59, 0, 56, 47, 31, 19, 64, 23, 28, 2, 42, 14, 40, 69, 12, 66, 7, 29, 71, 4, 17, 27, 26, 63, 34, 33, 51, 54, 15, 61, 50, 62, 37, 48, 67, 52, 13, 72, 16, 25, 41, 53, 8, 49, 44, 70, 30, 58, 32, 3, 60, 6, 65, 43, 1, 68, 55, 45, 46, 9, 38, 39, 21, 18, 57, 36]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_465
set_option maxRecDepth 12000 in
private theorem good_74 : ∃ k : ℕ, Good 74 k := by
  refine ⟨249068379654309417376686686305886763612802132355360517916829451524179705034996256031308944370199429261598544945945177423214423145569559959, ?_⟩
  exact good_from_digits [67, 54, 72, 65, 9, 41, 16, 45, 21, 10, 27, 34, 60, 61, 59, 38, 42, 33, 66, 71, 0, 55, 68, 51, 36, 49, 23, 25, 11, 70, 58, 4, 43, 47, 29, 57, 53, 19, 26, 1, 20, 52, 63, 46, 39, 13, 12, 14, 35, 31, 40, 7, 2, 73, 18, 5, 22, 37, 24, 50, 48, 62, 3, 15, 69, 30, 32, 64, 17, 28, 44, 6, 56, 8]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_466
set_option maxRecDepth 12000 in
private theorem good_75 : ∃ k : ℕ, Good 75 k := by
  refine ⟨89667202832461960200556585595462949679423424221382951129526349513955594304023694957610867646405085642565222274344555857868701655052934428213, ?_⟩
  exact good_from_digits [38, 59, 42, 44, 19, 74, 50, 21, 45, 52, 49, 35, 72, 11, 41, 6, 56, 28, 13, 3, 64, 62, 66, 60, 34, 65, 54, 48, 1, 23, 31, 4, 47, 69, 57, 67, 37, 32, 16, 30, 55, 0, 24, 53, 29, 22, 25, 39, 2, 63, 33, 68, 18, 46, 61, 71, 10, 12, 8, 14, 40, 9, 20, 26, 73, 51, 43, 70, 27, 5, 17, 7, 36, 58, 15]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_467
set_option maxRecDepth 12000 in
private theorem good_76 : ∃ k : ℕ, Good 76 k := by
  refine ⟨61015833091211547673340551686877383451461622128734330605211203699234887964732414466333306518468372182532641080261318612001137386359188047830075, ?_⟩
  exact good_from_digits [67, 74, 48, 8, 13, 6, 45, 55, 31, 52, 37, 29, 4, 75, 35, 9, 21, 24, 3, 68, 70, 19, 49, 65, 63, 57, 59, 32, 11, 39, 47, 58, 60, 42, 41, 2, 22, 50, 25, 14, 62, 69, 30, 20, 44, 23, 38, 46, 71, 0, 40, 66, 54, 51, 72, 7, 5, 56, 26, 10, 12, 18, 16, 43, 64, 36, 28, 17, 15, 33, 34, 73, 61, 27, 1, 53]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_468
set_option maxRecDepth 12000 in
private theorem good_77 : ∃ k : ℕ, Good 77 k := by
  refine ⟨11755931381203664590528383694366610630711814613232202128804426504709227494775848543357658536937002805537068142838632293077864303692456810200327658, ?_⟩
  exact good_from_digits [58, 27, 17, 52, 3, 44, 37, 12, 43, 0, 70, 48, 23, 5, 8, 11, 16, 29, 4, 31, 74, 55, 61, 50, 41, 36, 56, 19, 22, 51, 1, 66, 63, 7, 62, 30, 42, 38, 67, 9, 24, 73, 32, 39, 64, 33, 76, 6, 28, 53, 71, 68, 65, 60, 47, 72, 45, 2, 21, 15, 26, 35, 40, 20, 57, 54, 25, 75, 10, 13, 69, 14, 46, 34, 18, 59, 49]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_469
set_option maxRecDepth 12000 in
private theorem good_78 : ∃ k : ℕ, Good 78 k := by
  refine ⟨2854394788932670821192720750149510587259485473809409257725508732981961774106690820663145206504307619942311864781313224445105075263462155390189674057, ?_⟩
  exact good_from_digits [11, 35, 19, 7, 66, 15, 57, 21, 25, 63, 1, 71, 49, 41, 26, 13, 65, 43, 2, 33, 54, 30, 31, 16, 37, 18, 9, 77, 55, 53, 39, 5, 67, 45, 29, 60, 69, 50, 62, 42, 3, 4, 20, 56, 52, 14, 76, 6, 28, 36, 51, 64, 12, 34, 75, 44, 23, 47, 46, 61, 40, 59, 68, 0, 22, 24, 38, 72, 10, 32, 48, 17, 74, 70, 73, 27, 8, 58]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_470
set_option maxRecDepth 12000 in
private theorem good_79 : ∃ k : ℕ, Good 79 k := by
  refine ⟨188923789735886534564944137461452597785054958467078332048418523273923661990076899733389253398132228765332682250041626919456333765908249939331535016039, ?_⟩
  exact good_from_digits [67, 36, 27, 60, 42, 51, 3, 13, 72, 47, 8, 63, 44, 66, 14, 32, 35, 45, 10, 5, 77, 54, 4, 59, 2, 22, 28, 49, 62, 25, 41, 61, 38, 0, 48, 23, 39, 52, 71, 75, 26, 7, 57, 65, 6, 31, 70, 15, 34, 12, 64, 46, 43, 33, 68, 73, 1, 24, 74, 19, 76, 56, 50, 29, 16, 53, 37, 17, 40, 78, 30, 55, 11, 69, 58, 21, 9, 20, 18]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_471
set_option maxRecDepth 12000 in
private theorem good_80 : ∃ k : ℕ, Good 80 k := by
  refine ⟨112430634738787847518347172223034779297278100208354030464112377230328590569178355228096641014787341963075308330397891923909302393246282149742720323270637, ?_⟩
  exact good_from_digits [77, 2, 31, 71, 12, 64, 60, 57, 58, 4, 16, 14, 17, 79, 23, 26, 6, 34, 33, 51, 68, 66, 32, 74, 54, 10, 52, 42, 30, 18, 59, 76, 24, 38, 40, 70, 44, 36, 7, 29, 1, 78, 48, 8, 67, 15, 19, 22, 21, 75, 63, 65, 62, 0, 56, 53, 73, 45, 46, 28, 11, 13, 47, 5, 25, 69, 27, 37, 49, 61, 20, 3, 55, 41, 39, 9, 35, 43, 72, 50]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_472
set_option maxRecDepth 12000 in
private theorem good_81 : ∃ k : ℕ, Good 81 k := by
  refine ⟨19280781426526295757471515217318860257044928233050672280386742083069120884857811196167246610786463179200137464821249970479844095984494110163783321201328040, ?_⟩
  exact good_from_digits [17, 32, 73, 15, 64, 70, 4, 25, 41, 12, 23, 62, 37, 72, 34, 71, 21, 1, 78, 28, 60, 51, 56, 26, 6, 5, 13, 47, 36, 35, 19, 50, 53, 80, 38, 22, 66, 11, 3, 49, 63, 48, 7, 65, 16, 10, 76, 55, 39, 68, 57, 18, 43, 8, 46, 9, 59, 79, 2, 52, 20, 29, 24, 54, 74, 75, 67, 33, 44, 45, 61, 30, 27, 0, 42, 58, 14, 69, 77, 31, 40]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_473
set_option maxRecDepth 12000 in
private theorem good_82 : ∃ k : ℕ, Good 82 k := by
  refine ⟨6639847069490424052925460027341987953948519851560329124344135186562320035342857338009246602685127512021384370998295118833454626659422869209695487091042361543, ?_⟩
  exact good_from_digits [79, 2, 75, 67, 53, 60, 29, 57, 72, 47, 23, 70, 66, 51, 77, 33, 36, 17, 73, 20, 54, 76, 56, 38, 81, 3, 50, 16, 12, 26, 41, 68, 59, 74, 32, 42, 71, 19, 37, 35, 18, 1, 80, 6, 14, 28, 21, 52, 24, 9, 34, 58, 11, 15, 30, 4, 48, 45, 64, 8, 61, 27, 5, 25, 43, 0, 78, 31, 65, 69, 55, 40, 13, 22, 7, 49, 39, 10, 62, 44, 46, 63]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_474
set_option maxRecDepth 12000 in
private theorem good_83 : ∃ k : ℕ, Good 83 k := by
  refine ⟨503226986670111999920845046910290381442785166911105871702831839401990517316932615838790294760647974743030900897196051902810902149187061046009284067498638755241, ?_⟩
  exact good_from_digits [13, 29, 53, 82, 64, 11, 14, 36, 5, 16, 57, 1, 60, 27, 40, 31, 34, 6, 4, 24, 33, 47, 79, 43, 63, 37, 28, 59, 17, 20, 10, 74, 50, 44, 2, 15, 56, 12, 73, 30, 41, 75, 7, 0, 18, 71, 68, 46, 77, 66, 25, 81, 22, 55, 42, 51, 48, 76, 78, 58, 49, 35, 3, 39, 19, 45, 54, 23, 65, 62, 72, 8, 32, 38, 80, 67, 26, 70, 9, 52, 69, 61, 21]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_475
set_option maxRecDepth 12000 in
private theorem good_84 : ∃ k : ℕ, Good 84 k := by
  refine ⟨311421810627276667644111147297698983311052952396031422637213604646917479870771366823445854243310806614403561568526050171048466986044409224653695647658600297857513, ?_⟩
  exact good_from_digits [1, 82, 80, 36, 17, 5, 29, 37, 61, 58, 31, 64, 28, 32, 71, 69, 9, 65, 6, 30, 4, 40, 45, 13, 56, 75, 72, 76, 34, 42, 44, 68, 20, 73, 59, 62, 48, 26, 33, 67, 83, 23, 81, 2, 3, 47, 66, 78, 54, 46, 22, 25, 52, 19, 55, 51, 12, 14, 74, 18, 77, 53, 79, 43, 38, 70, 27, 8, 11, 7, 49, 41, 39, 15, 63, 10, 24, 21, 35, 57, 50, 16, 0, 60]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_476
set_option maxRecDepth 12000 in
private theorem good_85 : ∃ k : ℕ, Good 85 k := by
  refine ⟨85312515188906517736972626493537895738618837906851179910260008113916358719598166261648951835017415612603783836955105931945064121966706612561347491355464327939867002, ?_⟩
  exact good_from_digits [42, 76, 50, 3, 11, 52, 2, 9, 83, 17, 53, 37, 62, 54, 33, 23, 84, 29, 40, 46, 41, 5, 21, 69, 39, 77, 20, 78, 57, 59, 14, 10, 48, 19, 4, 66, 13, 60, 28, 26, 68, 49, 12, 8, 34, 81, 73, 32, 82, 75, 1, 67, 31, 47, 22, 30, 51, 61, 0, 55, 44, 38, 43, 79, 63, 15, 45, 7, 64, 6, 27, 25, 70, 74, 36, 65, 80, 18, 71, 24, 56, 58, 16, 35, 72]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_477
set_option maxRecDepth 12000 in
private theorem good_86 : ∃ k : ℕ, Good 86 k := by
  refine ⟨7775272525772007321241221440101903104106408676743112363756172571713695557912745880757292799399402128853872782810310859657330482800935694222868638478517298241498466335, ?_⟩
  exact good_from_digits [83, 2, 20, 36, 37, 53, 85, 9, 47, 16, 61, 75, 5, 82, 18, 4, 44, 45, 26, 56, 33, 17, 73, 6, 71, 22, 54, 46, 74, 25, 78, 27, 50, 21, 77, 70, 30, 42, 34, 19, 13, 23, 57, 1, 84, 65, 49, 48, 32, 0, 76, 38, 69, 24, 10, 80, 3, 67, 81, 41, 40, 59, 29, 52, 68, 12, 79, 14, 63, 31, 39, 11, 60, 7, 58, 35, 64, 8, 15, 55, 43, 51, 66, 72, 62, 28]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_478
set_option maxRecDepth 12000 in
private theorem good_87 : ∃ k : ℕ, Good 87 k := by
  refine ⟨458266347844179078764766055114824997572534554986534982771545418498420685334607243942982825785196973705904186221056706943029684172072788885840824611444632361924067596587, ?_⟩
  exact good_from_digits [43, 70, 62, 68, 55, 2, 53, 26, 74, 75, 28, 52, 29, 4, 9, 37, 64, 72, 39, 44, 66, 80, 45, 69, 56, 67, 8, 85, 36, 81, 63, 65, 10, 15, 0, 61, 54, 46, 83, 38, 51, 59, 13, 79, 16, 18, 31, 84, 33, 60, 12, 11, 58, 34, 57, 82, 77, 49, 22, 14, 47, 42, 20, 6, 41, 17, 30, 19, 78, 1, 50, 5, 23, 21, 76, 71, 86, 25, 32, 40, 3, 48, 35, 27, 73, 24, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_479
set_option maxRecDepth 12000 in
private theorem good_88 : ∃ k : ℕ, Good 88 k := by
  refine ⟨801234634554167636533094858814227038509143802387072677981499943913936990784561656121403023096190503288907394470496926558065807167939024069468694144499691526280793323492017, ?_⟩
  exact good_from_digits [1, 2, 0, 27, 41, 28, 53, 61, 3, 6, 23, 16, 77, 82, 44, 58, 37, 69, 7, 12, 38, 30, 40, 63, 8, 51, 66, 56, 14, 45, 65, 11, 67, 13, 19, 9, 39, 70, 25, 55, 35, 83, 72, 33, 85, 86, 87, 60, 46, 59, 34, 26, 84, 81, 64, 71, 10, 5, 43, 29, 50, 18, 80, 75, 49, 57, 47, 24, 79, 36, 21, 31, 73, 42, 22, 76, 20, 74, 68, 78, 48, 17, 62, 32, 52, 4, 15, 54]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_480
set_option maxRecDepth 12000 in
private theorem good_89 : ∃ k : ℕ, Good 89 k := by
  refine ⟨92639225300043004486901454356442260553789740686816541167606229756722970436711624691457375927383598791383181669290333616109653951546746414078847104096649061170169055720986828, ?_⟩
  exact good_from_digits [32, 86, 59, 51, 72, 33, 79, 36, 15, 30, 84, 21, 74, 10, 68, 41, 65, 38, 53, 19, 57, 40, 11, 82, 75, 61, 46, 87, 76, 81, 34, 25, 64, 39, 60, 70, 8, 3, 45, 88, 22, 5, 71, 56, 62, 2, 37, 16, 55, 9, 52, 73, 58, 4, 67, 14, 78, 20, 47, 23, 50, 35, 69, 31, 48, 77, 6, 13, 27, 42, 1, 12, 7, 54, 63, 24, 49, 28, 18, 80, 85, 43, 0, 66, 83, 17, 44, 29, 26]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_481
set_option maxRecDepth 12000 in
private theorem good_90 : ∃ k : ℕ, Good 90 k := by
  refine ⟨59344245843223208599873146031097504599205989859646592260512828745681260043042236693329462096617670445790000879511796288041244872353863933870811229616634722204086834224506291413, ?_⟩
  exact good_from_digits [73, 36, 81, 88, 58, 79, 19, 53, 12, 32, 67, 47, 56, 17, 6, 26, 30, 45, 3, 89, 85, 71, 27, 35, 64, 80, 24, 82, 37, 43, 76, 14, 55, 39, 60, 51, 5, 41, 77, 74, 40, 22, 42, 66, 72, 20, 16, 8, 21, 31, 23, 2, 83, 63, 59, 44, 86, 0, 4, 18, 62, 54, 25, 9, 65, 7, 52, 46, 13, 75, 34, 50, 29, 38, 84, 48, 28, 69, 57, 68, 78, 33, 87, 15, 61, 49, 1, 11, 10, 70]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_482
set_option maxRecDepth 12000 in
private theorem good_91 : ∃ k : ℕ, Good 91 k := by
  refine ⟨13028976934109334369693943321448628170289523381301908928251234553497888743579842711236648368826071836024350030129416856977908305662250991556891780428446856148832451014690560787395, ?_⟩
  exact good_from_digits [45, 33, 64, 43, 89, 56, 44, 32, 81, 69, 41, 90, 3, 39, 74, 22, 13, 10, 8, 5, 65, 88, 75, 67, 84, 52, 71, 37, 76, 48, 29, 20, 50, 72, 62, 83, 73, 86, 78, 59, 60, 11, 55, 54, 66, 27, 57, 26, 47, 1, 34, 46, 58, 9, 21, 49, 0, 87, 51, 16, 68, 77, 80, 82, 85, 25, 2, 15, 23, 6, 38, 19, 53, 14, 42, 61, 70, 40, 18, 28, 7, 17, 4, 12, 31, 30, 79, 35, 36, 24, 63]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_483
set_option maxRecDepth 12000 in
private theorem good_92 : ∃ k : ℕ, Good 92 k := by
  refine ⟨3172968001154009907125858312398970172457012251678629762910683047684159467552530845862644797016042490153230964995048426555464434414235101689965324895598454036964231002816458582278231, ?_⟩
  exact good_from_digits [63, 34, 14, 28, 24, 21, 13, 81, 58, 50, 48, 66, 59, 5, 51, 82, 54, 85, 12, 88, 27, 87, 31, 42, 0, 53, 11, 2, 76, 52, 75, 26, 35, 18, 46, 36, 47, 83, 74, 61, 23, 71, 69, 7, 90, 72, 19, 1, 67, 70, 78, 10, 33, 41, 43, 25, 32, 86, 40, 9, 37, 6, 79, 3, 64, 4, 60, 49, 91, 38, 80, 89, 15, 39, 16, 65, 56, 73, 45, 55, 44, 8, 17, 30, 68, 20, 22, 84, 29, 77, 57, 62]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_484
set_option maxRecDepth 12000 in
private theorem good_93 : ∃ k : ℕ, Good 93 k := by
  refine ⟨666631742839126801904826688315270789195905974197612179763675993916087185931606220290980309396067772585636158147637238636338452996205113671228146363224292618164796544958580954458313646, ?_⟩
  exact good_from_digits [67, 90, 80, 2, 12, 88, 34, 30, 65, 16, 35, 18, 63, 91, 89, 53, 50, 33, 20, 11, 0, 49, 17, 31, 45, 55, 23, 19, 15, 70, 79, 10, 32, 78, 71, 41, 84, 85, 24, 66, 38, 5, 48, 56, 46, 86, 40, 6, 28, 4, 58, 62, 27, 76, 57, 74, 29, 1, 3, 39, 42, 59, 72, 81, 92, 43, 75, 61, 47, 37, 69, 73, 77, 22, 13, 82, 60, 14, 21, 51, 8, 7, 68, 26, 54, 87, 44, 36, 25, 9, 64, 83, 52]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_485
set_option maxRecDepth 12000 in
private theorem good_94 : ∃ k : ℕ, Good 94 k := by
  refine ⟨124126420231572843729191458511812218166700379152882340295822788341673674466050435874704101913085819785498441613585416303752433260165314675230162844926878246830181326812628982359975913383, ?_⟩
  exact good_from_digits [41, 83, 79, 43, 92, 7, 15, 49, 50, 53, 34, 73, 84, 91, 80, 72, 29, 3, 76, 85, 74, 31, 51, 22, 6, 25, 70, 58, 81, 65, 24, 47, 60, 82, 88, 48, 61, 55, 37, 57, 0, 4, 78, 86, 44, 66, 54, 75, 52, 30, 27, 1, 59, 20, 9, 2, 13, 21, 64, 90, 17, 8, 19, 62, 42, 71, 87, 68, 23, 35, 12, 28, 69, 46, 33, 11, 5, 45, 32, 38, 56, 36, 93, 89, 67, 18, 63, 77, 40, 10, 26, 14, 16, 39]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_486
set_option maxRecDepth 12000 in
private theorem good_95 : ∃ k : ℕ, Good 95 k := by
  refine ⟨50099645504136210559838374825217309307698880413775424023823835772656135265186136168166798691692327630293866348299995052251459071084524378569952299310967599667596028075602330849420898821969, ?_⟩
  exact good_from_digits [74, 36, 79, 16, 15, 34, 40, 91, 93, 27, 22, 49, 56, 28, 53, 69, 81, 90, 70, 37, 44, 88, 8, 7, 63, 5, 94, 11, 18, 64, 85, 73, 51, 14, 42, 35, 48, 65, 39, 10, 26, 82, 23, 2, 33, 20, 78, 77, 58, 17, 60, 54, 3, 1, 67, 72, 45, 38, 66, 41, 25, 13, 4, 24, 57, 50, 6, 86, 87, 31, 89, 0, 83, 76, 30, 9, 21, 43, 80, 52, 59, 46, 29, 55, 84, 68, 12, 71, 92, 61, 47, 75, 32, 19, 62]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_487
set_option maxRecDepth 12000 in
private theorem good_96 : ∃ k : ℕ, Good 96 k := by
  refine ⟨7806904285280972236163492537081334914120243596586159577590306408798250072060506444098713147924473705032138824117596944979737948662878051505213033220107571785472988711560450136647059343460545, ?_⟩
  exact good_from_digits [1, 2, 34, 80, 85, 36, 6, 63, 79, 55, 41, 4, 42, 65, 26, 51, 23, 74, 8, 33, 66, 81, 3, 11, 52, 38, 31, 7, 13, 45, 39, 20, 71, 47, 9, 46, 95, 77, 28, 17, 83, 22, 76, 90, 35, 68, 25, 58, 93, 94, 61, 15, 10, 59, 89, 32, 16, 40, 54, 91, 53, 30, 69, 44, 72, 21, 87, 62, 29, 14, 92, 84, 43, 57, 64, 88, 82, 50, 56, 75, 24, 48, 86, 49, 0, 18, 67, 78, 12, 73, 19, 5, 60, 27, 70, 37]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_488
set_option maxRecDepth 12000 in
private theorem good_97 : ∃ k : ℕ, Good 97 k := by
  refine ⟨447647748677509095738888935221384947465371231090664736063382605121823270926433012858033819759177438753272287606551714453607832293379358369272878266062299859786482801948663174139114180311948848, ?_⟩
  exact good_from_digits [88, 89, 60, 66, 35, 52, 21, 23, 74, 92, 39, 50, 5, 86, 26, 45, 43, 11, 77, 72, 96, 38, 20, 54, 1, 56, 78, 65, 80, 82, 2, 67, 47, 34, 27, 68, 17, 13, 55, 15, 12, 87, 63, 71, 90, 3, 59, 64, 48, 7, 36, 30, 61, 44, 75, 73, 22, 4, 57, 46, 91, 10, 70, 51, 53, 85, 19, 24, 0, 58, 76, 42, 95, 40, 18, 31, 16, 14, 94, 29, 49, 62, 69, 28, 79, 83, 41, 81, 84, 9, 33, 25, 6, 93, 37, 32, 8]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_489
set_option maxRecDepth 12000 in
private theorem good_98 : ∃ k : ℕ, Good 98 k := by
  refine ⟨1115802521782508566482909118376232735216038781000489518324249957250962135143674832743525051914915483987266922376459289236106012072282817864702453407162649358640682584354068785131047550009697632987, ?_⟩
  exact good_from_digits [87, 8, 21, 26, 27, 25, 20, 42, 73, 90, 0, 15, 5, 35, 93, 95, 88, 83, 45, 3, 43, 59, 78, 32, 29, 91, 80, 85, 22, 64, 69, 1, 51, 61, 66, 81, 47, 34, 48, 67, 44, 41, 11, 74, 57, 37, 84, 58, 89, 10, 76, 71, 70, 72, 77, 55, 24, 7, 97, 82, 92, 62, 4, 2, 9, 14, 52, 94, 54, 38, 19, 65, 68, 6, 17, 12, 75, 33, 28, 96, 46, 36, 31, 16, 50, 63, 49, 30, 53, 56, 86, 23, 40, 60, 13, 39, 18, 79]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_490
set_option maxRecDepth 12000 in
private theorem good_99 : ∃ k : ℕ, Good 99 k := by
  refine ⟨105808392316631183153784794704483214350032681202229005587853862125525125723308353118780273033577937404381327048490549875860943970887486706494802629460177076486465590083901698611121759344960635633429, ?_⟩
  exact good_from_digits [70, 63, 67, 43, 82, 52, 18, 94, 68, 71, 87, 10, 24, 5, 14, 61, 69, 25, 41, 51, 40, 33, 75, 21, 60, 7, 79, 22, 13, 48, 86, 26, 97, 45, 62, 83, 89, 8, 92, 54, 20, 0, 95, 59, 34, 42, 2, 17, 66, 49, 35, 31, 55, 16, 46, 80, 4, 30, 27, 11, 88, 74, 93, 84, 37, 29, 73, 57, 47, 58, 65, 23, 77, 38, 91, 19, 76, 85, 50, 12, 72, 1, 53, 36, 15, 9, 90, 6, 44, 78, 98, 3, 39, 64, 56, 96, 81, 32, 28]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_491
set_option maxRecDepth 12000 in
private theorem good_100 : ∃ k : ℕ, Good 100 k := by
  refine ⟨12558346410575132803350110307311932118570829026080378256990479334549843176743607529022518561403234164465589424867196649889692688067881429170973919621743009520665450156823256392470977481438596753277287, ?_⟩
  exact good_from_digits [87, 72, 27, 53, 67, 59, 38, 14, 48, 77, 9, 47, 92, 63, 25, 23, 68, 15, 50, 54, 66, 20, 95, 0, 43, 17, 62, 19, 39, 97, 70, 91, 42, 81, 78, 6, 88, 26, 69, 89, 98, 64, 96, 71, 86, 24, 94, 58, 65, 44, 16, 34, 32, 40, 61, 85, 51, 22, 90, 52, 7, 36, 74, 76, 31, 84, 49, 45, 33, 79, 4, 99, 56, 82, 37, 80, 60, 2, 29, 8, 57, 18, 21, 93, 11, 73, 30, 10, 1, 35, 3, 28, 13, 75, 5, 41, 46, 83, 55, 12]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_492

end PandigitalPrime

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a380386_R1.H1 := by
  intro n hupper hlower
  interval_cases n
  · exact PandigitalPrime.good_2
  · exact PandigitalPrime.good_3
  · exact PandigitalPrime.good_4
  · exact PandigitalPrime.good_5
  · exact PandigitalPrime.good_6
  · exact PandigitalPrime.good_7
  · exact PandigitalPrime.good_8
  · exact PandigitalPrime.good_9
  · exact PandigitalPrime.good_10
  · exact PandigitalPrime.good_11
  · exact PandigitalPrime.good_12
  · exact PandigitalPrime.good_13
  · exact PandigitalPrime.good_14
  · exact PandigitalPrime.good_15
  · exact PandigitalPrime.good_16
  · exact PandigitalPrime.good_17
  · exact PandigitalPrime.good_18
  · exact PandigitalPrime.good_19
  · exact PandigitalPrime.good_20
  · exact PandigitalPrime.good_21
  · exact PandigitalPrime.good_22
  · exact PandigitalPrime.good_23
  · exact PandigitalPrime.good_24
  · exact PandigitalPrime.good_25
  · exact PandigitalPrime.good_26
  · exact PandigitalPrime.good_27
  · exact PandigitalPrime.good_28
  · exact PandigitalPrime.good_29
  · exact PandigitalPrime.good_30
  · exact PandigitalPrime.good_31
  · exact PandigitalPrime.good_32
  · exact PandigitalPrime.good_33
  · exact PandigitalPrime.good_34
  · exact PandigitalPrime.good_35
  · exact PandigitalPrime.good_36
  · exact PandigitalPrime.good_37
  · exact PandigitalPrime.good_38
  · exact PandigitalPrime.good_39
  · exact PandigitalPrime.good_40
  · exact PandigitalPrime.good_41
  · exact PandigitalPrime.good_42
  · exact PandigitalPrime.good_43
  · exact PandigitalPrime.good_44
  · exact PandigitalPrime.good_45
  · exact PandigitalPrime.good_46
  · exact PandigitalPrime.good_47
  · exact PandigitalPrime.good_48
  · exact PandigitalPrime.good_49
  · exact PandigitalPrime.good_50
  · exact PandigitalPrime.good_51
  · exact PandigitalPrime.good_52
  · exact PandigitalPrime.good_53
  · exact PandigitalPrime.good_54
  · exact PandigitalPrime.good_55
  · exact PandigitalPrime.good_56
  · exact PandigitalPrime.good_57
  · exact PandigitalPrime.good_58
  · exact PandigitalPrime.good_59
  · exact PandigitalPrime.good_60
  · exact PandigitalPrime.good_61
  · exact PandigitalPrime.good_62
  · exact PandigitalPrime.good_63
  · exact PandigitalPrime.good_64
  · exact PandigitalPrime.good_65
  · exact PandigitalPrime.good_66
  · exact PandigitalPrime.good_67
  · exact PandigitalPrime.good_68
  · exact PandigitalPrime.good_69
  · exact PandigitalPrime.good_70
  · exact PandigitalPrime.good_71
  · exact PandigitalPrime.good_72
  · exact PandigitalPrime.good_73
  · exact PandigitalPrime.good_74
  · exact PandigitalPrime.good_75
  · exact PandigitalPrime.good_76
  · exact PandigitalPrime.good_77
  · exact PandigitalPrime.good_78
  · exact PandigitalPrime.good_79
  · exact PandigitalPrime.good_80
  · exact PandigitalPrime.good_81
  · exact PandigitalPrime.good_82
  · exact PandigitalPrime.good_83
  · exact PandigitalPrime.good_84
  · exact PandigitalPrime.good_85
  · exact PandigitalPrime.good_86
  · exact PandigitalPrime.good_87
  · exact PandigitalPrime.good_88
  · exact PandigitalPrime.good_89
  · exact PandigitalPrime.good_90
  · exact PandigitalPrime.good_91
  · exact PandigitalPrime.good_92
  · exact PandigitalPrime.good_93
  · exact PandigitalPrime.good_94
  · exact PandigitalPrime.good_95
  · exact PandigitalPrime.good_96
  · exact PandigitalPrime.good_97
  · exact PandigitalPrime.good_98
  · exact PandigitalPrime.good_99
  · exact PandigitalPrime.good_100

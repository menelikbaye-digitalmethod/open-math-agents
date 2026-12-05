import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1

/-!
# A bounded third repeated prime in the linear 19-supplier branch

Every candidate has three distinct repeated odd prime divisors. The designated
19-supplier z is at least 37657, a prime divisor of a Fermat number is at
least 65537, and a third repeated prime is below 26210 times the number of
remaining repeated primes. If the dyadic valuation of z+1 is even, the same
third prime satisfies the sharper coefficient 16736.

The Fermat seed follows @dongchris's repeated_dyadic_seed lemma in the 991/1783 branch.
This proof uses @cbastean's PR #48057, the thick 991-and-1783 case of PR #6451,
and the parity/source arguments of @kumagi in PR #72898. The specialization
of the weight estimates from #6451 is included because the permitted import
is the direct parent of this reduction.
-/

/- Three distinct repeated prime factors in the linear nineteen-supplier case. -/

/- A prime congruent to two modulo three that divides a Fermat number of
index at least four lies outside the interval [2100,65536]. -/

namespace OMA.Linear19FermatFloor

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem residues : ∀ j : Fin 683,
    2100 ≤ 96*j.val+65 → 96*j.val+65<65537 → 2^32768%(96*j.val+65)≠1 := by
  decide +kernel

theorem floor {r k : ℕ} (pr : r.Prime) (lo : 2100≤r) (res : r%3=2)
    (four : 4≤k) (hit : r∣2^(2^k)+1) : 65537≤r := by
  by_contra! hi
  obtain ⟨b,hb⟩ := Nat.pow_pow_add_primeFactors_one_lt pr (by omega) hit
  have div : 2^(k+1)∣r-1 := ⟨b,by rw [hb,Nat.add_sub_cancel,Nat.mul_comm]⟩
  have small := Nat.le_of_dvd (by omega : 0<r-1) div
  have kup : k+1≤15 := by
    by_contra! no
    have larger := Nat.pow_le_pow_right (by decide : 0<2) no
    change 65536≤2^(k+1) at larger
    omega
  have d32 : 32∣r-1 := (Nat.pow_dvd_pow 2 (show 5≤k+1 by omega)).trans div
  obtain ⟨j,hj⟩ : ∃j : Fin 683,r=96*j.val+65 := by
    refine ⟨⟨r/96,by omega⟩,?_⟩
    dsimp
    omega
  have neg : (2:ZMod r)^(2^k) = -1 := by
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    push_cast at eq
    linear_combination eq
  have one : (2:ZMod r)^(2^(k+1))=1 := by
    rw [pow_succ,pow_mul,neg]
    ring
  obtain ⟨i,ix⟩ := Nat.pow_dvd_pow 2 kup
  have cap : (2:ZMod r)^32768=1 := by
    change (2:ZMod r)^(2^15)=1
    rw [ix,pow_mul,one,one_pow]
  have fin : 2^32768%r=1 := by
    have mod := (ZMod.natCast_eq_natCast_iff' (2^32768) 1 r).mp (by simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using cap)
    simpa only [Nat.mod_eq_of_lt (show 1<r by omega)] using mod
  exact residues j (hj ▸ lo) (hj ▸ hi) (hj ▸ fin)

end OMA.Linear19FermatFloor

/- A unique repeated prime congruent to two modulo three occurs with odd
valuation in the Fermat factor of the binary shift. -/

open Finset

namespace OMA.Linear19UniqueFermat

private theorem odd_factor {m : ℕ} (two : m%3=2) :
    ∃q∈m.primeFactors, q%3=2 ∧ Odd (m.factorization q) := by
  by_contra! no
  have one : ∀q∈m.primeFactors, q^m.factorization q ≡ 1 [MOD 3] := by
    intro q hq
    have n0 : q%3≠0 := by
      intro h
      have d := (Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hq)
      omega
    by_cases h : q%3=1
    · have eq : q ≡ 1 [MOD 3] := h
      simpa using eq.pow (m.factorization q)
    · have q2 : q%3=2 := by omega
      have eq : q ≡ 2 [MOD 3] := q2
      obtain ⟨t,ht⟩ := Nat.not_odd_iff_even.mp (no q hq q2)
      have sq : q^2 ≡ 1 [MOD 3] := (eq.pow 2).trans (by decide)
      rw [ht,←two_mul,pow_mul]
      simpa using sq.pow t
  have prod := Nat.ModEq.prod one
  rw [←Nat.prod_primeFactors_pow_factorization (by omega : m≠0)] at prod
  have m1 : m%3=1 := by simpa [Nat.ModEq] using prod
  omega

theorem exists_seed {n a : ℕ} {S : Finset ℕ} (hn : 0<n) (ha : 0<a) (h16 : 16∣a)
    (binary : 2^a+1∣2*n)
    (res : ∀p∈n.primeFactors,p≠2 → p≠3 → p≠5 → p∉S → p%3=1)
    : let k := padicValNat 2 a
      4≤k ∧ ∃r∈S, r.Prime ∧ r%3=2 ∧ r∣2^(2^k)+1 ∧ Odd ((2^(2^k)+1).factorization r) := by
  let k := padicValNat 2 a
  change 4≤k ∧ ∃r∈S, r.Prime ∧ r%3=2 ∧ r∣2^(2^k)+1 ∧ Odd ((2^(2^k)+1).factorization r)
  have k4 : 4≤k := (padicValNat_dvd_iff_le (p:=2) ha.ne').mp h16
  let t := a.divMaxPow 2
  have odd : Odd t := Nat.not_even_iff_odd.mp (fun h =>
    Nat.not_dvd_divMaxPow (by decide : 1<2) ha.ne' (even_iff_two_dvd.mp h))
  have split : 2^k*t=a := Nat.pow_padicValNat_mul_divMaxPow 2 a
  have lift : 2^(2^k)+1 ∣ 2^a+1 := by
    have d := odd.nat_add_dvd_pow_add_pow (2^(2^k)) 1
    rw [one_pow,←pow_mul,split] at d
    exact d
  obtain ⟨j,hj⟩ := (pow_dvd_pow 2 (show 2≤k by omega))
  have h3 : 2^(2^k)+1 ≡ 2 [MOD 3] := by
    rw [hj,pow_mul]
    simpa using (((by decide : 2^2^2 ≡ 1 [MOD 3]).pow j).add (Nat.ModEq.refl 1))
  have h5 : 2^(2^k)+1 ≡ 2 [MOD 5] := by
    rw [hj,pow_mul]
    simpa using (((by decide : 2^2^2 ≡ 1 [MOD 5]).pow j).add (Nat.ModEq.refl 1))
  obtain ⟨p,mem,p3,ep⟩ := odd_factor h3
  have prime := Nat.prime_of_mem_primeFactors mem
  have div := Nat.dvd_of_mem_primeFactors mem
  have p2 : p≠2 := by
    rintro rfl
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right
      (dvd_pow_self 2 (by positivity : 2^k≠0))).mp div)
  have not5 : p≠5 := by
    rintro rfl
    have zero := Nat.modEq_zero_iff_dvd.mpr div
    exact (by decide : ¬(2 ≡ 0 [MOD 5])) (h5.symm.trans zero)
  have pn : p∣n := (prime.dvd_mul.mp ((div.trans lift).trans binary)).resolve_left
    (fun d => p2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d))
  have ps : p∈S := by
    by_contra out
    have := res p (Nat.mem_primeFactors.mpr ⟨prime,pn,hn.ne'⟩) p2 (by omega) not5 out
    omega
  exact ⟨k4,p,ps,prime,p3,div,ep⟩

theorem exact_seed {n a r : ℕ} {S : Finset ℕ} (hn : 0<n) (ha : 0<a) (h16 : 16∣a)
    (binary : 2^a+1∣2*n)
    (res : ∀p∈n.primeFactors,p≠2 → p≠3 → p≠5 → p∉S → p%3=1)
    (unique : ∀p∈S,p%3=2 → p=r) :
    let k := padicValNat 2 a
    4≤k ∧ r∣2^(2^k)+1 ∧ Odd ((2^(2^k)+1).factorization r) := by
  obtain ⟨k4,p,hp,_,p3,div,odd⟩ := exists_seed hn ha h16 binary res
  simpa only [unique p hp p3] using And.intro k4 (And.intro div odd)

theorem seed {n a r : ℕ} {S : Finset ℕ} (hn : 0<n) (ha : 0<a) (h16 : 16∣a)
    (binary : 2^a+1∣2*n)
    (res : ∀p∈n.primeFactors,p≠2 → p≠3 → p≠5 → p∉S → p%3=1)
    (unique : ∀p∈S,p%3=2 → p=r) : ∃k : ℕ, 4≤k ∧ r∣2^(2^k)+1 := by
  have h := exact_seed hn ha h16 binary res unique
  exact ⟨padicValNat 2 a,h.1,h.2.1⟩

end OMA.Linear19UniqueFermat

/- The thick-product threshold for exactly two repeated primes. -/

namespace OMA.Linear19ThickPair

theorem pair {S : Finset ℕ} {z r : ℕ} (card : S.card = 2) (hz : z∈S) (hr : r∈S)
    (ne : z≠r) : S = {z,r} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hr)
  · simp [card,ne]

theorem bound {z r : ℕ} (ne : z≠r) (hz : 201836≤z) (hr : 0<r)
    (thick : (2501:ℚ)/2500 < ∏ p∈({z,r}:Finset ℕ),(1+5/(p:ℚ))) : r≤13325 := by
  simp only [Finset.prod_insert (show z∉({r}:Finset ℕ) by simpa using ne),Finset.prod_singleton] at thick
  by_contra! contra
  have zlo : (201836:ℚ) ≤ z := by exact_mod_cast hz
  have rlo : (13326:ℚ) ≤ r := by exact_mod_cast contra
  have funbound {x b : ℚ} (pos : 0<b) (h : b≤x) : 1+5/x ≤ 1+5/b := by
    gcongr
  have h := mul_le_mul (funbound (by norm_num) zlo) (funbound (by norm_num) rlo)
    (show (0:ℚ) ≤ 1+5/(r:ℚ) by positivity) (by norm_num)
  linarith

theorem impossible {S : Finset ℕ} {z r : ℕ} (card : S.card=2) (memz : z∈S) (memr : r∈S)
    (ne : z≠r) (hz : 25010≤z) (hr : 25010≤r)
    (thick : (2501:ℚ)/2500 < ∏ p∈S,(1+5/(p:ℚ))) : False := by
  rw [pair card memz memr ne,Finset.prod_insert (show z∉({r}:Finset ℕ) by simpa using ne),
    Finset.prod_singleton] at thick
  have cap {x : ℕ} (h : 25010≤x) : 1+5/(x:ℚ) ≤ 1+5/(25010:ℚ) := by
    have h' : (25010:ℚ) ≤ x := by exact_mod_cast h
    gcongr
  have h := mul_le_mul (cap hz) (cap hr) (show (0:ℚ) ≤ 1+5/(r:ℚ) by positivity) (by norm_num)
  linarith

end OMA.Linear19ThickPair

/- A Fermat divisor in the repeated support provides a second large prime besides
the linear 19 supplier. Thickness forces the support to contain a third prime. -/

namespace OMA.Linear19FermatSupport

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2 (prod_eq_two_mul_up)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.RepeatedSourceCore (adm_ge_2100)

theorem large_seed {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (small : ∀p∈S,128≤p ∧ S.card+3≤p)
    (adm : (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))))≤2101/2097)
    (ha : 16≤padicValNat 2 n) (h16 : 16∣padicValNat 2 n)
    (res : ∀p∈n.primeFactors,p≠2 → p≠3 → p≠5 → p∉S → p%3=1) :
    let a := padicValNat 2 n
    let k := padicValNat 2 a
    4≤k ∧ ∃r∈S, 65537≤r ∧ r.Prime ∧ r%3=2 ∧ r∣2^(2^k)+1 ∧ Odd ((2^(2^k)+1).factorization r) := by
  intro a k
  have a0 : 0<a := (by decide : 0<16).trans_le ha
  have two : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,Nat.factorization_def _ Nat.prime_two]
    exact a0.ne'
  have binary : 2^a+1∣2*n := by
    rw [←prod_eq_two_mul_up hn]
    have := Finset.dvd_prod_of_mem (fun p:ℕ => 1+p^n.factorization p) two
    simpa only [Nat.factorization_def n Nat.prime_two,add_comm 1] using this
  obtain ⟨k4,r,mem,pr,r3,rd,odd⟩ := Linear19UniqueFermat.exists_seed hn.2 a0 h16 binary res
  have lo := adm_ge_2100 (fun t mt => ⟨((hS t).mp mt).1,small t mt⟩) adm r mem
  exact ⟨k4,r,mem,Linear19FermatFloor.floor pr lo r3 k4 rd,pr,r3,rd,odd⟩

theorem three {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (small : ∀p∈S,128≤p ∧ S.card+3≤p)
    (adm : (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))))≤2101/2097)
    (ha : 16≤padicValNat 2 n) (h16 : 16∣padicValNat 2 n)
    (res : ∀p∈n.primeFactors,p≠2 → p≠3 → p≠5 → p∉S → p%3=1)
    (hz : z∈S) (z3 : z%3=1) (zlo : 25010≤z)
    (thick : (2501:ℚ)/2500 < ∏p∈S,(1+5/(p:ℚ))) : 3≤S.card := by
  obtain ⟨_,r,mr,rlo,_,r3,_,_⟩ := large_seed hn hS small adm ha h16 res
  have ne : z≠r := by rintro rfl; omega
  have sub : ({z,r}:Finset ℕ) ⊆ S := insert_subset hz (singleton_subset_iff.mpr mr)
  have two : 2≤S.card := by simpa [ne] using Finset.card_le_card sub
  by_contra! lt
  exact Linear19ThickPair.impossible (by omega) hz mr ne zlo ((by decide : 25010≤65537).trans rlo) thick

end OMA.Linear19FermatSupport

/- The thick 223 branch of merged PR #6451,
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1, specialized to the hypotheses of #48057.
The balance, path bounds, residue tables and exclusions below are the earlier C7/C9/C11/C16
work. The final theorem selects the no-607 case of Erdos1052C16.split223. -/

namespace OMA.Linear19PrimeForkPrior

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.RepeatedSourceCore
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.Erdos1052C7

theorem T991 {p : ℕ} (hp : p.Prime) (hd : 991 ∣ p + 1) : 7927 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * 991 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 hd
  have hjlt : j < 4 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 2 * 991 * j - 1 := by omega
  clear hd h2 hlt hp2 hj
  interval_cases j <;> first | omega | (norm_num at hp)

theorem odd_prime_factor {m : ℕ} (hmo : Odd m) (hm1 : m ≠ 1) :
    ∃ r k : ℕ, r.Prime ∧ r ≠ 2 ∧ m = r * k ∧ 1 ≤ k := by
  have hm0 : 0 < m := hmo.pos
  refine ⟨m.minFac, m / m.minFac, Nat.minFac_prime hm1, fun h => ?_, ?_, ?_⟩
  · have := Nat.minFac_dvd m
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr this)
  · exact (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  · exact Nat.div_pos (Nat.minFac_le hm0) (Nat.minFac_pos m)

theorem split_odd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1) :
    ∃ e m : ℕ, Odd m ∧ p + 1 = 2 * c * (2 ^ e * m) := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * c ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h2 hd
  have hj0 : j ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨e, m, hmo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj0
  exact ⟨e, m, hmo, hj⟩

theorem T31y {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (hsq : ¬ 31 * 31 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 31 ∨ 64 ≤ r)
    (h61 : p ≠ 61) (h991 : p ≠ 991) : 3967 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 6 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 6 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 31 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h61 h991 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 31 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega

theorem T223y {p : ℕ} (hp : p.Prime) (hd : 223 ∣ p + 1) (hsq : ¬ 223 * 223 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 223 ∨ 479 ≤ r)
    (h1783 : p ≠ 1783) : 213633 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 9 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 9 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 223 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h1783 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 223 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega

theorem T19y {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 19 ≤ r)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 19 ∨ r = 31 ∨ r = 223 ∨ 479 ≤ r)
    (h152 : 152 ≤ p) (h607 : p ≠ 607) : 18201 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  have h3 : ¬ 3 ∣ p + 1 := fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega
  have h5 : ¬ 5 ∣ p + 1 := fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega
  have h7 : ¬ 7 ∣ p + 1 := fun h => by have := hmin 7 (by norm_num) (by norm_num) h; omega
  have h11 : ¬ 11 ∣ p + 1 := fun h => by have := hmin 11 (by norm_num) (by norm_num) h; omega
  have h13 : ¬ 13 ∣ p + 1 := fun h => by have := hmin 13 (by norm_num) (by norm_num) h; omega
  have h17 : ¬ 17 ∣ p + 1 := fun h => by have := hmin 17 (by norm_num) (by norm_num) h; omega
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 9 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 9 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 19 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hmin hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h152 h607 h3 h5 h7 h11 h13 h17 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 19 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    have htk : 1 ≤ 2 ^ e * k := Nat.mul_le_mul he0 hk
    rcases hgap r hr hr2 hrp with h | h | h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · subst h
      have hj' : p + 1 = 2 * 19 * 31 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      have ht : t < 16 := by omega
      obtain rfl : p = 2 * 19 * 31 * t - 1 := by omega
      clear hj hd hsq hgap hmin hlt hp2 hmo he0 hrk hrp hk hm1 hj' h152 h607
      interval_cases t <;> revert hp h3 h5 h7 h11 h13 h17 <;> norm_num
    · subst h
      have hj' : p + 1 = 2 * 19 * 223 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      have ht : t < 3 := by omega
      obtain rfl : p = 2 * 19 * 223 * t - 1 := by omega
      clear hj hd hsq hgap hmin hlt hp2 hmo he0 hrk hrp hk hm1 hj' h152 h607
      interval_cases t <;> revert hp h3 h5 h7 h11 h13 h17 <;> norm_num
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega

theorem node223 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 16 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∉ P) (h991 : 991 ∉ P) (h1783 : 1783 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 479 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223} : Finset ℕ), (p + 1) = 27525120 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223} : Finset ℕ), p = 13791435 := by decide
    rw [e1, e2] at h
    have h477 : 477 ≤ q := by omega
    have hqp := (hP q hq).1
    have n477 : q ≠ 477 := by
      rintro rfl
      norm_num at hqp
    have n478 : q ≠ 478 := by
      rintro rfl
      norm_num at hqp
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 479 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (18202 / 18200))) else
      if p = 5 then 6 / 5 * (20 / 19 * (18202 / 18200)) else
      if p = 19 then 20 / 19 * (18202 / 18200) else
      if p = 7 then 8 / 7 * (224 / 223 * (213634 / 213632)) else
      if p = 223 then 224 / 223 * (213634 / 213632) else
      if p = 31 then 32 / 31 * (3968 / 3966) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (18202 / 18200))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (18202 / 18200)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (18202 / 18200) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (213634 / 213632)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (213634 / 213632) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3966) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterT hP hN hK hKr hNb hY E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 18201 ≤ p := T19y (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 18201) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 213633 ≤ p := T223y (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => h1783 (h ▸ hp))
      rw [b223]
      exact step_ge (t := 213633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 3967 ≤ p := T31y (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => h991 (h ▸ hp))
      rw [b31]
      exact step_ge (t := 3967) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

theorem quad_tail : ∀ (n : ℕ) (Q : Finset ℕ) (X : ℕ), Q.card = n → 4 ≤ X → (∀ q ∈ Q, X ≤ q + 1) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1) →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
  intro n
  induction n with
  | zero =>
    intro Q X hQ hX _ _
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q X hcard hX hge hq4
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have hXq : X ≤ q + 1 := hge q hqQ
    have ih' := ih (Q.erase q) (4 * (q + 1)) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hq4 q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hq4 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    have hXq' : (X : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hXq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) *
            (3 * ((4 * (q + 1) : ℕ) : ℚ) / (3 * ((4 * (q + 1) : ℕ) : ℚ) - 8)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ 3 * ((q : ℚ) + 1) / (3 * ((q : ℚ) + 1) - 8) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem fiber3 {u : ℕ} (hu : 3 ≤ u) (_hu3 : u % 3 ≠ 0) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by
  have hq4 : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1 := by
    intro q hq q' hq' hlt
    obtain ⟨h3, k, hk, he⟩ := hQ q hq
    obtain ⟨h3', k', hk', he'⟩ := hQ q' hq'
    have hkk : k < k' := by
      by_contra hcon
      have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    by_cases h1 : k' = k + 1
    · subst h1
      rw [pow_succ] at he'
      have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
      omega
    · have : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 2) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      have e : 2 ^ (k + 2) * u = 4 * (2 ^ k * u) := by ring
      omega
  have huq : (3 : ℚ) ≤ u := by exact_mod_cast hu
  by_cases h1 : u % 3 = 1
  · have hge : ∀ q ∈ Q, 2 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨_, k, hk, he⟩ := hQ q hq
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have : 2 ^ 1 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    have h := quad_tail Q.card Q (2 * u) rfl (by omega) hge hq4
    rw [if_pos h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 4) ≠ 0 := by linarith
    have hB : (3 * ((2 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 4 / (3 * (u : ℚ) - 4) = 3 * (u : ℚ) / (3 * (u : ℚ) - 4) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]
      ring
    rw [e, div_eq_div_iff hB hA]
    push_cast
    ring
  · have hge : ∀ q ∈ Q, 4 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨h3, k, hk, he⟩ := hQ q hq
      by_cases hk1 : k = 1
      · subst hk1
        omega
      · have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
    have h := quad_tail Q.card Q (4 * u) rfl (by omega) hge hq4
    rw [if_neg h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 2) ≠ 0 := by linarith
    have hB : (3 * ((4 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 2 / (3 * (u : ℚ) - 2) = 3 * (u : ℚ) / (3 * (u : ℚ) - 2) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]
      ring
    rw [e, div_eq_div_iff hB hA]
    push_cast
    ring

theorem nleaf3 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := fun u hu' => by
    have huq : (3 : ℚ) ≤ u := by exact_mod_cast (h3 u hu').1
    split_ifs
    · exact div_nonneg (by norm_num) (by linarith)
    · exact div_nonneg (by norm_num) (by linarith)
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber3 (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

theorem xw_le {u c : ℕ} (hc : 2 ≤ c) (hu : c ≤ u) :
    (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have huq : (c : ℚ) ≤ u := by exact_mod_cast hu
  have h1 : 4 / (3 * (u : ℚ) - 4) ≤ 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) := by
    have e : 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) =
        4 * (c : ℚ) / ((3 * (c : ℚ) - 4) * u) := by
      field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by nlinarith)]
    nlinarith
  split_ifs
  · exact h1
  · refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

theorem sumD_two {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2622 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 2101 / 2097) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (4 / 2097)) := by
  have hUge : ∀ u ∈ U, 2622 ≤ u := fun u hu' => by
    obtain ⟨h0, h1, hr⟩ := hU u hu'
    have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    have := (hN _ hmem).2
    have := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    omega
  have hstep : ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      ∑ u ∈ U, 4 / 3 * (7866 / 7862) * (1 / (u : ℚ)) := by
    refine Finset.sum_le_sum fun u hu' => ?_
    have h := xw_le (c := 2622) (by norm_num) (hUge u hu')
    norm_num at h ⊢
    exact h
  rw [← Finset.mul_sum] at hstep
  have hσ : ∑ u ∈ U, 1 / (u : ℚ) ≤ 1 / 5 * (2622 / 2621) * (4 / 2097) := by
    have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
    have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
        rcases Finset.mem_insert.mp hu' with rfl | hu'
        · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
            have := hr.two_le
            omega)⟩
        · obtain ⟨h0, _, hr⟩ := hU u hu'
          exact ⟨h0, hr⟩)
    rw [Finset.sum_insert h1U] at hs
    have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤
        ∏ z ∈ N, (1 + 1 / 5 * (2622 / 2621) * (5 / (z : ℚ))) := by
      refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
      · have : (2622 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        exact div_nonneg (by linarith) (by linarith)
      · have h : (2622 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        have e : (1 : ℚ) / 5 * (2622 / 2621) * (5 / (z : ℚ)) = 2622 / (2621 * (z : ℚ)) := by
          field_simp
        rw [e, div_le_iff₀ (by linarith)]
        have : (1 + 2622 / (2621 * (z : ℚ))) * ((z : ℚ) - 1) = (z : ℚ) - 1 + 2622 / 2621 -
            2622 / (2621 * (z : ℚ)) := by
          field_simp
          ring
        rw [this]
        have : 2622 / (2621 * (z : ℚ)) ≤ 1 / 2621 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
    have hL2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 5 * (2622 / 2621))
      (by norm_num) (by norm_num)
      (fun z hz => by
        have : (2622 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        positivity)
    simp only [Nat.cast_one, div_one] at hs
    have hfin := hs.trans (hprod.trans hL2)
    have h0 : (0 : ℚ) ≤ 1 / 5 * (2622 / 2621) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left (show ∏ z ∈ N, (1 + 5 / (z : ℚ)) - 1 ≤ 2101 / 2097 - 1 by
      linarith) h0]
  refine hstep.trans ?_
  have h0 : (0 : ℚ) ≤ 4 / 3 * (7866 / 7862) := by norm_num
  have := mul_le_mul_of_nonneg_left hσ h0
  linarith

theorem sumD_one {z : ℕ} (hz : z.Prime) (hz2 : 2100 ≤ z) (hz3 : z % 3 = 2) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ ({z} : Finset ℕ)) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (4 / 2097)) := by
  have hzq : (2100 : ℚ) ≤ z := by exact_mod_cast hz2
  have hUge : ∀ u ∈ U, 2100 ≤ u := fun u hu' => by
    obtain ⟨h0, h1, hr⟩ := hU u hu'
    have hmem := Finset.mem_singleton.mp (hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u))
    have := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    omega
  have hx0 : ∀ u ∈ insert z U, (0 : ℚ) ≤ (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := fun u hu' => by
    have huq : (2100 : ℚ) ≤ u := by
      rcases Finset.mem_insert.mp hu' with rfl | h
      · exact hzq
      · exact_mod_cast hUge u h
    split_ifs
    · exact div_nonneg (by norm_num) (by linarith)
    · exact div_nonneg (by norm_num) (by linarith)
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert z U)
    (fun u hu' _ => hx0 u hu') (f := fun u : ℕ => (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self z U), Finset.erase_insert_eq_erase,
    if_neg (by omega)] at hsub
  have hfz : 2 / (3 * (z : ℚ) - 2) ≤ 2 / 6298 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hstep : ∑ u ∈ U.erase z, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      ∑ u ∈ U.erase z, 4 / 3 * (6300 / 6296) * (1 / (u : ℚ)) := by
    refine Finset.sum_le_sum fun u hu' => ?_
    have h := xw_le (c := 2100) (by norm_num) (hUge u (Finset.mem_of_mem_erase hu'))
    norm_num at h ⊢
    exact h
  rw [← Finset.mul_sum] at hstep
  have hσ : ∑ u ∈ U.erase z, 1 / (u : ℚ) ≤ 1 / (2100 * 2099) := by
    have h1 : 1 ∉ insert z (U.erase z) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hz.one_lt.ne h
      · exact (hU 1 (Finset.mem_of_mem_erase h)).2.1 rfl
    have hz' : z ∉ U.erase z := Finset.notMem_erase z U
    have hs := smooth_recip {z} (fun w hw => (Finset.mem_singleton.mp hw) ▸ hz)
      (insert 1 (insert z (U.erase z))) (fun u hu' => by
        rcases Finset.mem_insert.mp hu' with rfl | hu'
        · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
            have := hr.two_le
            omega)⟩
        rcases Finset.mem_insert.mp hu' with rfl | hu'
        · exact ⟨hz.ne_zero, fun r hr hd => by
            rw [(Nat.prime_dvd_prime_iff_eq hr hz).mp hd]
            exact Finset.mem_singleton_self _⟩
        · obtain ⟨h0, _, hr⟩ := hU u (Finset.mem_of_mem_erase hu')
          exact ⟨h0, hr⟩)
    rw [Finset.sum_insert h1, Finset.sum_insert hz', Finset.prod_singleton] at hs
    simp only [Nat.cast_one, div_one] at hs
    have e : (z : ℚ) / ((z : ℚ) - 1) - 1 - 1 / (z : ℚ) = 1 / ((z : ℚ) * ((z : ℚ) - 1)) := by
      have hA : (z : ℚ) - 1 ≠ 0 := by linarith
      have hB : (z : ℚ) ≠ 0 := by linarith
      field_simp
      ring
    have h2 : 1 / ((z : ℚ) * ((z : ℚ) - 1)) ≤ 1 / (2100 * 2099) := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
      nlinarith
    linarith
  have h0 : (0 : ℚ) ≤ 4 / 3 * (6300 / 6296) := by norm_num
  have := mul_le_mul_of_nonneg_left hσ h0
  refine hsub.trans ?_
  norm_num at hstep this ⊢
  linarith

theorem mersenne_bound11 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h1, by omega⟩
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ q < 8191))
    (fun q => q < 131071) β
  have hmid : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q ≤
      β 8191 := by
    have hsub : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071) ⊆ {8191} := by
      intro q hq
      obtain ⟨hqL2, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hge⟩ := hmemT q hqL2
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small7 (hLp q hqL) hk hlt
      rw [Finset.mem_singleton]
      omega
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (hmemT i (Finset.mem_filter.mp hi).1).1).1.le)
      (fun i hi _ => by rw [Finset.mem_singleton.mp hi]; exact h8)
    rwa [Finset.prod_singleton] at h
  have htail : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
      32768 / 32767 := by
    have hmemT2 : ∀ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
        q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨(hmemT q h1).1, by omega⟩
    have hle : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
          (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT2 q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT2 q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT2 q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT2 q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT2 q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnn1 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hnnA : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hnnB : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hM : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  rw [← hsplit, ← hsplit2]
  exact mul_le_mul hsmall (mul_le_mul hmid htail hnnB (by linarith))
    (mul_nonneg hnnA hnnB) hM

theorem masterU {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf3 (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    refine mersenne_bound11 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

theorem T8191z {p : ℕ} (hp : p.Prime) (hd : 8191 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    p = 16381 ∨ p = 262111 ∨ 524223 ≤ p := by
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨hn1, hn2, hlt⟩ := hcon
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 5 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 5 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 8191 * 2 ^ e - 1 := by omega
    clear hj hd hmin hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp hn1 hn2 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 8191 * 2 ^ e * k, by rw [hj]; ring⟩
    have hr21 := hmin r hr hr2 hrp
    have h1 : 2100 ≤ 2 ^ e * (r * k) :=
      le_trans hr21 (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0))
    generalize 2 ^ e * (r * k) = t at hj h1
    omega

theorem T16381z {p : ℕ} (hp : p.Prime) (hd : 16381 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) : 1048383 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 5 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 5 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 16381 * 2 ^ e - 1 := by omega
    clear hj hd hmin hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 16381 * 2 ^ e * k, by rw [hj]; ring⟩
    have hr21 := hmin r hr hr2 hrp
    have h1 : 2100 ≤ 2 ^ e * (r * k) :=
      le_trans hr21 (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0))
    generalize 2 ^ e * (r * k) = t at hj h1
    omega

theorem adm_hY5 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hc : 2 ≤ N.card)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 2101 / 2097 := by
  have hc' : (2 : ℚ) ≤ N.card := by exact_mod_cast hc
  refine (Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)).trans hΛ
  have hq : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hN z hz).2.2
  have hz0 : (0 : ℚ) < z := by linarith
  rw [le_div_iff₀ (by linarith)]
  have e : (1 + 5 / (z : ℚ)) * ((z : ℚ) - 2 - N.card) =
      (z : ℚ) + 3 - N.card - 5 * (2 + N.card) * (1 / (z : ℚ)) := by
    field_simp
    ring
  rw [e]
  have : 0 ≤ 5 * (2 + (N.card : ℚ)) * (1 / (z : ℚ)) := by positivity
  linarith

theorem ge_2622 {N : Finset ℕ} (hN0 : ∀ z ∈ N, z ≠ 0)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 2101 / 2097) : ∀ z ∈ N, 2622 ≤ z := by
  intro z hz
  have h1 : ∏ w ∈ ({z} : Finset ℕ), (1 + 5 / (w : ℚ)) ≤ ∏ w ∈ N, (1 + 5 / (w : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz)
      (fun w _ => by positivity)
      (fun w _ _ => by
        have : (0 : ℚ) ≤ 5 / (w : ℚ) := by positivity
        linarith)
  rw [Finset.prod_singleton] at h1
  by_contra hlt
  have hz' : (z : ℚ) ≤ 2621 := by exact_mod_cast (by omega : z ≤ 2621)
  have hz0 : z ≠ 0 := hN0 z hz
  have hzpos : (0 : ℚ) < z := by exact_mod_cast Nat.pos_of_ne_zero hz0
  have : (5 : ℚ) / 2621 ≤ 5 / (z : ℚ) := div_le_div_of_nonneg_left (by norm_num) hzpos hz'
  linarith

theorem two_pow_le {m K K' : ℕ} {N P A : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hN2 : 2 ∉ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hA : A ⊆ P) {k : ℕ} (hk : 2 ^ k ∣ ∏ p ∈ A, (p + 1)) : k ≤ m + 1 := by
  have hdvdA : ∏ p ∈ A, (p + 1) ∣ ∏ p ∈ P, (p + 1) := Finset.prod_dvd_prod_of_subset _ _ _ hA
  have hk' : 2 ^ k ∣ 2 ^ (m + 1) * (K * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E]
    exact (hk.trans hdvdA).mul_left _
  have hK2 : ¬ 2 ∣ K := fun h2 => hN2 (hK 2 Nat.prime_two h2)
  have hP2 : ¬ 2 ∣ ∏ p ∈ P, p := fun h2 => by
    obtain ⟨p, hp, h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h2
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2p).symm
  have hcop : Nat.Coprime 2 (K * ∏ p ∈ P, p) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h2 => by
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h | h
      · exact hK2 h
      · exact hP2 h)
  have h := (Nat.Coprime.pow_left k hcop).dvd_of_dvd_mul_right hk'
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h

theorem m_ge_48_223 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hN2 : 2 ∉ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hA : ({3, 5, 7, 19, 31, 223} : Finset ℕ) ⊆ P) (h16 : 16 ∣ m) (h64 : m % 64 ≠ 32) :
    48 ≤ m := by
  have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223} : Finset ℕ), (p + 1) = 2 ^ 18 * 105 := by decide
  have h18 := two_pow_le hP hK hN2 E hA (Dvd.intro _ e1.symm)
  omega

theorem T19a {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 19 ∨ r = 223 ∨ 920 ≤ r)
    (h152 : 152 ≤ p) (h607 : p ≠ 607) : 34959 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 10 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 10 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 19 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h152 h607 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 19 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    have htk : 1 ≤ 2 ^ e * k := Nat.mul_le_mul he0 hk
    rcases hgap r hr hr2 hrp with h | h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · subst h
      have hj' : p + 1 = 2 * 19 * 223 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      have ht : t < 5 := by omega
      obtain rfl : p = 2 * 19 * 223 * t - 1 := by omega
      clear hj hd hsq hgap hlt hp2 hmo he0 hrk hrp hk hm1 hj' h152 h607
      interval_cases t <;> revert hp <;> norm_num
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega

theorem T1783w {p : ℕ} (hp : p.Prime) (hd : 1783 ∣ p + 1) (hsq : ¬ 1783 * 1783 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 1783 ≤ r) : 228223 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 6 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 6 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 1783 * 2 ^ e - 1 := by omega
    clear hj hd hsq hmin hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 1783 * 2 ^ e * k, by rw [hj]; ring⟩
    have h1783 := hmin r hr hr2 hrp
    have hr1784 : 1784 ≤ r := by
      by_contra hc
      have heq : r = 1783 := by omega
      subst heq
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    have h1 : 1784 ≤ 2 ^ e * (r * k) :=
      le_trans hr1784 (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0))
    generalize 2 ^ e * (r * k) = t at hj h1
    omega

theorem node991 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (4 / 2097)))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h607 : 607 ∉ P) (h1783 : 1783 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ), (p + 1) = 27304919040 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ), p = 13667312085 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (213634 / 213632)) else
      if p = 223 then 224 / 223 * (213634 / 213632) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7926)) else
      if p = 991 then 992 / 991 * (7928 / 7926) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (213634 / 213632)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (213634 / 213632) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7926)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7926) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterU hP hN hK hKr hNb (4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (4 / 2097))) (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 34959 ≤ p := T19a (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have h19r := hmin r hr hr2 hrN hrd
            rcases h with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · exact Or.inl h
            · exfalso
              subst h
              have e991 : p = 991 := T31 p hp hrd
              subst e991
              norm_num at hd
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 213633 ≤ p := T223y (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => h1783 (h ▸ hp))
      rw [b223]
      exact step_ge (t := 213633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 7927 ≤ p := T991 (hP p hp).1 hd
      rw [b991]
      exact step_ge (t := 7927) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num

theorem node1783 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (4 / 2097)))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h991 : 991 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 651 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ), (p + 1) = 49104814080 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ), p = 24590128605 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 651 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (18202 / 18200))) else
      if p = 5 then 6 / 5 * (20 / 19 * (18202 / 18200)) else
      if p = 19 then 20 / 19 * (18202 / 18200) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (3968 / 3966) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (18202 / 18200))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (18202 / 18200)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (18202 / 18200) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3966) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterU hP hN hK hKr hNb (4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (4 / 2097))) (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 18201 ≤ p := T19y (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 18201) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 3967 ≤ p := T31y (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => h991 (h ▸ hp))
      rw [b31]
      exact step_ge (t := 3967) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num

theorem T991c {p : ℕ} (hp : p.Prime) (hd : 991 ∣ p + 1) (hsq : ¬ 991 * 991 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 991 ≤ r) (h7927 : p ≠ 7927) : 126847 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 6 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 6 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 991 * 2 ^ e - 1 := by omega
    clear hj hd hsq hmin hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h7927 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 991 * 2 ^ e * k, by rw [hj]; ring⟩
    have h991 := hmin r hr hr2 hrp
    have hr992 : 992 ≤ r := by
      by_contra hc
      have heq : r = 991 := by omega
      subst heq
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    have h1 : 992 ≤ 2 ^ e * (r * k) :=
      le_trans hr992 (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0))
    generalize 2 ^ e * (r * k) = t at hj h1
    omega

theorem T7927w {p : ℕ} (hp : p.Prime) (hd : 7927 ∣ p + 1) (hsq : ¬ 7927 * 7927 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 7927 ≤ r) : 1014655 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 6 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 6 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 7927 * 2 ^ e - 1 := by omega
    clear hj hd hsq hmin hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 7927 * 2 ^ e * k, by rw [hj]; ring⟩
    have h7927 := hmin r hr hr2 hrp
    have hr7928 : 7928 ≤ r := by
      by_contra hc
      have heq : r = 7927 := by omega
      subst heq
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    have h1 : 7928 ≤ 2 ^ e * (r * k) :=
      le_trans hr7928 (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0))
    generalize 2 ^ e * (r * k) = t at hj h1
    omega

theorem sumD_eta {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2622 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 2501 / 2500) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (1 / 2500)) := by
  have hUge : ∀ u ∈ U, 2622 ≤ u := fun u hu' => by
    obtain ⟨h0, h1, hr⟩ := hU u hu'
    have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    have := (hN _ hmem).2
    have := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    omega
  have hstep : ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      ∑ u ∈ U, 4 / 3 * (7866 / 7862) * (1 / (u : ℚ)) := by
    refine Finset.sum_le_sum fun u hu' => ?_
    have h := xw_le (c := 2622) (by norm_num) (hUge u hu')
    norm_num at h ⊢
    exact h
  rw [← Finset.mul_sum] at hstep
  have hσ : ∑ u ∈ U, 1 / (u : ℚ) ≤ 1 / 5 * (2622 / 2621) * (1 / 2500) := by
    have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
    have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
        rcases Finset.mem_insert.mp hu' with rfl | hu'
        · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
            have := hr.two_le
            omega)⟩
        · obtain ⟨h0, _, hr⟩ := hU u hu'
          exact ⟨h0, hr⟩)
    rw [Finset.sum_insert h1U] at hs
    have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤
        ∏ z ∈ N, (1 + 1 / 5 * (2622 / 2621) * (5 / (z : ℚ))) := by
      refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
      · have : (2622 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        exact div_nonneg (by linarith) (by linarith)
      · have h : (2622 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        have e : (1 : ℚ) / 5 * (2622 / 2621) * (5 / (z : ℚ)) = 2622 / (2621 * (z : ℚ)) := by
          field_simp
        rw [e, div_le_iff₀ (by linarith)]
        have : (1 + 2622 / (2621 * (z : ℚ))) * ((z : ℚ) - 1) = (z : ℚ) - 1 + 2622 / 2621 -
            2622 / (2621 * (z : ℚ)) := by
          field_simp
          ring
        rw [this]
        have : 2622 / (2621 * (z : ℚ)) ≤ 1 / 2621 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
    have hL2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 5 * (2622 / 2621))
      (by norm_num) (by norm_num)
      (fun z hz => by
        have : (2622 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        positivity)
    simp only [Nat.cast_one, div_one] at hs
    have hfin := hs.trans (hprod.trans hL2)
    have h0 : (0 : ℚ) ≤ 1 / 5 * (2622 / 2621) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left (show ∏ z ∈ N, (1 + 5 / (z : ℚ)) - 1 ≤ 2501 / 2500 - 1 by
      linarith) h0]
  refine hstep.trans ?_
  have h0 : (0 : ℚ) ≤ 4 / 3 * (7866 / 7862) := by norm_num
  have := mul_le_mul_of_nonneg_left hσ h0
  linarith

theorem ge_12500 {N : Finset ℕ} (hN0 : ∀ z ∈ N, z ≠ 0)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 2501 / 2500) : ∀ z ∈ N, 12500 ≤ z := by
  intro z hz
  have h1 : ∏ w ∈ ({z} : Finset ℕ), (1 + 5 / (w : ℚ)) ≤ ∏ w ∈ N, (1 + 5 / (w : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz)
      (fun w _ => by positivity)
      (fun w _ _ => by
        have : (0 : ℚ) ≤ 5 / (w : ℚ) := by positivity
        linarith)
  rw [Finset.prod_singleton] at h1
  by_contra hlt
  have hz' : (z : ℚ) ≤ 12499 := by exact_mod_cast (by omega : z ≤ 12499)
  have hz0 : z ≠ 0 := hN0 z hz
  have hzpos : (0 : ℚ) < z := by exact_mod_cast Nat.pos_of_ne_zero hz0
  have : (5 : ℚ) / 12499 ≤ 5 / (z : ℚ) := div_le_div_of_nonneg_left (by norm_num) hzpos hz'
  linarith

theorem node_pair_out {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (1 / 2500)))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (126848 / 126846)) else
      if p = 991 then 992 / 991 * (126848 / 126846) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (126848 / 126846)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (126848 / 126846) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterU hP hN hK hKr hNb (4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (1 / 2500))) (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 34959 ≤ p := T19a (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have h19r := hmin r hr hr2 hrN hrd
            rcases h with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · exact Or.inl h
            · exfalso
              subst h
              have e991 : p = 991 := T31 p hp hrd
              subst e991
              norm_num at hd
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 126847 ≤ p := T991c (hP p hp).1 hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => h7927 (h ▸ hp))
      rw [b991]
      exact step_ge (t := 126847) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num

theorem node_pair_in {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (1 / 2500)))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (hN7 : ∀ z ∈ N, 7927 ≤ z) (h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterU hP hN hK hKr hNb (4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (1 / 2500))) (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 34959 ≤ p := T19a (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have h19r := hmin r hr hr2 hrN hrd
            rcases h with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · exact Or.inl h
            · exfalso
              subst h
              have e991 : p = 991 := T31 p hp hrd
              subst e991
              norm_num at hd
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := T7927w (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then hN7 r hrN else hmin r hr hr2 hrN hrd)
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num

theorem gap1783 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P) :
    ∀ q ∈ P, q < 1899 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783 := by
  intro q hq hlt
  by_contra hcon
  have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hcon
  have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
  rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
  have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
  have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
  rw [e1, e2] at h
  omega

theorem thick_fork {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hres : ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (ha : 16 ≤ padicValNat 2 n) (h16 : 16 ∣ padicValNat 2 n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : ¬607 ∣ n) :
    48 ≤ padicValNat 2 n ∧ 991 ∣ n ∧ 1783 ∣ n ∧ 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783 := by
  have h0 : padicValNat 2 n ≠ 0 := by omega
  have h4 := dvd_trans (by decide : 4∣16) h16
  obtain ⟨_,hsmall,_⟩ := (core_with_19 h hS hadm1 hadm2 h4 h5 h7 h19).resolve_left (by omega)
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr h0)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := fun q hq hlt => by
    obtain ⟨hqp, hq2, hqn, _⟩ := (hmem q).mp hq
    rcases hsmall q hqp hqn hlt with e | e | e | e | e | e
    · exact absurd e hq2
    all_goals (subst e; norm_num)
  have hA : ({3, 5, 7, 19, 31, 223} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact m223
  have h64 := (core_two_adic hP hNS hK E hNb m5 h4).2
  have hm48 : 48 ≤ padicValNat 2 n :=
    m_ge_48_223 hP hK (big_notMem hNb (by norm_num)) E hA h16 h64
  have hm20 : 20 ≤ padicValNat 2 n := le_trans (by norm_num) hm48
  have hm16 : 16 ≤ padicValNat 2 n := le_trans (by norm_num) hm48
  obtain ⟨z, hzS, -, hz3⟩ := hres
  have hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (4 / 2097)) := by
    by_cases hc : S.card = 1
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
      have hzw : z = w := by
        rw [hw] at hzS
        exact Finset.mem_singleton.mp hzS
      subst hzw
      intro U hU
      exact sumD_one (hNS z hzS).1 (hNb z hzS) hz3 U (fun u hu => by rw [← hw]; exact hU u hu)
    · have hc2 : 2 ≤ S.card := lt_of_le_of_ne (Finset.card_pos.mpr ⟨z, hzS⟩) (Ne.symm hc)
      have hY5 := adm_hY5 hNS hc2 hadm2
      have hge := ge_2622 (fun w hw => (hNS w hw).1.ne_zero) hY5
      intro U hU
      exact sumD_two (fun w hw => ⟨(hNS w hw).1, hge w hw⟩) hY5 U hU
  have n607 : 607 ∉ P := fun hx => h607 ((hmem 607).mp hx).2.2.1
  by_cases h991 : 991 ∣ n
  · have m991 := mem 991 (by norm_num) h991 (by norm_num) (by norm_num)
    by_cases h1783 : 1783 ∣ n
    · have m1783 := mem 1783 (by norm_num) h1783 (by norm_num) (by norm_num)
      have hA8 : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact m3
        · exact m5
        · exact m7
        · exact m19
        · exact m31
        · exact m223
        · exact m991
        · exact m1783
      by_cases hη : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 2501 / 2500
      · exfalso
        have hge := ge_12500 (fun w hw => (hNS w hw).1.ne_zero) hη
        have hDη : ∀ U : Finset ℕ,
            (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) →
            ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (1 / 2500)) :=
          fun U hU => sumD_eta
            (fun w hw => ⟨(hNS w hw).1, le_trans (by norm_num) (hge w hw)⟩) hη U hU
        by_cases h7927 : 7927 ∈ P
        · exact node_pair_in hP hNS hK hKr hKK1 hNb hDη E hm20 T3 T5 hs m3 m5 m7 m19 m31 m223
            m991 m1783 h7927 ((hmem 7927).mp h7927).2.2.2
            (fun w hw => le_trans (by norm_num) (hge w hw)) n607
        · exact node_pair_out hP hNS hK hKr hKK1 hNb hDη E hm20 T3 T5 hs m3 m5 m7 m19 m31 m223
            m991 m1783 n607 h7927
      · refine ⟨hm48, h991, h1783, not_le.mp hη, fun q hq hqn hlt => ?_⟩
        by_cases hq2 : q = 2
        · exact Or.inl hq2
        · exact Or.inr (gap1783 hP hNS hK hKK1 E hA8 q
            (mem q hq hqn (lt_trans hlt (by norm_num)) hq2) hlt)
    · have n1783 : 1783 ∉ P := fun hx => h1783 ((hmem 1783).mp hx).2.2.1
      exact (node991 hP hNS hK hKr hKK1 hNb hD E hm20 T3 T5 hs m3 m5 m7 m19 m31 m223 m991
        n607 n1783).elim
  · have n991 : 991 ∉ P := fun hx => h991 ((hmem 991).mp hx).2.2.1
    by_cases h1783 : 1783 ∣ n
    · have m1783 := mem 1783 (by norm_num) h1783 (by norm_num) (by norm_num)
      exact (node1783 hP hNS hK hKr hKK1 hNb hD E hm20 T3 T5 hs m3 m5 m7 m19 m31 m223 m1783
        n607 n991).elim
    · have n1783 : 1783 ∉ P := fun hx => h1783 ((hmem 1783).mp hx).2.2.1
      exact (node223 hP hNS hK hKr hKK1 hNb hY E hm16 T3 T5 hs m3 m5 m7 m19 m31 m223 n607
        n991 n1783).elim

end OMA.Linear19PrimeForkPrior

/- The size of each repeated prime depends on the number of repeated primes.
The one-factor bound follows @cbastean's admissibility proof in PR #48057. -/

namespace OMA.Linear19CardCut

theorem size {S : Finset ℕ}
    (den : ∀ z∈S, S.card+3 ≤ z)
    (adm : (∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    {u : ℕ} (hu : u∈S) : 6299 + 2101*S.card ≤ 4*u := by
  have dq (w : ℕ) (hw : w∈S) : (S.card:ℚ)+3 ≤ w := by exact_mod_cast den w hw
  have one : ∀ w ∈ S, (1 : ℚ) ≤ ((w:ℚ)+1) / ((w:ℚ)-2-(S.card:ℚ)) := by
    intro w hw
    have := dq w hw
    rw [le_div_iff₀ (by linarith)]
    linarith
  have bound := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun w : ℕ => ((w:ℚ)+1)/((w:ℚ)-2-(S.card:ℚ)))
    (Finset.singleton_subset_iff.mpr hu)
    (fun w hw => by rw [Finset.mem_singleton] at hw; subst w; exact zero_le_one.trans (one u hu))
    (fun w hw _ => one w hw)
  rw [Finset.prod_singleton] at bound
  have total := bound.trans adm
  have := dq u hu
  rw [div_le_iff₀ (by linarith)] at total
  exact_mod_cast (show (6299:ℚ)+2101*S.card ≤ 4*u by linarith)

theorem seed {S : Finset ℕ} {r a : ℕ}
    (den : ∀ z∈S, S.card+3 ≤ z)
    (adm : (∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (card : 2 ≤ S.card) (mem : r∈S) (prime : r.Prime) (mod3 : r%3=2)
    (h16 : 16 ∣ a) (binary : r ∣ 2^a + 1) : 2657 ≤ r := by
  have lower := size den adm mem
  have nd : r≠2 := by omega
  obtain ⟨k,hk⟩ := h16
  have d : r ∣ (2^k)^(2^4)+1 := by
    rw [← pow_mul, show (2:ℕ)^4=16 by decide, Nat.mul_comm k, ←hk]
    exact binary
  obtain ⟨h,hh⟩ := Nat.pow_pow_add_primeFactors_one_lt prime nd d
  norm_num at hh
  omega

end OMA.Linear19CardCut

/- In the simultaneous 991 and 1783 branch of PR #6451, five small simple
prime valuations are fully committed. The linear 19 supplier therefore
lies above the first possible product 38 times a remaining small factor. -/
namespace OMA.Linear19Floor
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2
  (prod_eq_two_mul_up factorization_eq_one_of_notMem unique_factor_of_simple_prime)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
private theorem table (j : Fin 10) : let u := 38*2^(j:ℕ)-1
    2100≤u → u%3=1 → ¬u.Prime := by
  fin_cases j <;> norm_num1 <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
private theorem limited {z n : ℕ} (zp : z.Prime) (large : 2100≤z) (z3 : z%3=1)
    (z19 : z%19=18) (square : ¬19^2∣z+1) (zn : z+1∣2*n)
    (gap : ∀q:ℕ,q.Prime→q∣n→q<1899→q=2∨q=3∨q=5∨q=7∨q=19∨q=31∨q=223∨q=991∨q=1783)
    (spent : ∀q∈({3,5,7,31,223}:Finset ℕ), ¬q∣z+1) : 37657≤z := by
  by_contra! small
  have zo := zp.odd_of_ne_two (by omega)
  have even : 2∣z+1 := by obtain ⟨x,hx⟩ := zo; exact ⟨x+1,by omega⟩
  obtain ⟨k,hk⟩ := (show Nat.Coprime 2 19 by decide).mul_dvd_of_dvd_of_dvd even (show 19∣z+1 by omega)
  change z+1=38*k at hk
  have kp : k≠0 := by omega
  let j := padicValNat 2 k
  let m := Nat.divMaxPow k 2
  have de : 2^j*m=k := Nat.pow_padicValNat_mul_divMaxPow 2 k
  have mk : m∣k := ⟨2^j,by rw [←de,Nat.mul_comm]⟩
  have no2 : ¬2∣m := Nat.not_dvd_divMaxPow (by decide) kp
  have one : m=1 := by
    by_contra notOne
    let r := m.minFac
    have rp : r.Prime := Nat.minFac_prime notOne
    have dm : r∣m := Nat.minFac_dvd m
    have dk := dm.trans mk
    have rz : r∣z+1 := hk ▸ dvd_mul_of_dvd_right dk 38
    have r2 : r≠2 := fun eq => no2 (eq ▸ dm)
    have rn := (rp.dvd_mul.mp (rz.trans zn)).resolve_left
      (fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))
    have lk : r≤k := Nat.le_of_dvd (Nat.pos_of_ne_zero kp) dk
    have tiny : r<991 := by omega
    have r19 : r≠19 := by
      intro h
      rw [h] at dk
      obtain ⟨v,hv⟩ := dk
      apply square
      exact ⟨2*v,by rw [hk,hv]; ring⟩
    have rr := gap r rp rn (by omega)
    have mem : r∈({3,5,7,31,223}:Finset ℕ) := by
      simp only [mem_insert,mem_singleton]
      omega
    exact spent r mem rz
  have pow : 2^j=k := by simpa only [one,mul_one] using de
  have jlow : j<10 := by
    by_contra! high
    have le := Nat.pow_le_pow_right (by decide : 0<2) high
    change 1024≤2^j at le
    omega
  have eq : 38*2^j-1=z := by rw [pow]; omega
  have reject := table ⟨j,jlow⟩
  change 2100≤38*2^j-1 → (38*2^j-1)%3=1 → ¬(38*2^j-1).Prime at reject
  rw [eq] at reject
  exact reject large z3 zp

private theorem minimum {p k : ℕ} (hk : 0<k) (h : 6299+2101*k≤4*p) : 2100≤p := by omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem actual {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (small : ∀p∈S,128≤p ∧ S.card+3≤p)
    (prod : (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (gap : ∀q:ℕ,q.Prime→q∣n→q<1899→q=2∨q=3∨q=5∨q=7∨q=19∨q=31∨q=223∨q=991∨q=1783)
    (hz : z∈S) (z3 : z%3=1) (z19 : z%19=18) (eodd : Odd (n.factorization z))
    (exact19 : ¬19^2∣1+z^n.factorization z) : 37657≤z := by
  have nonempty := Finset.card_pos.mpr (show S.Nonempty from ⟨z,hz⟩)
  have big (p : ℕ) (hp : p∈S) : 2100≤p := by
    have size := OMA.Linear19CardCut.size (fun w hw => (small w hw).2) prod hp
    exact minimum nonempty size
  obtain ⟨zp,_,zd⟩ := (hS z).mp hz
  have shift : z+1∣1+z^n.factorization z := by
    simpa [Nat.add_comm] using eodd.nat_add_dvd_pow_add_pow (x:=z) (y:=1)
  have mz := zp.mem_primeFactors ((dvd_pow_self z (by decide : 2≠0)).trans zd) hn.2.ne'
  have zn : z+1∣2*n := by
    rw [←prod_eq_two_mul_up hn]
    exact shift.trans (dvd_prod_of_mem (fun p => 1+p^n.factorization p) mz)
  apply limited zp (big z hz) z3 z19 (fun h => exact19 (h.trans shift)) zn gap
  have vf {p : ℕ} (pp : p.Prime) (p2 : p≠2) (d : p∣n) (lp : p<2100) :=
    factorization_eq_one_of_notMem hn.2 hS pp p2 d (fun h => (Nat.not_le_of_gt lp) (big p h))
  have block (q r : ℕ) (pq : q.Prime) (q2 : q≠2) (dq : q∣n) (lq : q<2100)
      (pr : r.Prime) (r2 : r≠2) (dr : r∣n) (lr : r<2100) (feeds : q∣1+r) : ¬q∣z+1 := by
    have eq := vf pq q2 dq lq
    obtain ⟨w,_,_,only⟩ := unique_factor_of_simple_prime hn pq q2 eq
    have mr := pr.mem_primeFactors dr hn.2.ne'
    have used : q∣1+r^n.factorization r := by rw [vf pr r2 dr lr,pow_one]; exact feeds
    have same : w=r := by
      by_contra h
      exact only r (mem_erase.mpr ⟨Ne.symm h,mr⟩) used
    subst w
    have zr : z≠r := (lt_of_lt_of_le lr (big z hz)).ne'
    exact fun d => only z (mem_erase.mpr ⟨zr,mz⟩) (d.trans shift)
  intro q hq
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with h|h|h|h|h <;> subst q
  · exact block 3 5 (by norm_num1) (by norm_num1) h3 (by norm_num1) (by norm_num1) (by norm_num1) h5 (by norm_num1) (by norm_num1)
  · exact block 5 19 (by norm_num1) (by norm_num1) h5 (by norm_num1) (by norm_num1) (by norm_num1) h19 (by norm_num1) (by norm_num1)
  · exact block 7 223 (by norm_num1) (by norm_num1) h7 (by norm_num1) (by norm_num1) (by norm_num1) h223 (by norm_num1) (by norm_num1)
  · exact block 31 991 (by norm_num1) (by norm_num1) h31 (by norm_num1) (by norm_num1) (by norm_num1) h991 (by norm_num1) (by norm_num1)
  · exact block 223 1783 (by norm_num1) (by norm_num1) h223 (by norm_num1) (by norm_num1) (by norm_num1) h1783 (by norm_num1) (by norm_num1)

end OMA.Linear19Floor

/- The contribution left after removing two large members of a thick repeated support. -/

namespace OMA.Linear19Harmonic

open Finset

private theorem product_upper (T : Finset ℕ) (w : ℕ → ℚ) (nonneg : ∀p∈T, 0≤w p) :
    (∏p∈T,(1+w p))*(1-∑p∈T,w p) ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have non (q : ℕ) (hq : q∈T) := nonneg q (mem_insert_of_mem hq)
    have rest := ih non
    have wp := nonneg p (mem_insert_self _ _)
    have wt := sum_nonneg non
    have prod : 0 ≤ ∏q∈T,(1+w q) := prod_nonneg (fun q hq => by linarith [non q hq])
    rw [sum_insert hp,prod_insert hp]
    nlinarith only [rest,mul_nonneg prod (mul_nonneg wp (add_nonneg wt wp))]

theorem reciprocal {S : Finset ℕ} (thick : (2501:ℚ)/2500 < ∏p∈S,(1+5/(p:ℚ))) :
    (1:ℚ)/12505 < ∑p∈S,(1:ℚ)/(p:ℚ) := by
  by_contra! small
  have budget := product_upper S (fun p => 5/(p:ℚ)) (fun _ _ => by positivity)
  have scale : (∑p∈S,5/(p:ℚ)) = 5*(∑p∈S,1/(p:ℚ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have rest : (2500:ℚ)/2501 ≤ 1-∑p∈S,5/(p:ℚ) := by linarith
  have prod : 0 ≤ ∏p∈S,(1+5/(p:ℚ)) := by positivity
  have ht := mul_lt_mul_of_pos_right thick (by norm_num : (0:ℚ)<2500/2501)
  have hle := mul_le_mul_of_nonneg_left rest prod
  linarith

theorem witness {S : Finset ℕ} {z r K : ℕ} (hz : z∈S) (hr : r∈S) (ne : z≠r) (pos : 0<K)
    (budget : 1/(z:ℚ)+1/(r:ℚ)+1/(K:ℚ) ≤ 1/12505)
    (thick : (2501:ℚ)/2500 < ∏p∈S,(1+5/(p:ℚ))) :
    ∃ w∈S, w≠z ∧ w≠r ∧ w<K*(S.card-2) := by
  by_contra! none
  let T := (S.erase z).erase r
  let f := fun p : ℕ => 1/(p:ℚ)
  have mr : r∈S.erase z := Finset.mem_erase.mpr ⟨ne.symm,hr⟩
  have card : T.card = S.card-2 := by
    simp only [T,Finset.card_erase_of_mem mr,Finset.card_erase_of_mem hz]
    omega
  have total1 := Finset.sum_erase_add S f hz
  have total2 := Finset.sum_erase_add (S.erase z) f mr
  change (∑ w∈T, f w) + f r = _ at total2
  have rem : (∑w∈T, f w) ≤ 1/(K:ℚ) := by
    by_cases empty : T=∅
    · simp [empty]
    have tpos : 0<T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    have pK : (0:ℚ)<K := by exact_mod_cast pos
    have pT : (0:ℚ)<T.card := by exact_mod_cast tpos
    calc
      _ ≤ ∑w∈T,1/((K:ℚ)*T.card) := by
        apply Finset.sum_le_sum
        intro w hw
        obtain ⟨wr,hz'⟩ := Finset.mem_erase.mp hw
        obtain ⟨wz,mem⟩ := Finset.mem_erase.mp hz'
        have low := none w mem wz wr
        rw [← card] at low
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast low)
      _ = 1/(K:ℚ) := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        field_simp
  have mass := reciprocal thick
  change (1:ℚ)/12505 < ∑ x∈S,f x at mass
  change f z + f r + 1/(K:ℚ) ≤ 1/12505 at budget
  linarith

theorem from_floors {S : Finset ℕ} {z r Z R K : ℕ} (mz : z∈S) (mr : r∈S) (ne : z≠r)
    (hz : Z≤z) (hr : R≤r) (zp : 0<Z) (rp : 0<R) (kp : 0<K)
    (num : 1/(Z:ℚ)+1/(R:ℚ)+1/(K:ℚ) ≤ 1/12505)
    (thick : (2501:ℚ)/2500 < ∏p∈S,(1+5/(p:ℚ))) :
    ∃ w∈S, w≠z ∧ w≠r ∧ w<K*(S.card-2) := by
  apply witness mz mr ne kp _ thick
  have lz : 1/(z:ℚ) ≤ 1/(Z:ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast zp) (by exact_mod_cast hz)
  have lr : 1/(r:ℚ) ≤ 1/(R:ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast rp) (by exact_mod_cast hr)
  linarith

theorem general {S : Finset ℕ} {z r : ℕ} (mz : z∈S) (mr : r∈S) (ne : z≠r)
    (hz : 37657≤z) (hr : 65537≤r) (thick : (2501:ℚ)/2500 < ∏p∈S,(1+5/(p:ℚ))) :
    ∃ w∈S, w≠z ∧ w≠r ∧ w<26210*(S.card-2) :=
  from_floors mz mr ne hz hr (by decide) (by decide) (by decide) (by norm_num) thick

theorem even_case {S : Finset ℕ} {z r : ℕ} (mz : z∈S) (mr : r∈S) (ne : z≠r)
    (hz : 201836≤z) (hr : 65537≤r) (thick : (2501:ℚ)/2500 < ∏p∈S,(1+5/(p:ℚ))) :
    ∃ w∈S, w≠z ∧ w≠r ∧ w<16736*(S.card-2) :=
  from_floors mz mr ne hz hr (by decide) (by decide) (by decide) (by norm_num) thick

end OMA.Linear19Harmonic

/- The thin-product reciprocal bound of the merged thin branch, applied to
two distinct repeated prime divisors related by a shifted-power factor. -/
namespace OMA.Linear19Spacing
open Finset

private theorem linear_le_product (S : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ z ∈ S, 0 ≤ f z) :
    1 + ∑ z ∈ S, f z ≤ ∏ z ∈ S, (1 + f z) := by
  induction S using Finset.induction with
  | empty => simp
  | insert z T hz ih =>
    rw [Finset.sum_insert hz, Finset.prod_insert hz]
    have h := ih (fun t ht => hf t (Finset.mem_insert_of_mem ht))
    have hsum : 0 ≤ ∑ t ∈ T, f t :=
      Finset.sum_nonneg fun t ht => hf t (Finset.mem_insert_of_mem ht)
    have hz' := hf z (Finset.mem_insert_self z T)
    nlinarith [mul_nonneg hz' hsum, mul_le_mul_of_nonneg_left h hz']

theorem card_bound {S : Finset ℕ}
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101/2097) :
    ((S.card : ℚ) + 3) * (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4/2097 := by
  have cmp : ∏ z ∈ S, (1 + ((S.card : ℚ) + 3) / (z : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hzk : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm z hz).2
    have hk0 : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
    have hden : 0 < (z : ℚ) - 2 - S.card := by linarith
    have hzpos : 0 < (z : ℚ) := by linarith
    rw [show 1 + ((S.card : ℚ) + 3) / (z : ℚ) = ((z : ℚ) + S.card + 3) / z by
      field_simp; ring]
    rw [div_le_div_iff₀ hzpos hden]
    nlinarith
  have lin := linear_le_product S (fun z => ((S.card : ℚ) + 3) / (z : ℚ))
    (fun _ _ => by positivity)
  have eqn : ∑ z ∈ S, (((S.card : ℚ) + 3) / (z : ℚ)) =
      ((S.card : ℚ) + 3) * (∑ z ∈ S, 1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith


theorem scaled {S : Finset ℕ} {z r C : ℕ} (hadm : ∀w∈S,128≤w ∧ S.card+3≤w)
    (prod : (∏w∈S, (((w:ℚ)+1)/((w:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (hz : z∈S) (hr : r∈S) (distinct : z≠r) (size : C*r≤z+1) :
    2097*(S.card+3)*(C+1) ≤ 4*(z+1) := by
  have sub : ({z,r}:Finset ℕ)⊆S := by
    intro w hw
    obtain h | h := mem_insert.mp hw
    · exact h ▸ hz
    · exact (mem_singleton.mp h) ▸ hr
  have two : (∑w∈({z,r}:Finset ℕ), 1/(w:ℚ)) ≤ ∑w∈S,1/(w:ℚ) :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  rw [sum_insert (by simpa only [mem_singleton] using distinct),sum_singleton] at two
  have zp : (0:ℚ)<z := by exact_mod_cast (by have := (hadm z hz).1; omega : 0<z)
  have rp : (0:ℚ)<r := by exact_mod_cast (by have := (hadm r hr).1; omega : 0<r)
  have a : (C:ℚ)/((z:ℚ)+1) ≤ 1/r := by
    rw [div_le_div_iff₀ (by positivity) rp,one_mul]
    exact_mod_cast size
  have b : (1:ℚ)/((z:ℚ)+1) ≤ 1/z := one_div_le_one_div_of_le zp (by linarith)
  have addb : ((C:ℚ)+1)/((z:ℚ)+1) ≤ ∑w∈S,1/(w:ℚ) := by
    rw [add_div]
    linarith
  have bnd := (mul_le_mul_of_nonneg_left addb (by positivity : 0≤(S.card:ℚ)+3)).trans (card_bound hadm prod)
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)] at bnd
  exact_mod_cast (by linarith : (2097:ℚ)*((S.card:ℚ)+3)*((C:ℚ)+1) ≤ 4*((z:ℚ)+1))

theorem nineteen_factor {z r : ℕ} (pr : r.Prime) (r2 : r≠2) (r19 : r≠19)
    (hz : z%19=18) (rd : r∣z+1) :
    (19*2^padicValNat 2 (z+1))*r ≤ z+1 := by
  let t := padicValNat 2 (z+1)
  let m := Nat.divMaxPow (z+1) 2
  have eq : z+1=2^t*m := (Nat.pow_padicValNat_mul_divMaxPow 2 (z+1)).symm
  have d19 : 19∣z+1 := by omega
  rw [eq] at d19 rd
  have mr := ((Nat.coprime_primes pr Nat.prime_two).mpr r2).pow_right t |>.dvd_of_dvd_mul_left rd
  have mn := (show Nat.Coprime 19 2 by decide).pow_right t |>.dvd_of_dvd_mul_left d19
  have mul := ((Nat.coprime_primes (by decide : Nat.Prime 19) pr).mpr (Ne.symm r19)).mul_dvd_of_dvd_of_dvd mn mr
  have with_two := Nat.mul_dvd_mul_left (2^t) mul
  rw [←eq] at with_two
  change (19*2^t)*r ≤ z+1
  calc
    _ = 2^t*(19*r) := by ring
    _ ≤ z+1 := Nat.le_of_dvd (by omega) with_two

end OMA.Linear19Spacing

/- A dyadic witness outside the six fixed odd primes has incoming and outgoing odd prime factors.
The residue, odd-inflow, and consumed-5 arguments follow @kumagi, PR #72898, for a general witness. -/

namespace OMA.Linear19Downstream

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2
  (prod_eq_two_mul_up factorization_eq_one_of_notMem unique_factor_of_simple_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1 (kernel_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.RepeatedSourceCore (adm_ge_2100)

private lemma prime_two_mod_three {u : ℕ} (hu : u % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ p % 3 = 2 := by
  induction u using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_rfl, hu⟩
  | mul u v ihu ihv =>
    by_cases h : u % 3 = 2
    · obtain ⟨p, hp, hd, hpm⟩ := ihu h
      exact ⟨p, hp, hd.mul_right v, hpm⟩
    · have hv : v % 3 = 2 := by
        rw [Nat.mul_mod] at hu
        have h₁ := Nat.mod_lt u (by decide : 0 < 3)
        have h₂ := Nat.mod_lt v (by decide : 0 < 3)
        interval_cases (u % 3) <;> interval_cases (v % 3) <;> omega
      obtain ⟨p, hp, hd, hpm⟩ := ihv hv
      exact ⟨p, hp, hd.mul_left u, hpm⟩

/-- If the binary valuation of `z+1` is even, its odd part has a prime `2 mod 3`. -/
theorem opposite_residue_factor {z t m : ℕ} (hz : z % 3 = 1) (ht : Even t) (hm : Odd m)
    (he : z + 1 = 2 ^ t * m) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m ∧ p % 3 = 2 := by
  obtain ⟨k, rfl⟩ := ht
  have htwo : 2 ^ (k + k) ≡ 1 [MOD 3] := by
    have h : (2 ^ 2 : ℕ) ≡ 1 [MOD 3] := by decide
    rw [← two_mul, pow_mul]
    simpa only [one_pow] using h.pow k
  have h1 := htwo.mul (Nat.ModEq.refl m)
  rw [one_mul, ← he] at h1
  have h2 : (z + 1) % 3 = 2 := by omega
  have h2' : z + 1 ≡ 2 [MOD 3] := by simpa [Nat.ModEq] using h2
  have h3' : m ≡ 2 [MOD 3] := h1.symm.trans h2'
  have h3 : m % 3 = 2 := by simpa [Nat.ModEq] using h3'
  obtain ⟨p, hp, hd, hp3⟩ := prime_two_mod_three h3
  exact ⟨p, hp, fun hn => by subst p; exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hd), hd, hp3⟩

/-- An odd prime `3 mod 4` cannot divide a component with even exponent. -/
theorem odd_power_for_three_mod_four {p q e : ℕ} (hp : p.Prime) (h4 : p % 4 = 3)
    (hd : p ∣ 1 + q ^ e) : Odd e := by
  by_contra he
  obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp he
  let : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := (q : ZMod p)^k
  have hx := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hx
  have hs : x ^ 2 = -1 := by
    dsimp [x]
    rw [← pow_mul, show k * 2 = k + k by omega]
    linear_combination hx
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h₂ : (2 : ZMod p) = 0 := by linear_combination -h
    have hd2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h₂)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  have hpower : x ^ (p - 1) = -1 := by
    have e' : p - 1 = 2 * (2 * (p/4) + 1) := by omega
    rw [e', pow_mul, hs, pow_add, pow_one, pow_mul]
    norm_num
  have hx0 : x ≠ 0 := fun hz => by rw [hz, zero_pow (by decide)] at hs; simp at hs
  exact hneg (hpower.symm.trans (ZMod.pow_card_sub_one_eq_one hx0))

/-- A repeated `3 mod 4` prime has an odd-exponent incoming supplier. -/
private theorem odd_incoming_supplier {n z : ℕ} (hn : n ≠ 0) (hz : z.Prime) (hz4 : z % 4 = 3)
    (hzn : z ∣ n)
    (hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    ∃ q ∈ n.primeFactors, q ≠ z ∧ Odd (n.factorization q) ∧ z ∣ 1 + q ^ n.factorization q := by
  have hd : z ∣ 2*n := hzn.mul_left 2
  rw [← hbal] at hd
  obtain ⟨q, hq, hqd⟩ := hz.prime.dvd_finsetProd_iff _ |>.mp hd
  refine ⟨q, hq, ?_, odd_power_for_three_mod_four hz hz4 hqd, hqd⟩
  rintro rfl
  have hfac := hz.factorization_pos_of_dvd hn hzn
  have := Nat.dvd_add_iff_left (dvd_pow dvd_rfl hfac.ne') |>.mpr hqd
  exact hz.not_dvd_one this

private theorem mod_four_of_even_valuation {z t m : ℕ} (hz : z % 2 = 1) (ht : Even t)
    (hm : Odd m) (he : z + 1 = 2 ^ t * m) : z % 4 = 3 := by
  have htpos : 0 < t := by
    cases t with
    | zero =>
      simp at he
      have hmo := Nat.odd_iff.mp hm
      omega
    | succ t => exact Nat.zero_lt_succ t
  have ht2 : 2 ≤ t := by obtain ⟨j, hj⟩ := ht; omega
  have h₄ : 4 ∣ z + 1 := by
    rw [he]
    exact (pow_dvd_pow 2 ht2).mul_right m
  have := Nat.mod_eq_zero_of_dvd h₄
  omega

private theorem five_already_supplied {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (f5 : n.factorization 5 = 1) (f19 : n.factorization 19 = 1)
    (m19 : 19 ∈ n.primeFactors) (mz : z ∈ n.primeFactors) (hzne : z ≠ 19) :
    ¬ 5 ∣ 1 + z ^ n.factorization z := by
  obtain ⟨q, -, -, huniq⟩ := unique_factor_of_simple_prime hn Nat.prime_five (by decide) f5
  have eq19 : q = 19 := by
    by_contra hne
    exact huniq 19 (mem_erase.mpr ⟨Ne.symm hne, m19⟩) (by norm_num [f19])
  subst q
  exact huniq z (mem_erase.mpr ⟨hzne,mz⟩)

set_option maxHeartbeats 800000 in
theorem consequences {n t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsmall : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hprod : (∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (ha : 16 ≤ padicValNat 2 n) (h16 : 16 ∣ padicValNat 2 n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hsupport : ∀ p ∈ n.primeFactors, p≠2 → p≠3 → p≠5 → p∉S → p%3=1)
    (ht : t ∈ n.primeFactors \ ({2,3,5,7,19,31,223} : Finset ℕ))
    (h3 : t%3=1) (hv : Even (padicValNat 2 (t+1))) (ho : Odd (n.factorization t)) :
    t%4=3 ∧
      (∃ u∈S, u%3=2 ∧ Even (n.factorization u) ∧ u ∣ t+1 ∧ 4*u ≤ t+1) ∧
      (∃ q∈n.primeFactors \ ({2,3,5,7,19,31,223} : Finset ℕ), q≠t ∧
        Odd (n.factorization q) ∧ t ∣ 1+q^n.factorization q) := by
  let v := padicValNat 2 (t+1)
  let m := Nat.divMaxPow (t+1) 2
  have hm : Odd m := Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_divMaxPow
    (by decide) (Nat.succ_ne_zero t) (even_iff_two_dvd.mp h))
  have he : t + 1 = 2^v * m := (Nat.pow_padicValNat_mul_divMaxPow 2 (t+1)).symm
  obtain ⟨htmem,hout⟩ := mem_sdiff.mp ht
  have htp := Nat.prime_of_mem_primeFactors htmem
  have ht2 : t ≠ 2 := by rintro rfl; exact hout (by decide)
  have ht19 : t ≠ 19 := by rintro rfl; exact hout (by decide)
  have ht4 := mod_four_of_even_valuation (htp.eq_two_or_odd.resolve_left ht2) hv hm he
  have hbal := prod_eq_two_mul_up hn
  have shift : t+1 ∣ 1+t^n.factorization t := by
    simpa [Nat.add_comm] using ho.nat_add_dvd_pow_add_pow (x:=t) (y:=1)
  have shiftN : t+1 ∣ 2*n := by
    rw [←hbal]
    exact shift.trans (dvd_prod_of_mem (fun q => 1+q^n.factorization q) htmem)
  have big := adm_ge_2100 (fun z h => ⟨((hS z).mp h).1,hsmall z h⟩) hprod
  have simple {q : ℕ} (hq : q.Prime) (ne : q ≠ 2) (d : q ∣ n) (small : q < 2100) :
      n.factorization q = 1 :=
    factorization_eq_one_of_notMem hn.2 hS hq ne d (fun mem => (not_le_of_gt small) (big q mem))
  have no5 : ¬5 ∣ t+1 := fun d => five_already_supplied hn
    (simple (by decide) (by decide) h5 (by decide)) (simple (by decide) (by decide) h19 (by decide))
    (Nat.mem_primeFactors.mpr ⟨by decide,h19,hn.2.ne'⟩) htmem ht19 (d.trans shift)
  obtain ⟨u,up,u2,ud,u3⟩ := opposite_residue_factor h3 hv hm he
  have udt : u ∣ t+1 := by rw [he]; exact ud.mul_left _
  have un : u ∣ n := (up.dvd_mul.mp (udt.trans shiftN)).resolve_left
    (fun h => u2 (le_antisymm (Nat.le_of_dvd (by decide) h) up.two_le))
  have us : u ∈ S := by
    by_contra h
    have hne5 : u ≠ 5 := fun h => no5 (h ▸ udt)
    have := hsupport u (up.mem_primeFactors un hn.2.ne') u2 (by omega) hne5 h
    omega
  have four : 4*u ≤ t+1 := by
    have twopos : 0 < v := by
      by_contra! zero
      have v0 : v=0 := by omega
      rw [v0,pow_zero,one_mul] at he
      have := Nat.odd_iff.mp hm
      omega
    have two : 2 ≤ v := by obtain ⟨k,hk⟩ := hv; change v=k+k at hk; omega
    have p4 : 2^2 ≤ 2^v := Nat.pow_le_pow_right (by decide) two
    have um : u ≤ m := Nat.le_of_dvd hm.pos ud
    rw [he]
    exact Nat.mul_le_mul p4 um
  refine ⟨ht4,⟨u,us,u3,(kernel_seed hn hS hsmall hprod ha).2 u us u3,udt,four⟩,?_⟩
  obtain ⟨q,qmem,qt,qo,qd⟩ := odd_incoming_supplier hn.2.ne' htp ht4
    (Nat.dvd_of_mem_primeFactors htmem) hbal
  refine ⟨q,mem_sdiff.mpr ⟨qmem,?_⟩,qt,qo,qd⟩
  intro fixed
  have q2 : q ≠ 2 := by
    rintro rfl
    have ev : Even (n.factorization 2) := by
      rw [Nat.factorization_def _ Nat.prime_two, even_iff_two_dvd]
      exact (by decide : 2 ∣ 16).trans h16
    exact Nat.not_even_iff_odd.mpr qo ev
  have small : q ≤ 223 := by
    simp only [mem_insert,mem_singleton] at fixed
    omega
  have eq := simple (Nat.prime_of_mem_primeFactors qmem) q2 (Nat.dvd_of_mem_primeFactors qmem) (by omega)
  rw [eq,pow_one] at qd
  have := Nat.le_of_dvd (show 0<1+q by omega) qd
  have := big u us
  omega

theorem seed_size {u t a : ℕ} (hp : u.Prime) (hu : u ≠ 2)
    (seed : u ∣ 2^a + 1) (size : 4*u ≤ t+1) :
    4*(2^(padicValNat 2 a + 1)+1) ≤ t+1 := by
  have de := (Nat.pow_padicValNat_mul_divMaxPow 2 a).symm
  have d : u ∣ (2 ^ Nat.divMaxPow a 2) ^ (2 ^ padicValNat 2 a) + 1 := by
    simpa only [← pow_mul, Nat.mul_comm (Nat.divMaxPow a 2), ← de] using seed
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hu d
  have nonzero : k ≠ 0 := by
    rintro rfl
    simp only [Nat.zero_mul,Nat.zero_add] at hk
    exact hp.ne_one hk
  have non : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr nonzero
  have le := Nat.mul_le_mul_right (2^(padicValNat 2 a+1)) non
  simp only [Nat.one_mul] at le
  exact (Nat.mul_le_mul_left 4 (show 2^(padicValNat 2 a+1)+1 ≤ u by omega)).trans size

end OMA.Linear19Downstream

/- At even binary valuation of the linear 19-supplier's successor, the thinness
of the repeated-prime support forces a lower bound on the supplier itself. -/
namespace OMA.Linear19Spacing
open Finset

private theorem absolute_floor {z : ℕ} (h : 807345≤4*(z+1)) : 201836≤z := by omega

theorem actual {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (small : ∀p∈S,128≤p ∧ S.card+3≤p)
    (prod : (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (ha : 16≤padicValNat 2 n) (four : 16∣padicValNat 2 n)
    (h5 : 5∣n) (h19 : 19∣n) (rest : ∀p∈n.primeFactors,p≠2→p≠3→p≠5→p∉S→p%3=1)
    (hz : z∈S) (z3 : z%3=1) (z19 : z%19=18) (eodd : Odd (n.factorization z))
    (teven : Even (padicValNat 2 (z+1))) :
    2097*(S.card+3)*(19*2^padicValNat 2 (z+1)+1) ≤ 4*(z+1) ∧ 201836≤z := by
  obtain ⟨zp,z2,zd⟩ := (hS z).mp hz
  have extra : z∈n.primeFactors \ ({2,3,5,7,19,31,223}:Finset ℕ) := by
    refine mem_sdiff.mpr ⟨zp.mem_primeFactors ((dvd_pow_self _ (by decide : 2≠0)).trans zd) hn.2.ne',?_⟩
    intro b
    simp only [mem_insert,mem_singleton] at b
    rcases b with h|h|h|h|h|h|h <;> omega
  obtain ⟨z4,⟨r,rm,r3,_,rd,_⟩,_⟩ :=
    OMA.Linear19Downstream.consequences hn hS small prod ha four h5 h19 rest extra z3 teven eodd
  have ne : z≠r := by omega
  have sz := nineteen_factor ((hS r).mp rm).1 ((hS r).mp rm).2.1 (by omega) z19 rd
  have bound := scaled small prod hz rm ne sz
  refine ⟨bound,?_⟩
  have sub : ({z,r}:Finset ℕ)⊆S := by
    intro q hq
    obtain h|h := mem_insert.mp hq
    · exact h ▸ hz
    · exact (mem_singleton.mp h) ▸ rm
  have k : 2≤S.card := by simpa [ne] using card_le_card sub
  have fourD : 2^2∣z+1 := by omega
  have t2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : z+1≠0)).mp fourD
  rw [Nat.factorization_def _ Nat.prime_two] at t2
  have fourle := Nat.pow_le_pow_right (by decide : 0<2) t2
  have lo := Nat.mul_le_mul (Nat.mul_le_mul_left 2097 (Nat.add_le_add_right k 3))
     (Nat.add_le_add_right (Nat.mul_le_mul_left 19 fourle) 1)
  exact absolute_floor (lo.trans bound)

end OMA.Linear19Spacing

/- Three distinct repeated primes in the linear 19 branch, including a Fermat
divisor of odd multiplicity and a third prime bounded in terms of the cardinality. -/

namespace OMA.Linear19ThreePrimes

theorem actual {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (small : ∀p∈S,128≤p ∧ S.card+3≤p)
    (adm : (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))))≤2101/2097)
    (ha : 16≤padicValNat 2 n) (h16 : 16∣padicValNat 2 n)
    (d3 : 3∣n) (d5 : 5∣n) (d7 : 7∣n) (d19 : 19∣n)
    (rest : ∀p∈n.primeFactors,p≠2 → p≠3 → p≠5 → p∉S → p%3=1)
    (d31 : 31∣n) (d223 : 223∣n) (no607 : ¬607∣n)
    (mz : z∈S) (z3 : z%3=1) (z19 : z%19=18) (eodd : Odd (n.factorization z))
    (exact19 : ¬19^2∣1+z^n.factorization z) :
    let k := padicValNat 2 (padicValNat 2 n)
    3≤S.card ∧ 37657≤z ∧ 4≤k ∧
      ∃r∈S, r≠z ∧ 65537≤r ∧ r%3=2 ∧ r∣2^(2^k)+1 ∧ Odd ((2^(2^k)+1).factorization r) ∧
        ∃w∈S, w≠z ∧ w≠r ∧ w < 26210*(S.card-2) ∧
          (Even (padicValNat 2 (z+1)) → w < 16736*(S.card-2)) := by
  intro k
  have hres := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.kernel_seed hn hS small adm ha).1
  obtain ⟨_,d991,d1783,thick,gap⟩ := Linear19PrimeForkPrior.thick_fork hn hS small adm hres
    d3 d5 d7 d19 ha h16 d31 d223 no607
  have zlo := Linear19Floor.actual hn hS small adm d3 d5 d7 d19 d31 d223 d991 d1783 gap
    mz z3 z19 eodd exact19
  obtain ⟨k4,r,mr,rlo,_,r3,div,odd⟩ := Linear19FermatSupport.large_seed hn hS small adm ha h16 rest
  have ne : z≠r := fun eq => (by decide : (1:ℕ)≠2)
    (z3.symm.trans ((congrArg (fun p : ℕ => p%3) eq).trans r3))
  have three := Linear19FermatSupport.three hn hS small adm ha h16 rest mz z3
    ((by decide : 25010≤37657).trans zlo) thick
  refine ⟨three,zlo,k4,r,mr,ne.symm,rlo,r3,div,odd,?_⟩
  by_cases even : Even (padicValNat 2 (z+1))
  · have zbig := (Linear19Spacing.actual hn hS small adm ha h16 d5 d19 rest mz z3 z19 eodd even).2
    obtain ⟨w,mw,wz,wr,wl⟩ := Linear19Harmonic.even_case mz mr ne zbig rlo thick
    exact ⟨w,mw,wz,wr,wl.trans_le (Nat.mul_le_mul_right _ (by decide)),fun _ => wl⟩
  · obtain ⟨w,mw,wz,wr,wl⟩ := Linear19Harmonic.general mz mr ne zlo rlo thick
    exact ⟨w,mw,wz,wr,wl,fun h => False.elim (even h)⟩

end OMA.Linear19ThreePrimes


/- The cardinality inequality comes from the merged sibling
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2,
which credits the project's UnitaryThickKernel estimate. -/

namespace OMA.Linear19PrimeForkPrior

private theorem product_bounds (s : Finset ℕ) (t : ℕ → ℚ)
    (ht : ∀ i, 0 ≤ t i) :
    1 + ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 + t i) ∧
    (∏ i ∈ s, (1 + t i)) - 1 ≤ (∏ i ∈ s, (1 + t i)) * ∑ i ∈ s, t i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg fun i _ => ht i
    have hp : 1 ≤ ∏ i ∈ s, (1 + t i) := by linarith [ih.1]
    have h₁ := mul_nonneg (ht a) (sub_nonneg.mpr hp)
    have h₂ := mul_nonneg (mul_nonneg (ht a) (by linarith : 0 ≤ ∏ i ∈ s, (1 + t i)))
      (add_nonneg (ht a) hs)
    constructor <;> nlinarith [ih.1, ih.2]

theorem card_le_twenty (S : Finset ℕ)
    (hadm : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : S.card ≤ 20 := by
  by_contra! hc
  have hcard : (21 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hc
  have hsmall := (product_bounds S (fun z => 24 / (z : ℚ)) (by intros; positivity)).1
  have hlarge := (product_bounds S (fun z => 5 / (z : ℚ)) (by intros; positivity)).2
  have hcompare : ∏ z ∈ S, (1 + 24 / (z : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    apply Finset.prod_le_prod (fun z _ => by positivity)
    intro z hz
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hadm z hz
    have hpos : 0 < (z : ℚ) := by linarith
    have hd : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    apply (le_div_iff₀ hd).mpr
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hcard) hpos.le]
  have hsum : (∑ z ∈ S, 24 / (z : ℚ)) = (24 / 5) * ∑ z ∈ S, 5 / (z : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hsum] at hsmall
  have hb : (∑ z ∈ S, 5 / (z : ℚ)) ≤ 5 / 12582 := by
    linarith [hsmall.trans (hcompare.trans hupper)]
  have hp : 0 ≤ ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by linarith
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hb)]

theorem thick_fork_twenty {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hres : ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (ha : 16 ≤ padicValNat 2 n) (h16 : 16 ∣ padicValNat 2 n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : ¬607 ∣ n) :
    S.card ≤ 20 ∧ 48 ≤ padicValNat 2 n ∧ 991 ∣ n ∧ 1783 ∣ n ∧ 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783 := by
  obtain ⟨large,d991,d1783,thick,gap⟩ :=
    thick_fork h hS hadm1 hadm2 hres h3 h5 h7 h19 ha h16 h31 h223 h607
  exact ⟨card_le_twenty S (fun z hz => (hadm1 z hz).2) hadm2 thick,large,d991,d1783,thick,gap⟩

end OMA.Linear19PrimeForkPrior


/- Removing the six prescribed simple odd prime factors and the binary component
from the unitary-perfect product. -/

namespace OMA.LinearSixCore

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2
  (prod_eq_two_mul_up factorization_eq_one_of_notMem)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.RepeatedSourceCore
  (adm_ge_2100)

set_option maxRecDepth 4000 in
theorem data {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 16≤padicValNat 2 n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (size : ∀p∈S, 128≤p ∧ S.card+3≤p)
    (adm : (∏p∈S, (((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (d3 : 3∣n) (d5 : 5∣n) (d7 : 7∣n) (d19 : 19∣n) (d31 : 31∣n) (d223 : 223∣n) :
    let a := padicValNat 2 n
    let P := n.primeFactors \ ({2,3,5,7,19,31,223} : Finset ℕ)
    let x := fun p : ℕ => p^n.factorization p
    ((2^a+1)*2^18*(∏p∈P,(1+x p))=(2*2^a)*131347*(∏p∈P,x p)) ∧
    (∀p∈P, Odd (x p)) ∧ (∀p∈P,x p%3=1) := by
  intro a P x
  let F : Finset ℕ := {3,5,7,19,31,223}
  have divs (p : ℕ) (hp : p∈F) : p∣n := by
    simp only [F,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have small : ∀p∈F,p.Prime ∧ p≠2 ∧ p<2100 := by decide
  have big := adm_ge_2100 (fun z h => ⟨((hS z).mp h).1,size z h⟩) adm
  have simpF {p : ℕ} (hp : p∈F) : n.factorization p=1 := by
    obtain ⟨pr,ne,lt⟩ := small p hp
    exact factorization_eq_one_of_notMem hn.2 hS pr ne (divs p hp)
      (fun mem => (Nat.not_le_of_gt lt) (big p mem))
  have h2 : n.factorization 2=a := Nat.factorization_def n Nat.prime_two
  have sub : insert 2 F ⊆ n.primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · rw [←Nat.support_factorization,Finsupp.mem_support_iff,h2]
      exact Nat.ne_of_gt ((by decide : 0<16).trans_le ha)
    · exact (small p h).1.mem_primeFactors (divs p h) hn.2.ne'
  have twoOut : 2∉F := by decide
  have powers : (∏p∈F,x p)=105*131347 := by
    calc
      _ = ∏p∈F,p := prod_congr rfl fun p hp => by simp only [x,simpF hp,pow_one]
      _ = _ := by decide
  have shifts : (∏p∈F,(1+x p))=105*2^18 := by
    calc
      _ = ∏p∈F,(1+p) := prod_congr rfl fun p hp => by simp only [x,simpF hp,pow_one]
      _ = _ := by decide
  have splitPower : (∏p∈P,x p)*(2^a*(105*131347))=n := by
    have h := Finset.prod_sdiff (f:=x) sub
    rw [prod_insert twoOut,powers,show x 2=2^a by simp [x,h2]] at h
    exact h.trans (Nat.prod_factorization_pow_eq_self hn.2.ne')
  have splitShift : (∏p∈P,(1+x p))*((2^a+1)*(105*2^18))=2*n := by
    have h := Finset.prod_sdiff (f:=fun p => 1+x p) sub
    rw [prod_insert twoOut,shifts,show 1+x 2=2^a+1 by simp [x,h2,Nat.add_comm]] at h
    exact h.trans (prod_eq_two_mul_up hn)
  have bal : (2^a+1)*2^18*(∏p∈P,(1+x p))=(2*2^a)*131347*(∏p∈P,x p) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<105)
    calc
      _ = 2*n := by rw [←splitShift]; ring
      _ = _ := by rw [←splitPower]; ring
  have pr {p : ℕ} (h : p∈P) := Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  have cop {p : ℕ} (hp : p∈P) : Nat.Coprime 3 (x p) := by
    apply Nat.Coprime.pow_right
    apply Nat.coprime_primes (by decide : Nat.Prime 3) (pr hp) |>.mpr
    rintro rfl
    exact (mem_sdiff.mp hp).2 (by decide)
  have tot : Nat.Coprime 3 ((2*2^a)*131347*(∏p∈P,x p)) :=
    ((((by decide : Nat.Coprime 3 2).mul_right ((by decide : Nat.Coprime 3 2).pow_right a)).mul_right
      (by decide)).mul_right (Nat.Coprime.prod_right (fun p h => cop h)))
  have no3 := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp tot
  refine ⟨bal,?_,?_⟩
  · intro p hp
    have ne : p≠2 := by
      rintro rfl
      exact (mem_sdiff.mp hp).2 (by decide)
    exact ((pr hp).odd_of_ne_two ne).pow
  · intro p hp
    have noX := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp (cop hp)
    have noShift : ¬3∣1+x p := by
      intro ds
      apply no3
      rw [←bal]
      exact dvd_mul_of_dvd_right (ds.trans (Finset.dvd_prod_of_mem (fun z => 1+x z) hp)) _
    omega

end OMA.LinearSixCore


/- The ternary and dyadic parities of the six-core ledger force a further odd-exponent supplier. -/

open Finset

namespace OMA.Linear19Parity

theorem ledger_witness {a : ℕ} {P : Finset ℕ} {x : ℕ → ℕ}
    (ha : 0<a) (ae : Even a) (odd : ∀p∈P,Odd (x p)) (res : ∀p∈P,x p%3=1)
    (bal : (2^a+1)*2^18*(∏p∈P,(1+x p)) =
      (2*2^a)*131347*(∏p∈P,x p)) :
    Even P.card ∧ ∃ p∈P, Even ((1+x p).factorization 2) := by
  obtain ⟨k,hk⟩ := even_iff_two_dvd.mp ae
  have two : (2:ZMod 3)^a=1 := by
    rw [hk,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
  have xs (p : ℕ) (hp : p∈P) : (x p:ZMod 3)=1 :=
    (ZMod.natCast_eq_natCast_iff' _ 1 3).mpr (res p hp)
  have y := congrArg (fun v:ℕ => (v:ZMod 3)) bal
  push_cast at y
  rw [two,show (1+1:ZMod 3)*262144=2 by decide,show (2*1:ZMod 3)*131347=2 by decide] at y
  have ls : (∏p∈P,(1+(x p:ZMod 3)))=(-1:ZMod 3)^P.card := by
    calc
      _ = ∏p∈P,(-1:ZMod 3) := prod_congr rfl fun p hp => by rw [xs p hp]; decide
      _ = _ := prod_const _
  have rs : (∏p∈P,(x p:ZMod 3))=1 := prod_eq_one xs
  rw [ls,rs,mul_one] at y
  have ec : Even P.card := by
    rcases Nat.even_or_odd P.card with ev|od
    · exact ev
    · rw [od.neg_one_pow] at y
      exact False.elim ((by decide : (2:ZMod 3)*(-1)≠2) y)
  refine ⟨ec,?_⟩
  have xp : 0<∏p∈P,x p := prod_pos fun p h => (odd p h).pos
  have yp : 0<∏p∈P,(1+x p) := prod_pos fun _ _ => by omega
  have oddval {u : ℕ} (uodd : Odd u) : u.factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp uodd))
  have product : (∏p∈P,x p).factorization 2=0 := by
    rw [Nat.factorization_prod_apply (fun p h => (odd p h).pos.ne')]
    exact sum_eq_zero fun p h => oddval (odd p h)
  have binary : (2^a+1).factorization 2=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨w,hw⟩ := dvd_pow_self 2 ha.ne'
    omega
  have fp (m : ℕ) : (2^m).factorization 2=m := by
    simp [Nat.factorization_pow, Nat.prime_two.factorization_self]
  have constval : (131347:ℕ).factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  have mv {u v : ℕ} (hu : 0<u) (hv : 0<v) :
      (u*v).factorization 2=u.factorization 2+v.factorization 2 := by
    rw [Nat.factorization_mul hu.ne' hv.ne',Finsupp.add_apply]
  have v := congrArg (fun v:ℕ => v.factorization 2) bal
  change ((2^a+1)*2^18*(∏p∈P,(1+x p))).factorization 2 =
    ((2*2^a)*131347*(∏p∈P,x p)).factorization 2 at v
  simp (disch := positivity) only [mv,fp,binary,product,constval,Nat.prime_two.factorization_self,
    Nat.factorization_prod_apply (fun p (_ : p∈P) => by omega : ∀p∈P,1+x p≠0)] at v
  by_contra! none
  have sumOddTerms : (∑p∈P,((1+x p).factorization 2))%2=P.card%2 := by
    rw [Finset.sum_nat_mod]
    have allone (p : ℕ) (hp : p∈P) : ((1+x p).factorization 2)%2=1 := by
      have := none p hp
      exact Nat.odd_iff.mp ((Nat.even_or_odd _).resolve_left this)
    simp [sum_congr rfl allone]
  have card0 := Nat.even_iff.mp ec
  omega

/-- An odd exponent does not change the dyadic valuation of the shifted base. -/
theorem odd_shift {p e : ℕ} (op : Odd p) (oe : Odd e) :
    (1+p^e).factorization 2 = padicValNat 2 (p+1) := by
  obtain ⟨l,rfl⟩ := op
  obtain ⟨k,rfl⟩ := oe
  have forms : ∀k:ℕ, ∃w:ℕ, 1+(2*l+1)^(2*k+1) = (2*l+1+1)*(1+2*w) := by
    intro k
    induction k with
    | zero => exact ⟨0,by simp; omega⟩
    | succ k ih =>
      obtain ⟨w,hw⟩ := ih
      refine ⟨(2*l+1)^2*w+l*(2*l+1),?_⟩
      rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_add]
      linear_combination (2*l+1)^2 * hw
  obtain ⟨w,hw⟩ := forms k
  rw [hw,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (show ¬2∣1+2*w by omega),add_zero,
    Nat.factorization_def _ Nat.prime_two]

/-- Resolve the parity of the exponent and the class of the prime base. -/
theorem witness_shape {p e : ℕ} (op : Odd p) (res : p^e%3=1)
    (ev : Even ((1+p^e).factorization 2)) :
    Odd e ∧ p%3=1 ∧ Even (padicValNat 2 (p+1)) := by
  have oe : Odd e := by
    rcases Nat.even_or_odd e with ⟨w,hw⟩|h
    · obtain ⟨k,hk⟩ := op.pow (n:=w)
      have shape : 1+p^e=2*(2*(k*k+k)+1) := by rw [hw,pow_add,hk]; ring
      have ndiv : ¬2∣2*(k*k+k)+1 := by omega
      rw [shape,Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,
        Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd ndiv] at ev
      exact False.elim ((by decide : ¬Even (1+0:ℕ)) ev)
    · exact h
  have hmod : (p:ZMod 3)^e=1 := by
    simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (p^e) 1 3).mpr res
  have small := Nat.mod_lt p (by decide : 0<3)
  have root : p%3=1 := by
    by_contra bad
    rcases (by omega : p%3=0 ∨ p%3=2) with h|h
    · have v : (p:ZMod 3)=0 := (ZMod.natCast_eq_natCast_iff' p 0 3).mpr h
      rw [v,zero_pow oe.pos.ne'] at hmod
      exact zero_ne_one hmod
    · have v : (p:ZMod 3)=-1 := by
        simpa only [show (2:ZMod 3)=-1 by decide] using
          (show (p:ZMod 3)=2 from (ZMod.natCast_eq_natCast_iff' p 2 3).mpr h)
      rw [v,oe.neg_one_pow] at hmod
      exact (by decide : (-1:ZMod 3)≠1) hmod
  rw [odd_shift op oe] at ev
  exact ⟨oe,root,ev⟩

end OMA.Linear19Parity


/- A second odd-exponent supplier in the previously open odd-valuation branch
of the linear 19-supplier reduction #72898. -/

namespace OMA.Linear19Application
open Finset

theorem witness {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 16≤padicValNat 2 n) (ad : 16∣padicValNat 2 n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (size : ∀p∈S, 128≤p ∧ S.card+3≤p)
    (adm : (∏p∈S, (((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (d3 : 3∣n) (d5 : 5∣n) (d7 : 7∣n) (d19 : 19∣n) (d31 : 31∣n) (d223 : 223∣n) :
    let P := n.primeFactors \ ({2,3,5,7,19,31,223} : Finset ℕ)
    Even P.card ∧ ∃t∈P, Odd (n.factorization t) ∧ t%3=1 ∧ Even (padicValNat 2 (t+1)) := by
  intro P
  obtain ⟨bal,odd,res⟩ := OMA.LinearSixCore.data hn ha hS size adm d3 d5 d7 d19 d31 d223
  have ae : Even (padicValNat 2 n) := even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣16) ad)
  obtain ⟨c,t,ht,w⟩ := OMA.Linear19Parity.ledger_witness (by omega) ae odd res bal
  have m : t∈P := ht
  have ne : t≠2 := by
    rintro rfl
    exact (mem_sdiff.mp m).2 (by decide)
  have pr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp m).1
  exact ⟨c,t,ht,OMA.Linear19Parity.witness_shape (pr.odd_of_ne_two ne) (res t ht) w⟩

theorem distinct {n t z r : ℕ} (te : Odd (n.factorization t))
    (ts : Even (padicValNat 2 (t+1))) (ze : Odd (padicValNat 2 (z+1)))
    (re : Even (n.factorization r)) : t≠z ∧ t≠r := by
  exact ⟨fun h => (Nat.not_odd_iff_even.mpr ts) (h ▸ ze),fun h => (Nat.not_odd_iff_even.mpr re) (h ▸ te)⟩

end OMA.Linear19Application


/- PR #72898 finds an incoming odd-exponent component at a prime congruent to
three modulo four. Quadratic reciprocity excludes all divisors of its entire
outgoing shifted power from supplying any of its prime power. -/
namespace OMA.Linear19Reciprocity
open Finset

private theorem negpow {p q e : ℕ} (hit : q∣1+p^e) : (p:ZMod q)^e=-1 := by
  rw [Nat.add_comm] at hit
  have z : (p:ZMod q)^e+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hit
  exact eq_neg_of_add_eq_zero_left z

theorem child_square {p q e : ℕ} (hp : p.Prime) (h4 : p%4=3) (hq : q.Prime)
    (q2 : q≠2) (odd : Odd e) (hit : q∣1+p^e) : IsSquare (q:ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have neg := negpow hit
  have epos : e≠0 := by obtain ⟨k,hk⟩:=odd; omega
  have ne : p≠q := by
    rintro rfl
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self p epos)).mpr hit)
  have oq := Nat.odd_iff.mp (hq.odd_of_ne_two q2)
  by_cases q1 : q%4=1
  · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one q1 (by omega : p≠2)).mp
    have root : (-(p:ZMod q))^e=1 := by rw [odd.neg_pow,neg,neg_neg]
    obtain ⟨k,hk⟩ := odd
    have square : IsSquare (-(p:ZMod q)) := by
      refine ⟨(-(p:ZMod q))^(k+1),?_⟩
      rw [←pow_add,show k+1+(k+1)=e+1 by omega,pow_succ,root,one_mul]
    have minus := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : q%4≠3)
    simpa using (IsSquare.mul (a:=(-1:ZMod q)) (b:=-(p:ZMod q)) minus square)
  · have q3 : q%4=3 := by omega
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 q3 ne).mpr
    intro sz
    exact ZMod.exists_sq_eq_neg_one_iff.mp (neg ▸ sz.pow e) q3

theorem no_reverse {p q e f : ℕ} (hp : p.Prime) (h4 : p%4=3) (hq : q.Prime)
    (q2 : q≠2) (odd : Odd e) (hit : q∣1+p^e) : ¬p∣1+q^f := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  exact ZMod.exists_sq_eq_neg_one_iff.mp (negpow h ▸ (child_square hp h4 hq q2 odd hit).pow f) h4

private theorem must_be_odd {p q f : ℕ} (hp : p.Prime) (h4 : p%4=3) (h : p∣1+q^f) :
    Odd f := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra no
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp no
  have ss : IsSquare ((q:ZMod p)^f) := ⟨(q:ZMod p)^k,by rw [hk,pow_add]⟩
  exact ZMod.exists_sq_eq_neg_one_iff.mp (negpow h ▸ ss) h4

/-- The entire prime power comes from odd-exponent components whose bases
do not divide the outgoing shift, with binary component excluded. -/
theorem outside_mass {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (h4 : z%4=3) (odd : Odd (n.factorization z)) (even : Even (n.factorization 2)) :
    z^n.factorization z ∣ ∏q∈n.primeFactors.filter (fun q => q≠2 ∧ q≠z ∧
      Odd (n.factorization q) ∧ ¬q∣1+z^n.factorization z ∧ z∣1+q^n.factorization q),
        (1+q^n.factorization q) := by
  classical
  let e := n.factorization
  let keep := fun q : ℕ => q≠2 ∧ q≠z ∧ Odd (e q) ∧ ¬q∣1+z^e z ∧ z∣1+q^e q
  let bad := n.primeFactors.filter (fun q => ¬keep q)
  have pos : e z ≠ 0 := by obtain ⟨k,hk⟩ := odd; change e z = 2*k+1 at hk; omega
  have co : z.Coprime (∏q∈bad,(1+q^e q)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨mem,avoid⟩ := Finset.mem_filter.mp hq
    apply hz.coprime_iff_not_dvd.mpr
    intro incoming
    have qo := must_be_odd hz h4 incoming
    have q2 : q≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr qo) even
    have qz : q≠z := by
      intro eq
      rw [eq] at incoming
      exact hz.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self z pos)).mpr incoming)
    exact avoid ⟨q2,qz,qo,fun child =>
      no_reverse hz h4 (Nat.prime_of_mem_primeFactors mem) q2 odd child incoming,incoming⟩
  have full : z^e z ∣ ∏q∈n.primeFactors,(1+q^e q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.prod_eq_two_mul_up hn]
    exact dvd_mul_of_dvd_right ((hz.pow_dvd_iff_le_factorization hn.2.ne').mpr le_rfl) 2
  rw [←prod_filter_mul_prod_filter_not n.primeFactors keep (fun q => 1+q^e q)] at full
  exact (co.pow_left _).dvd_of_dvd_mul_right full

end OMA.Linear19Reciprocity


/- A small binary supplier determines the exact half-order congruence of the
binary exponent. The dyadic order argument is the direct_order_dvd calculation
of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2, following #8848. -/

namespace OMA.Linear19SmallDirect

private theorem seed_power {a w : ℕ} (dvd : w ∣ 2^a+1) : (2:ZMod w)^a = -1 := by
  have h := (ZMod.natCast_eq_zero_iff (2^a+1) w).mpr dvd
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

private theorem signs {w : ℕ} (hw : 2<w) : (-1:ZMod w)≠1 := by
  intro h
  have z : (2:ZMod w)=0 := by linear_combination -h
  exact (not_le.mpr hw) (Nat.le_of_dvd (by decide)
    ((ZMod.natCast_eq_zero_iff 2 w).mp (by exact_mod_cast z)))

private theorem binary_period {a w k : ℕ} (wp : w.Prime) (w2 : 2<w)
    (h : 2^k∣a) (dvd : w∣2^a+1) : 2^(k+1)∣w-1 := by
  let _ : Fact w.Prime := ⟨wp⟩
  obtain ⟨m,rfl⟩ := h
  have hit : ((2:ZMod w)^m)^(2^k) = -1 := by
    rw [←pow_mul,mul_comm]
    exact seed_power dvd
  have ord : orderOf ((2:ZMod w)^m) = 2^(k+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=k) (by rw [hit]; exact signs w2)
      (by rw [pow_succ,pow_mul,hit]; norm_num)
  have nz : (2:ZMod w)^m≠0 := by
    intro z
    rw [z,zero_pow (by positivity)] at hit
    exact one_ne_zero (neg_eq_zero.mp hit.symm)
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one nz

theorem half_order {a w : ℕ} (wp : w.Prime) (w2 : w≠2) (dvd : w∣2^a+1) :
    a % orderOf (2:ZMod w) = orderOf (2:ZMod w)/2 := by
  let _ : Fact w.Prime := ⟨wp⟩
  have hw : 2<w := lt_of_le_of_ne wp.two_le (Ne.symm w2)
  let o := orderOf (2:ZMod w)
  let r := a%o
  have nz : (2:ZMod w)≠0 := by
    intro h
    exact (not_le.mpr hw) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 w).mp (by exact_mod_cast h)))
  have op : 0<o := Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one nz) (by omega)
  have rp : (2:ZMod w)^r = -1 := (pow_mod_orderOf _ _).trans (seed_power dvd)
  have pos : 0<r := Nat.pos_of_ne_zero fun h => signs hw (by simpa [h] using rp.symm)
  have lt : r<o := Nat.mod_lt _ op
  have d : o∣r+r := orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_add,rp]; ring)
  obtain ⟨j,hj⟩ := d
  have j1 : j≤1 := by
    by_contra! two
    have := Nat.mul_le_mul_left o (show 2≤j by omega)
    omega
  have eq : r+r=o := by
    interval_cases j <;> simp at hj <;> omega
  change r = o/2
  omega

theorem actual {w a s : ℕ} (wp : w.Prime) (w2 : w≠2) (_ha : 0<a)
    (binary : w∣2^a+1) (cut : w<26210*(s-2)) (card20 : s≤20) :
    a % orderOf (2:ZMod w) = orderOf (2:ZMod w)/2 ∧
    2^(padicValNat 2 a+1)∣w-1 ∧ padicValNat 2 a≤17 := by
  have hw : 2<w := lt_of_le_of_ne wp.two_le (Ne.symm w2)
  have per := binary_period wp hw (pow_padicValNat_dvd (p:=2) (n:=a)) binary
  refine ⟨half_order wp w2 binary,per,?_⟩
  by_contra! high
  have le := (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 19≤padicValNat 2 a+1)).trans (Nat.le_of_dvd (by omega) per)
  norm_num at le
  omega

end OMA.Linear19SmallDirect


/- The entire valuation of a repeated odd prime outside the binary shift
comes from its other prime-power suppliers. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2 (prod_eq_two_mul_up)

namespace OMA.Linear19SmallIndirect

theorem outside_binary {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : w.Prime)
    (w2 : w≠2) (emin : 2≤n.factorization w) (no : ¬w∣2^(padicValNat 2 n)+1) :
    let Q := n.primeFactors.filter (fun q => q≠2 ∧ q≠w ∧ w∣1+q^n.factorization q)
    w^(n.factorization w) ∣ (∏q∈Q,(1+q^n.factorization q)) ∧
      ((∃ q∈Q,w^2∣1+q^n.factorization q) ∨ 2≤Q.card) ∧
      (∑q∈Q,(1+q^n.factorization q).factorization w) = n.factorization w := by
  intro Q
  let F := fun q : ℕ => 1+q^n.factorization q
  let pred := fun q : ℕ => q≠2 ∧ q≠w ∧ w∣F q
  let V := n.primeFactors.filter (fun q => ¬pred q)
  have eq : (∏q∈Q,F q)*(∏q∈V,F q) = 2*n :=
    (prod_filter_mul_prod_filter_not n.primeFactors pred F).trans (prod_eq_two_mul_up hn)
  have no2 : ¬w∣2 := fun hit => w2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hit)
  have self : ¬w∣F w := by
    intro hit
    have base : w∣w^n.factorization w := dvd_pow_self w (by omega)
    exact hp.not_dvd_one ((Nat.dvd_add_left base).mp hit)
  have cop : w.Coprime (∏q∈V,F q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    apply hp.coprime_iff_not_dvd.mpr
    intro hit
    apply (mem_filter.mp hq).2
    refine ⟨?_,?_,hit⟩
    · intro t
      rw [t] at hit
      exact no (by simpa only [F,Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using hit)
    · intro t
      exact self (t ▸ hit)
  have uq : (∏q∈Q,F q)≠0 := prod_ne_zero_iff.mpr (fun q _ => by dsimp [F]; positivity)
  have uv : (∏q∈V,F q)≠0 := prod_ne_zero_iff.mpr (fun q _ => by dsimp [F]; positivity)
  have val := congrArg (fun t : ℕ => t.factorization w) eq
  simp only [Nat.factorization_mul uq uv,Nat.factorization_mul (by decide : 2≠0) hn.2.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp cop),
    Nat.factorization_eq_zero_of_not_dvd no2,add_zero,zero_add] at val
  have full : w^(n.factorization w)∣∏q∈Q,F q := (hp.pow_dvd_iff_le_factorization uq).mpr val.ge
  refine ⟨full,?_,?_⟩
  · by_cases two : 2≤Q.card
    · exact Or.inr two
    left
    have sq := (pow_dvd_pow w emin).trans full
    rcases Q.eq_empty_or_nonempty with empty|⟨q,hq⟩
    · rw [empty,prod_empty] at sq
      exact (hp.not_dvd_one ((dvd_pow_self w (by decide : 2≠0)).trans sq)).elim
    · have single : Q={q} := eq_singleton_iff_unique_mem.mpr
        ⟨hq,fun y hy => card_le_one.mp (by omega) y hy q hq⟩
      exact ⟨q,hq,by simpa only [single,prod_singleton] using sq⟩
  · rw [Nat.factorization_prod_apply (fun q _ => by dsimp [F]; positivity)] at val
    exact val

theorem actual {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : w.Prime)
    (w2 : w≠2) (square : w^2∣n) (no : ¬w∣2^(padicValNat 2 n)+1) :
    let Q := n.primeFactors.filter (fun q => q≠2 ∧ q≠w ∧ w∣1+q^n.factorization q)
    w^(n.factorization w) ∣ (∏q∈Q,(1+q^n.factorization q)) ∧
      ((∃ q∈Q,w^2∣1+q^n.factorization q) ∨ 2≤Q.card) := by
  have source := outside_binary hn hp w2 ((hp.pow_dvd_iff_le_factorization hn.2.ne').mp square) no
  exact ⟨source.1,source.2.1⟩

end OMA.Linear19SmallIndirect


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2

open Finset
open scoped Classical

/-- A bounded third repeated prime dividing the binary shift. -/
def H1 : Prop := ∀ w : ℕ, ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let k := padicValNat 2 a
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^a) →
    ∀ S : Finset ℕ, (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀r∈S,128≤r ∧ S.card+3≤r) →
    (∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ))))≤2101/2097 →
    48≤a → 16∣a → 3∣n → 5∣n → 7∣n → 19∣n → ¬13∣n →
    (∀p∈n.primeFactors,p≠2 → p≠3 → p≠5 → p∉S → p%3=1) →
    31∣n → 223∣n → ¬433∣n → ¬607∣n → (∀u∈S,¬7∣1+u^(e u)) →
    991∣n → 1783∣n → 3≤S.card → S.card≤20 →
    ∀ z∈S, 19∣1+z^(e z) → ¬19^2∣1+z^(e z) → z%3=1 → Odd (e z) →
    ¬19∣e z → z%19=18 → 37657≤z →
    ∀ r∈S, r≠z → 65537≤r → r%3=2 → r∣2^(2^k)+1 →
    Odd ((2^(2^k)+1).factorization r) →
    w∈S → w≠r → w≠z → w<26210*(S.card-2) →
    (Even (padicValNat 2 (z+1)) → 201836≤z ∧ w<16736*(S.card-2)) →
    (∃ t∈n.primeFactors\({2,3,5,7,19,31,223}:Finset ℕ), t%3=1 ∧ t%4=3 ∧
      Even (padicValNat 2 (t+1)) ∧ Odd (e t) ∧
      (∃ u∈S,u%3=2 ∧ Even (e u) ∧ u∣t+1 ∧ 4*u≤t+1) ∧
      t^(e t)∣∏ q∈n.primeFactors.filter (fun q => q≠2 ∧ q≠t ∧ Odd (e q) ∧ ¬q∣1+t^(e t) ∧ t∣1+q^(e q)),(1+q^(e q))) →
    w∣2^a+1 → k≤17 → 2^(k+1)∣w-1 →
    a % orderOf (2 : ZMod w) = orderOf (2 : ZMod w)/2 → a≤A

/-- A bounded third repeated prime supplied entirely by odd prime components. -/
def H2 : Prop := ∀ w : ℕ, ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let k := padicValNat 2 a
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^a) →
    ∀ S : Finset ℕ, (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀r∈S,128≤r ∧ S.card+3≤r) →
    (∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ))))≤2101/2097 →
    48≤a → 16∣a → 3∣n → 5∣n → 7∣n → 19∣n → ¬13∣n →
    (∀p∈n.primeFactors,p≠2 → p≠3 → p≠5 → p∉S → p%3=1) →
    31∣n → 223∣n → ¬433∣n → ¬607∣n → (∀u∈S,¬7∣1+u^(e u)) →
    991∣n → 1783∣n → 3≤S.card → S.card≤20 →
    ∀ z∈S, 19∣1+z^(e z) → ¬19^2∣1+z^(e z) → z%3=1 → Odd (e z) →
    ¬19∣e z → z%19=18 → 37657≤z →
    ∀ r∈S, r≠z → 65537≤r → r%3=2 → r∣2^(2^k)+1 →
    Odd ((2^(2^k)+1).factorization r) →
    w∈S → w≠r → w≠z → w<26210*(S.card-2) →
    (Even (padicValNat 2 (z+1)) → 201836≤z ∧ w<16736*(S.card-2)) →
    (∃ t∈n.primeFactors\({2,3,5,7,19,31,223}:Finset ℕ), t%3=1 ∧ t%4=3 ∧
      Even (padicValNat 2 (t+1)) ∧ Odd (e t) ∧
      (∃ u∈S,u%3=2 ∧ Even (e u) ∧ u∣t+1 ∧ 4*u≤t+1) ∧
      t^(e t)∣∏ q∈n.primeFactors.filter (fun q => q≠2 ∧ q≠t ∧ Odd (e q) ∧ ¬q∣1+t^(e t) ∧ t∣1+q^(e q)),(1+q^(e q))) →
    ¬w∣2^a+1 →
    let Q := n.primeFactors.filter (fun q => q≠2 ∧ q≠w ∧ w∣1+q^(e q))
    w^(e w)∣∏ q∈Q,(1+q^(e q)) → ((∃q∈Q,w^2∣1+q^(e q)) ∨ 2≤Q.card) → a≤A

private theorem finite_cap (N : ℕ) (f : ℕ → ℕ) : ∃ A : ℕ, ∀w<N, f w≤A :=
  ⟨(Finset.range N).sup f,fun _ hw => Finset.le_sup (f:=f) (Finset.mem_range.mpr hw)⟩

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.H1 := by
  classical
  intro h1 h2
  choose B hB using h1
  choose C hC using h2
  let cap (w : ℕ) := max (B w) (C w)
  obtain ⟨A,allCaps⟩ := finite_cap 471780 cap
  refine ⟨A,?_⟩
  intro n hn hns S hS small adm ha h16 d3 d5 d7 d19 n13 rest d31 d223 n433 n607 no7
    z mz hit19 exact19 z3 eodd no19 was_seed z19
  let e := n.factorization
  obtain ⟨r0,mem0,_,r03,_,bin0⟩ := was_seed
  obtain ⟨card20,a48,d991,d1783,_,_⟩ := OMA.Linear19PrimeForkPrior.thick_fork_twenty hn hS small
    adm ⟨r0,mem0,bin0,r03⟩ d3 d5 d7 d19 ha h16 d31 d223 n607
  obtain ⟨card3,zlo,_,r,mr,rz,rlo,r3,fermat,rOdd,w,mw,wz,wr,cut,strong⟩ :=
    OMA.Linear19ThreePrimes.actual hn hS small adm ha h16 d3 d5 d7 d19 rest d31 d223 n607
      mz z3 z19 eodd exact19
  have best (ev : Even (padicValNat 2 (z+1))) := And.intro
    (OMA.Linear19Spacing.actual hn hS small adm ha h16 d5 d19 rest mz z3 z19 eodd ev).2 (strong ev)
  have ceiling := allCaps w (cut.trans_le (Nat.mul_le_mul_left 26210 (Nat.sub_le_sub_right card20 2)))
  obtain ⟨_,t,mt,tOdd,tm,te⟩ := OMA.Linear19Application.witness hn ha h16 hS small adm d3 d5 d7 d19 d31 d223
  obtain ⟨t4,tu,_⟩ := OMA.Linear19Downstream.consequences hn hS small adm ha h16 d5 d19 rest mt tm te tOdd
  have even2 : Even (n.factorization 2) := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣16) h16)
  have flow := OMA.Linear19Reciprocity.outside_mass hn
    (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp mt).1) t4 tOdd even2
  have wp := ((hS w).mp mw).1
  have w2 := ((hS w).mp mw).2.1
  by_cases binary : w∣2^(padicValNat 2 n)+1
  · obtain ⟨klass,period,depth⟩ := OMA.Linear19SmallDirect.actual wp w2
      ((by decide : 0<16).trans_le ha) binary cut card20
    have bound := hB w n hn hns S hS small adm a48 h16 d3 d5 d7 d19 n13 rest d31 d223 n433 n607
      no7 d991 d1783 card3 card20 z mz hit19 exact19 z3 eodd no19 z19 zlo r mr rz rlo r3 fermat
      rOdd mw wr wz cut best ⟨t,mt,tm,t4,te,tOdd,tu,flow⟩ binary depth period klass
    exact bound.trans ((le_max_left _ _).trans ceiling)
  · obtain ⟨funded,split⟩ := OMA.Linear19SmallIndirect.actual hn wp w2 ((hS w).mp mw).2.2 binary
    have bound := hC w n hn hns S hS small adm a48 h16 d3 d5 d7 d19 n13 rest d31 d223 n433 n607
      no7 d991 d1783 card3 card20 z mz hit19 exact19 z3 eodd no19 z19 zlo r mr rz rlo r3 fermat
      rOdd mw wr wz cut best ⟨t,mt,tm,t4,te,tOdd,tu,flow⟩ binary funded split
    exact bound.trans ((le_max_right _ _).trans ceiling)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2

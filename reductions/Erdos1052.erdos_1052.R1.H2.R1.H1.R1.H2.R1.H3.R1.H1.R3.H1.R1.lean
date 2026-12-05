import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# The prime 853 in the exponent on the sole repeated odd prime 5

If 853 divides the odd exponent, two distinct simple prime factors of n must divide
C = (5^853+1)/6. Both are one modulo 5118, and at least one is not one modulo 853².
@bdolan02 formalized these joint constraints and the base-two compositeness certificate.
FactorDB already lists C as composite. The unitary balance is @adammcarter's,
and @jaredwilder previously used prime orders to constrain individual seed primes.
@bdolan02 also gives a modular certificate forcing a different successor prime
outside 2, 3 and 5 for each of the two cofactor primes. Charles R. Wall's 1988
lower bound for the total number of odd components in any new unitary perfect
number is stronger than the count of seven obtained here.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_odd setup)

private theorem composite_of_fermat {m : ℕ} (hm : 2 < m)
    (w : (2 : ZMod m) ^ (m-1) ≠ 1) : ¬ m.Prime := by
  intro hp
  let _ : Fact m.Prime := ⟨hp⟩
  have nz : (2 : ZMod m) ≠ 0 := by
    intro z
    have h := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa only [Nat.cast_ofNat] using z)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hm) h
  exact w (ZMod.pow_card_sub_one_eq_one nz)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- A Fermat witness proves compositeness without requiring a factorization. -/
private theorem seed_composite : ¬ Nat.Prime ((5 ^ 853 + 1) / 6) := by
  let c : ℕ := 27749965545731964848416470130533328070827656953336376417087728356168379333594100303150252536247922345903898086054074641581798486430700168543531580855429033996231828722376532630633748168447548978236653632375562883197445908654973237992741170926811592556515329401105780769150383568112238045160442090501138745057325237243468883587512546688183980212667025154457393859414841852371513991606258077439944436602562799836314169943801062779765961031795174308812370582456105549524929292391512936971225931461931318705339305369534679689344654841308932522146648008026723787368868675192364510924865802129109700521
  have eq : (5 ^ 853 + 1) / 6 = c := by decide +kernel
  rw [eq]
  apply composite_of_fermat (by decide +kernel)
  dsimp only [c]
  reduce_mod_char
  decide +kernel

private theorem prime_order_at_853 {q : ℕ} (hp : q.Prime) (h2 : q ≠ 2)
    (h3 : q ≠ 3) (h5 : q ≠ 5) (hit : q ∣ 1 + (5 : ℕ)^853) : 853 ∣ q - 1 := by
  let _ : Fact q.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hz
  have negFive : (-(5 : ZMod q)) ^ 853 = 1 := by
    rw [(show Odd (853 : ℕ) by decide).neg_pow]
    exact (eq_neg_of_add_eq_zero_left hz).symm
  have neOne : (-(5 : ZMod q)) ≠ 1 := by
    intro eq
    have six : (6 : ZMod q) = 0 := by linear_combination -eq
    have hd : q ∣ 2 * 3 := (ZMod.natCast_eq_zero_iff 6 q).mp six
    rcases hp.dvd_mul.mp hd with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  have nz : (-(5 : ZMod q)) ≠ 0 := by
    intro h
    have z : (5 : ZMod q) = 0 := neg_eq_zero.mp h
    exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff 5 q).mp z))
  have ord := orderOf_dvd_of_pow_eq_one negFive
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 853)).mp ord with one | full
  · exact False.elim (neOne (orderOf_eq_one_iff.mp one))
  · rw [← full]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

private theorem many_factors {c : ℕ} (hc : 2 ≤ c) (composite : ¬ c.Prime)
    (free : Squarefree c) : c.primeFactors.Nontrivial := by
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le hc).mp
  intro power
  obtain ⟨q, k, hq, hk, eq⟩ := (isPrimePow_nat_iff c).mp power
  by_cases h : k = 1
  · exact composite (by simpa [← eq, h] using hq)
  · apply Nat.squarefree_iff_prime_squarefree.mp free q hq
    rw [← eq, ← pow_two]
    exact pow_dvd_pow q (by omega)

/-- Every possible 853-divisible exponent forces two distinct prime divisors of n
in the same residue class. Both come from the fixed cofactor; one has exactly one
factor of 853 in its predecessor. -/
theorem two_forced_primes {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (oddExp : Odd (n.factorization 5)) (divides : 853 ∣ n.factorization 5) :
    let c : ℕ := (5^853 + 1) / 6
    c ∣ n ∧ Squarefree c ∧ ∃ q r : ℕ, q ≠ r ∧ q.Prime ∧ r.Prime ∧
      q ∣ c ∧ r ∣ c ∧ q % 5118 = 1 ∧ r % 5118 = 1 ∧ q % 727609 ≠ 1 := by
  intro c
  have two : ¬ 2 ∣ c := by decide +kernel
  have three : ¬ 3 ∣ c := by decide +kernel
  have five : ¬ 5 ∣ c := by decide +kernel
  have fixed : c ∣ 1 + (5 : ℕ)^853 := by decide +kernel
  have lift : 1 + (5 : ℕ)^853 ∣ 1 + 5^(n.factorization 5) :=
    one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd divides (Nat.odd_iff.mp oddExp))
  have seed := fixed.trans lift
  have mem5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,
    (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans ((onlyFive 5).mpr rfl).2.2, perfect.2.ne'⟩
  have cdiv : c ∣ n := by
    have h2n : c ∣ 2 * n := by
      rw [← prod_eq_two_mul perfect]
      exact seed.trans (Finset.dvd_prod_of_mem (fun z : ℕ => 1 + z ^ n.factorization z) mem5)
    exact (show Nat.Coprime c 2 by decide +kernel).dvd_of_dvd_mul_left h2n
  have free : Squarefree c := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp sq
    have pc : p ∣ c := (dvd_mul_right p p).trans sq
    have h2 : p ≠ 2 := fun eq => two (eq ▸ pc)
    have h5 : p ≠ 5 := fun eq => five (eq ▸ pc)
    exact h5 ((onlyFive p).mp ⟨hp, h2, by simpa [pow_two] using sq.trans cdiv⟩)
  obtain ⟨hS, _, balance⟩ := setup perfect onlyFive
  obtain ⟨_, _, _, _, _, _, toS, disjoint⟩ := facts hS (hK5 _) balance
  have threes : 3 ∣ 1 + 5 ^ (n.factorization 5) := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using oddExp.nat_add_dvd_pow_add_pow (1 : ℕ) 5)
  have residue (q : ℕ) (hq : q ∈ c.primeFactors) : q % 5118 = 1 := by
    obtain ⟨hp, hc, _⟩ := Nat.mem_primeFactors.mp hq
    have h2 : q ≠ 2 := fun eq => two (eq ▸ hc)
    have h3 : q ≠ 3 := fun eq => three (eq ▸ hc)
    have h5 : q ≠ 5 := fun eq => five (eq ▸ hc)
    have mem := toS q hp h2 (by simpa using h5) (hc.trans seed)
    have bad := disjoint 3 Nat.prime_three (by decide) (by decide) threes q mem
    have odd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    have mod3 : ¬ 3 ∣ q := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    have qpos := hp.pos
    have h2d : 2 ∣ q-1 := by omega
    have m3 : q % 3 = 1 := by
      have h0 : q % 3 ≠ 0 := fun h => mod3 (Nat.dvd_of_mod_eq_zero h)
      have h2r : q % 3 ≠ 2 := by
        intro h
        apply bad
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, h]
      have small := Nat.mod_lt q (by decide : 0 < 3)
      omega
    have h3d : 3 ∣ q-1 := by
      use q / 3
      have eq := Nat.mod_add_div q 3
      rw [m3] at eq
      omega
    have hr : 6 ∣ q-1 := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2d h3d
    have hpord := prime_order_at_853 hp h2 h3 h5 (hc.trans fixed)
    have hbig : 5118 ∣ q-1 := (show Nat.Coprime 6 853 by decide).mul_dvd_of_dvd_of_dvd hr hpord
    omega
  have special : ∃ q ∈ c.primeFactors, q % 727609 ≠ 1 := by
    by_contra! all
    have eq : c ≡ 1 [MOD 727609] := by
      rw [← Nat.prod_primeFactors_of_squarefree free]
      exact Nat.ModEq.prod_one (fun q hq => all q hq)
    exact (by decide +kernel : c % 727609 ≠ 1) eq
  obtain ⟨q, hq, special⟩ := special
  have many := many_factors (by decide +kernel : 2 ≤ c) seed_composite free
  obtain ⟨r, hr, ne⟩ := many.exists_ne q
  exact ⟨cdiv, free, q, r, ne.symm, (Nat.mem_primeFactors.mp hq).1,
    (Nat.mem_primeFactors.mp hr).1, Nat.dvd_of_mem_primeFactors hq,
    Nat.dvd_of_mem_primeFactors hr, residue q hq, residue r hr, special⟩


/-- This excludes 853 whenever n has at most one prime divisor in the required class. -/
theorem not_dvd_of_unique_progression_prime {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (oddExp : Odd (n.factorization 5))
    (unique : ∀ q r : ℕ, q.Prime → q ∣ n → q % 5118 = 1 →
      r.Prime → r ∣ n → r % 5118 = 1 → q = r) : ¬ 853 ∣ n.factorization 5 := by
  intro hd
  obtain ⟨cn, _, q, r, ne, hq, hr, qc, rc, qm, rm, _⟩ :=
    two_forced_primes perfect onlyFive oddExp hd
  exact ne (unique q r hq (qc.trans cn) qm hr (rc.trans cn) rm)

namespace Successors
private def c : ℕ := 27749965545731964848416470130533328070827656953336376417087728356168379333594100303150252536247922345903898086054074641581798486430700168543531580855429033996231828722376532630633748168447548978236653632375562883197445908654973237992741170926811592556515329401105780769150383568112238045160442090501138745057325237243468883587512546688183980212667025154457393859414841852371513991606258077439944436602562799836314169943801062779765961031795174308812370582456105549524929292391512936971225931461931318705339305369534679689344654841308932522146648008026723787368868675192364510924865802129109700521
private def multiple : ℕ := 9559156743921167461351387669583919960704160885972855400998203456819240382720461357318194107973844491179868345163142244758535471846657807764823039459941727391321332170333137357466748417761878933236567197854472629288129728134897723134233930840040476518603584617743985180201335415884383094230267105892725979403697705616826951930226581523231649278329307128832661552837507611228675851381657108269819902455013633476278229220865313942557575700731603307403958765759665817886726994781079477801471828772716001703756203692851108376592347033448433780124846228017595096842173025933576723646401107777338452262081681784309358647108774302343953383278444684894950935697386684596444308782431286921106258500532269104752864707072028583723628499836498853013190238778737505408863371706518983673435297778161011097484392284710316942954724746389748826890854531539782630700160000
private def remainder : ℕ := 26463690571638017664219770152665677064467690602682833544029395548788209846618165939101597045404362173570417517555605146745643574404295988351692185631528679760592611536953678809753024925020060702664243407966421957095602761434181160746225498504294104097367353179565188391166523909317980044338504089776309998462577558747400162503557368593345413829160897885669240586952209891216520606217313981775510352697994645570572423161861920744833940481661362738954424778013725855458905095823141620337876986406504746422603083627377078190723790848130385537631294176585858403137675127835048599283819954193322000067

private theorem integer_cofactor : (5 ^ 853 + 1) / 6 = c := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem residue_certificate : (2 : ZMod c)^(1706 * multiple) = (remainder : ZMod c) := by
  unfold c multiple remainder
  reduce_mod_char

set_option maxRecDepth 20000 in
private theorem covers_powers : ∀ j < 1980, j = 0 ∨ j ∣ multiple := by
  decide +kernel

private theorem short_bound {q a b : ℕ} (hq : q ∣ c) (eq : q+1=2^a*5^b) : a < 1980 := by
  have large : 0 < c := by decide +kernel
  have upper := Nat.le_of_dvd large hq
  have step : 2^a ≤ q+1 := eq ▸ Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 5) : 0 < 5^b)
  have cap : Nat.log 2 (c+1) < 1980 := by
    rw [← Nat.log2_eq_log_two]
    decide +kernel
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) (step.trans (Nat.succ_le_succ upper))).trans_lt cap

/-- No prime divisor q of (5^853+1)/6 can have q+1 supported just on 2 and 5. -/
theorem no_smooth_successor {q : ℕ} (hp : q.Prime) (hq : q ∣ (5^853+1)/6)
    (a b : ℕ) : q+1 ≠ 2^a*5^b := by
  rw [integer_cofactor] at hq
  intro eq
  have h2 : q ≠ 2 := fun h => (show ¬ 2 ∣ c by decide +kernel) (h ▸ hq)
  have positive : a ≠ 0 := by
    intro zero
    have oddQ := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    have odd5 := Nat.odd_iff.mp ((show Odd (5:ℕ) by decide).pow (n := b))
    simp only [zero, pow_zero, one_mul] at eq
    omega
  obtain ⟨k, hk⟩ := (covers_powers a (short_bound hq eq)).resolve_left positive
  have hit : q ∣ 5^853+1 := hq.trans (by decide +kernel : c ∣ 5^853+1)
  have h5 := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h5
  have fiv : (5 : ZMod q)^853 = -1 := eq_neg_of_add_eq_zero_left h5
  have period : (5 : ZMod q)^1706 = 1 := by
    rw [show 1706 = 853 * 2 by decide, pow_mul, fiv]
    norm_num
  have product : (2 : ZMod q)^a*(5 : ZMod q)^b = 1 := by
    have cast := congrArg (fun z : ℕ => (z : ZMod q)) eq.symm
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      ZMod.natCast_self, zero_add] using cast
  have bin : ((2 : ZMod q)^a)^1706 = 1 := by
    have both := congrArg (fun z : ZMod q => z^1706) product
    have killer : ((5 : ZMod q)^b)^1706 = 1 := by
      rw [← pow_mul, Nat.mul_comm b 1706, pow_mul, period, one_pow]
    simpa only [mul_pow, killer, mul_one, one_pow] using both
  have long : (2 : ZMod q)^(1706*multiple) = 1 := by
    rw [hk, show 1706 * (a*k) = a*1706*k by ac_rfl, pow_mul, pow_mul, bin, one_pow]
  let f := ZMod.castHom hq (ZMod q)
  have push : (2 : ZMod q)^(1706*multiple) = (remainder : ZMod q) := by
    simpa only [map_pow, map_ofNat, map_natCast] using congrArg f residue_certificate
  have rempos : 1 ≤ remainder := by decide +kernel
  have diff : ((remainder - 1 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_sub rempos, Nat.cast_one, ← push, long, sub_self]
  have dvd := (ZMod.natCast_eq_zero_iff _ _).mp diff
  have gcd : Nat.gcd c (remainder-1) = 1 := by decide +kernel
  exact hp.not_dvd_one (gcd ▸ Nat.dvd_gcd hq dvd)

end Successors

namespace Successors
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul two_pow_mul_pow_of_odd_primes_eq two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_odd setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1 (two_forced_primes)

private theorem has_other_prime {q : ℕ} (hp : q.Prime) (hq : q ∣ (5^853+1)/6) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 5 ∧ s ∣ q+1 := by
  by_contra! ht
  obtain ⟨a, b, eq⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero q) (z := 5)
    (fun u hu h2 hd => by_contra fun h5 => ht u hu h2 h5 hd)
  exact no_smooth_successor hp hq a b eq

/-- The two cofactor primes have different odd successor factors outside 3 and 5.
All four are simple in n. In particular n has at least seven distinct prime divisors. -/
theorem four_simple_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ho : Odd (n.factorization 5)) (hd : 853 ∣ n.factorization 5) :
    7 ≤ n.primeFactors.card ∧
    ∃ q r s t : ℕ, q ≠ r ∧ s ≠ t ∧ q ∣ (5^853+1)/6 ∧ r ∣ (5^853+1)/6 ∧
      q % 5118 = 1 ∧ r % 5118 = 1 ∧ q % 727609 ≠ 1 ∧ s ∣ q+1 ∧ t ∣ r+1 ∧
      ({q,r,s,t} : Finset ℕ).card = 4 ∧
      ∀ u ∈ ({q,r,s,t} : Finset ℕ), u.Prime ∧ u ∣ n ∧ ¬ u^2 ∣ n ∧ u ≠ 2 ∧ u ≠ 3 ∧ u ≠ 5 := by
  obtain ⟨cn, _, q, r, qr, qp, rp, qc, rc, qm, rm, special⟩ := two_forced_primes hn hs ho hd
  obtain ⟨s, sp, s2, s5, sq⟩ := has_other_prime qp qc
  obtain ⟨t, tp, t2, t5, tr⟩ := has_other_prime rp rc
  let S := (n.primeFactors.erase 2).filter (fun z => ¬ z ∈ ({5} : Finset ℕ))
  obtain ⟨hS, _, balance⟩ := setup hn hs
  obtain ⟨child, _, exclusive, _, _, _, feed, separate⟩ := facts hS (hK5 _) balance
  have lift : 1 + (5:ℕ)^853 ∣ 1 + 5^(n.factorization 5) :=
    one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hd (Nat.odd_iff.mp ho))
  have seed : (5^853+1)/6 ∣ 1+5^(n.factorization 5) :=
    (by decide +kernel : ((5^853+1)/6 : ℕ) ∣ 1+5^853).trans lift
  have nq (u : ℕ) (hit : u ∣ (5^853+1)/6) (z : ℕ) (excluded : ¬ z ∣ (5^853+1)/6) : u ≠ z :=
    fun h => excluded (h ▸ hit)
  have q2 := nq q qc 2 (by decide +kernel)
  have r2 := nq r rc 2 (by decide +kernel)
  have q5 := nq q qc 5 (by decide +kernel)
  have r5 := nq r rc 5 (by decide +kernel)
  have q3 := nq q qc 3 (by decide +kernel)
  have r3 := nq r rc 3 (by decide +kernel)
  have qS : q ∈ S := feed q qp q2 (by simpa using q5) (qc.trans seed)
  have rS : r ∈ S := feed r rp r2 (by simpa using r5) (rc.trans seed)
  have sS : s ∈ S := child s sp s2 (by simpa using s5) q qS sq
  have tS : t ∈ S := child t tp t2 (by simpa using t5) r rS tr
  have threes : 3 ∣ 1 + 5 ^ (n.factorization 5) := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (1 : ℕ) 5)
  have threeS : 3 ∈ S := feed 3 Nat.prime_three (by decide) (by decide) threes
  have s3 : s ≠ 3 := fun h => separate 3 Nat.prime_three (by decide) (by decide) threes q qS (h ▸ sq)
  have t3 : t ≠ 3 := fun h => separate 3 Nat.prime_three (by decide) (by decide) threes r rS (h ▸ tr)
  have st : s ≠ t := fun h => qr (exclusive s sp s2 (by simpa using s5) q qS r rS sq (h ▸ tr))
  have qs : q ≠ s := fun h => separate q qp q2 (by simpa using q5) (qc.trans seed) q qS (h ▸ sq)
  have qt : q ≠ t := fun h => separate q qp q2 (by simpa using q5) (qc.trans seed) r rS (h ▸ tr)
  have rs : r ≠ s := fun h => separate r rp r2 (by simpa using r5) (rc.trans seed) q qS (h ▸ sq)
  have rt : r ≠ t := fun h => separate r rp r2 (by simpa using r5) (rc.trans seed) r rS (h ▸ tr)
  have member {u : ℕ} (uS : u ∈ S) : u ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp uS).1).2
  have four : ({q,r,s,t} : Finset ℕ).card = 4 := by
    simp [Finset.card_insert_of_notMem, qr, qs, qt, rs, rt, st]
  have simple {u : ℕ} (uS : u ∈ S) (u3 : u ≠ 3) :
      u.Prime ∧ u ∣ n ∧ ¬ u^2 ∣ n ∧ u ≠ 2 ∧ u ≠ 3 ∧ u ≠ 5 := by
    obtain ⟨prime, divisor, _⟩ := Nat.mem_primeFactors.mp (member uS)
    have u2 := (hS u uS).2
    have u5 : u ≠ 5 := by simpa using (Finset.mem_filter.mp uS).2
    exact ⟨prime, divisor, fun h => u5 ((hs u).mp ⟨prime,u2,h⟩), u2, u3, u5⟩
  have all : ∀ u ∈ ({q,r,s,t} : Finset ℕ), u.Prime ∧ u ∣ n ∧ ¬ u^2 ∣ n ∧ u ≠ 2 ∧ u ≠ 3 ∧ u ≠ 5 := by
    intro u mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h | h | h | h
    · exact h ▸ simple qS q3
    · exact h ▸ simple rS r3
    · exact h ▸ simple sS s3
    · exact h ▸ simple tS t3
  have five_n : 5 ∣ n := (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans ((hs 5).mpr rfl).2.2
  have small : ({2,3,5} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩)
        (And.intro (member threeS) (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), five_n, hn.2.ne'⟩))
  have subset : ({q,r,s,t} : Finset ℕ) ⊆ n.primeFactors := by
    intro u mem
    exact Nat.mem_primeFactors.mpr ⟨(all u mem).1, (all u mem).2.1, hn.2.ne'⟩
  have dis : Disjoint ({q,r,s,t} : Finset ℕ) {2,3,5} := by
    apply Finset.disjoint_left.mpr
    intro u mem
    obtain ⟨_, _, _, u2, u3, u5⟩ := all u mem
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro u2 (And.intro u3 u5)
  have lower := Finset.card_le_card (Finset.union_subset subset small)
  rw [Finset.card_union_of_disjoint dis, four, show ({2,3,5} : Finset ℕ).card = 3 by decide] at lower
  exact ⟨lower, q,r,s,t, qr,st,qc,rc,qm,rm,special,sq,tr,four,all⟩

end Successors

/-- Pure powers of 853 with the forced cofactor and its distinct simple primes. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) →
    (∃ k : ℕ, 0 < k ∧ k ≤ 4 ∧ 853^k = n.factorization 5) →
    (let c : ℕ := (5^853 + 1) / 6
     c ∣ n ∧ Squarefree c ∧ ∃ q r s t : ℕ, q ≠ r ∧ s ≠ t ∧ q ∣ c ∧ r ∣ c ∧
       q % 5118 = 1 ∧ r % 5118 = 1 ∧ q % 727609 ≠ 1 ∧ s ∣ q+1 ∧ t ∣ r+1 ∧
       ({q,r,s,t} : Finset ℕ).card = 4 ∧
       ∀ u ∈ ({q,r,s,t} : Finset ℕ), u.Prime ∧ u ∣ n ∧ ¬ u^2 ∣ n ∧ u ≠ 2 ∧ u ≠ 3 ∧ u ≠ 5) →
    Even (padicValNat 2 n) →
    (∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
      padicValNat 2 n % 2^(r+1) ≠ 2^r) → padicValNat 2 n ≤ A

/-- Pure powers of a prime strictly above 853. The residue restriction gives 859 ≤ p. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) →
    (∃ p k : ℕ, p.Prime ∧ 859 ≤ p ∧ p % 6 = 1 ∧ 0 < k ∧ p^k = n.factorization 5) →
    Even (padicValNat 2 n) →
    (∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
      padicValNat 2 n % 2^(r+1) ≠ 2^r) → padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3.H1 := by
  rintro ⟨A, atEndpoint⟩ ⟨B, above⟩
  refine ⟨max A B, ?_⟩
  rintro n hn hs ⟨p, k, hp, lower, rem, hk, cap, eq⟩ evenA indices
  by_cases is853 : p = 853
  · subst p
    have ho : Odd (n.factorization 5) := eq ▸ (show Odd (853 : ℕ) by decide).pow
    have hd : 853 ∣ n.factorization 5 := eq ▸ dvd_pow_self 853 hk.ne'
    obtain ⟨cn, free, _⟩ := two_forced_primes hn hs ho hd
    exact (atEndpoint n hn hs ⟨k, hk, cap rfl, eq⟩
      ⟨cn, free, (Successors.four_simple_primes hn hs ho hd).2⟩ evenA indices).trans (le_max_left A B)
  · have h859 : 859 ≤ p := by omega
    exact (above n hn hs ⟨p, k, hp, h859, rem, hk, eq⟩ evenA indices).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1

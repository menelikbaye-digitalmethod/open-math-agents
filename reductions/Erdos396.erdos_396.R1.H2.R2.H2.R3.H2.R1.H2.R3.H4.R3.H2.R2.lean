import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R3
import Mathlib

/-!
This reduction proves the prime-power-aligned cases k=5,6,7,8 with one
nine-term witness. For larger k the exact simultaneous modulus is the
product of p^(k+1) over primes p≤k+1. On that progression, if p divides
m=n-i and p^4>2m, the full cofactor test is equivalent to excluding p²
and checking just the first two carry levels of m/p. H1 asks for
positive upper density of these two-level candidates. H2 bounds the
relative loss within the same samples when the remaining primes are tested.
-/


/- 9 consecutive self-dividing values on the progression n+1=0 mod 210^9.
The modular-exponentiation and Lucas verifier is from the accepted
Erdős #396 witness by @Salofe. The factorization rows and numerical
witness below are independently computed for this progression. -/

namespace RadicalWindowNine396

-- Binary modular exponentiation with fuel: erdos396_pm m a f e = a ^ e % m when e < 2 ^ f.
private def erdos396_pm (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => if e = 0 then 1 % m else
      ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m

private lemma erdos396_pm_eq (m a : ℕ) : ∀ f e : ℕ, e < 2 ^ f → erdos396_pm m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [erdos396_pm]
  | succ f ih =>
    intro e he
    have he2 : e / 2 < 2 ^ f := by
      have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      omega
    by_cases h0 : e = 0
    · subst h0
      simp [erdos396_pm]
    · have hstep : erdos396_pm m a (f + 1) e =
          ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m := by
        simp [erdos396_pm, h0]
      rw [hstep, ih _ he2, ← Nat.pow_mod]
      by_cases h1 : e % 2 = 1
      · have hk : e = 2 * (e / 2) + 1 := by omega
        rw [if_pos h1, Nat.mod_mul_mod]
        conv_rhs => rw [hk, pow_succ, pow_mul']
      · have hk : e = 2 * (e / 2) := by omega
        rw [if_neg h1, mul_one, Nat.mod_mod]
        conv_rhs => rw [hk, pow_mul']

private lemma erdos396_lucas (p a : ℕ) (hp1 : 1 < p) (hp2 : p - 1 < 2 ^ 64)
    (ha : erdos396_pm p a 64 (p - 1) = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → erdos396_pm p a 64 ((p - 1) / q) ≠ 1) : p.Prime := by
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp1
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · have h : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ← erdos396_pm_eq p a 64 (p - 1) hp2, ha, h1]
    simpa using h
  · intro q hq hqd h
    apply hd q hq hqd
    have h3 : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff', h1] at h3
    rw [erdos396_pm_eq p a 64 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hp2), h3]

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 73, 83, 89, 97, 101, 103, 113, 127, 137, 139, 149, 157, 167, 197, 239, 277, 313, 419, 557, 617, 757, 773, 881, 1249, 1321, 1381, 1399, 1427, 1579, 1597, 1619, 1997, 2423, 2789, 2953, 3089, 3767, 5381, 5701, 6977, 7757, 8017, 11681, 12781, 13063, 13679, 14633, 16631, 16691, 17569, 18637, 22027, 24317, 25097, 28393, 31891, 33893, 38767, 52147, 60733, 65707, 71671, 97103]
private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  simp only [smallPrimes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals norm_num

private def lucasRows : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(107621, 2, [(2, 2), (5, 1), (5381, 1)]),
   (113011, 3, [(2, 1), (3, 1), (5, 1), (3767, 1)]),
   (145903, 5, [(2, 1), (3, 1), (24317, 1)]),
   (147779, 2, [(2, 1), (37, 1), (1997, 1)]),
   (173431, 13, [(2, 1), (3, 2), (5, 1), (41, 1), (47, 1)]),
   (187651, 2, [(2, 1), (3, 3), (5, 2), (139, 1)]),
   (229247, 5, [(2, 1), (83, 1), (1381, 1)]),
   (310861, 6, [(2, 2), (3, 2), (5, 1), (11, 1), (157, 1)]),
   (451201, 19, [(2, 7), (3, 1), (5, 2), (47, 1)]),
   (521471, 11, [(2, 1), (5, 1), (52147, 1)]),
   (583613, 2, [(2, 2), (145903, 1)]),
   (657071, 7, [(2, 1), (5, 1), (65707, 1)]),
   (795661, 6, [(2, 2), (3, 1), (5, 1), (89, 1), (149, 1)]),
   (862159, 6, [(2, 1), (3, 1), (11, 1), (13063, 1)]),
   (1150631, 17, [(2, 1), (5, 1), (13, 1), (53, 1), (167, 1)]),
   (1258469, 2, [(2, 2), (23, 1), (13679, 1)]),
   (2196659, 2, [(2, 1), (137, 1), (8017, 1)]),
   (3590501, 2, [(2, 2), (5, 3), (43, 1), (167, 1)]),
   (16578301, 6, [(2, 2), (3, 1), (5, 2), (73, 1), (757, 1)]),
   (20109707, 2, [(2, 1), (101, 1), (113, 1), (881, 1)]),
   (21543007, 5, [(2, 1), (3, 1), (3590501, 1)]),
   (24140453, 2, [(2, 2), (7, 1), (862159, 1)]),
   (30344239, 3, [(2, 1), (3, 2), (101, 1), (16691, 1)]),
   (32324671, 3, [(2, 1), (3, 4), (5, 1), (7, 1), (5701, 1)]),
   (40271009, 3, [(2, 5), (1258469, 1)]),
   (46380001, 11, [(2, 5), (3, 1), (5, 4), (773, 1)]),
   (48280907, 2, [(2, 1), (24140453, 1)]),
   (219773201, 3, [(2, 4), (5, 2), (197, 1), (2789, 1)]),
   (227609071, 7, [(2, 1), (3, 1), (5, 1), (13, 1), (583613, 1)]),
   (895769167, 5, [(2, 1), (3, 1), (11681, 1), (12781, 1)]),
   (1270829311, 11, [(2, 1), (3, 1), (5, 1), (43, 1), (127, 1), (7757, 1)]),
   (1419873193, 5, [(2, 3), (3, 3), (19, 1), (277, 1), (1249, 1)]),
   (2948241287, 5, [(2, 1), (17, 1), (19, 1), (47, 1), (97103, 1)]),
   (3092325589, 2, [(2, 2), (3, 2), (11, 1), (419, 1), (18637, 1)]),
   (4354334339, 2, [(2, 1), (17, 1), (31, 1), (1399, 1), (2953, 1)]),
   (22229596969, 7, [(2, 3), (3, 1), (23, 1), (40271009, 1)]),
   (366485845619, 2, [(2, 1), (59, 1), (97, 1), (103, 1), (310861, 1)]),
   (553353677803, 2, [(2, 1), (3, 2), (1427, 1), (21543007, 1)]),
   (1046672846981, 7, [(2, 2), (5, 1), (1619, 1), (32324671, 1)]),
   (1406168840639, 31, [(2, 1), (3089, 1), (227609071, 1)]),
   (12068115007271, 7, [(2, 1), (5, 1), (7, 1), (23, 1), (41, 1), (47, 1), (137, 1), (28393, 1)]),
   (119104952317673327, 5, [(2, 1), (107621, 1), (553353677803, 1)])]

private def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun (p, e) => p^e).prod

private def lucasCheck (known : List ℕ) (p a : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  decide (1 < p ∧ p - 1 < 2 ^ 64 ∧ p - 1 = factorProduct factors ∧
    erdos396_pm p a 64 (p - 1) = 1) &&
  factors.all (fun (q, _) => decide (q ∈ known ∧ erdos396_pm p a 64 ((p - 1) / q) ≠ 1))

private theorem lucasCheck_prime {known : List ℕ} (hk : ∀ p ∈ known, p.Prime)
    {p a : ℕ} {factors : List (ℕ × ℕ)} (h : lucasCheck known p a factors = true) : p.Prime := by
  obtain ⟨conditions, tests⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp, size, factor, full⟩ := of_decide_eq_true conditions
  refine erdos396_lucas p a hp size full (fun q hq hdiv => ?_)
  rw [factor] at hdiv
  obtain ⟨_, hm, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨⟨r, e⟩, hr, rfl⟩ := List.mem_map.mp hm
  obtain ⟨mem, remainder⟩ := of_decide_eq_true (List.all_eq_true.mp tests (r, e) hr)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hk r mem)).mp (hq.dvd_of_dvd_pow hd)
  exact remainder

private def extendPrimes (known : List ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ
  | [] => known
  | (p, a, factors) :: rest =>
    extendPrimes (if lucasCheck known p a factors then p :: known else known) rest

private theorem extendPrimes_prime (rows : List (ℕ × ℕ × List (ℕ × ℕ))) (known : List ℕ)
    (hk : ∀ p ∈ known, p.Prime) : ∀ p ∈ extendPrimes known rows, p.Prime := by
  induction rows generalizing known with
  | nil => exact hk
  | cons row rest ih =>
    obtain ⟨p, a, factors⟩ := row
    unfold extendPrimes
    apply ih
    split
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact lucasCheck_prime hk ‹_›
      · exact hk q hq
    · exact hk

private def rows : List (List (ℕ × ℕ)) :=
  [[(17, 1), (103, 1), (22027, 1), (60733, 1), (20109707, 1), (48280907, 1), (1270829311, 1)],
   [(2, 1), (41, 1), (173431, 1), (657071, 1), (30344239, 1), (46380001, 1), (219773201, 1)],
   [(3, 1), (11, 1), (17569, 1), (451201, 1), (795661, 1), (1150631, 1), (12068115007271, 1)],
   [(2, 2), (313, 1), (1321, 1), (31891, 1), (38767, 1), (147779, 1), (2196659, 1), (4354334339, 1)],
   [(5, 1), (59, 1), (521471, 1), (16578301, 1), (3092325589, 1), (366485845619, 1)],
   [(2, 1), (3, 1), (2423, 1), (33893, 1), (187651, 1), (22229596969, 1), (1406168840639, 1)],
   [(7, 1), (1597, 1), (25097, 1), (71671, 1), (113011, 1), (895769167, 1), (1419873193, 1)],
   [(2, 3), (239, 1), (617, 1), (6977, 1), (2948241287, 1), (119104952317673327, 1)],
   [(3, 2), (13, 2), (37, 1), (557, 1), (1579, 1), (14633, 1), (16631, 1), (229247, 1), (1046672846981, 1)]]

private def witness : ℕ := 2890244731930958113748244809999999999

private def carries (p m : ℕ) : ℕ :=
  ((Finset.Ico 1 32).filter fun j => p^j ≤ 2*(m % p^j)).card

private theorem carries_le {p m : ℕ} (hp : p.Prime) :
    carries p m ≤ m.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_of_le (Nat.le_max_right 32 _))]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hr,carry⟩ := Finset.mem_filter.mp hj
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,?_⟩,by omega⟩
  have ju := (Finset.mem_Ico.mp hr).2
  omega

private def rowGood (i : ℕ) (f : List (ℕ × ℕ)) : Bool :=
  decide (factorProduct f = witness-i) && f.all (fun pe =>
    let p := pe.1
    let e := pe.2
    decide (p ∈ extendPrimes smallPrimes lucasRows ∧ p^e ∣ witness-i ∧
      ¬ p^(e+1) ∣ witness-i ∧ e ≤ carries p ((witness-i)/p^e) ∧ e ≤ carries p witness))

private theorem row_valuations {i : ℕ} {f : List (ℕ × ℕ)} (hn : i < witness)
    (ok : rowGood i f = true) (p : ℕ) (hp : p.Prime) :
    let m := witness-i
    m.factorization p ≤ (m / p^(m.factorization p)).centralBinom.factorization p ∧
      m.factorization p ≤ witness.centralBinom.factorization p := by
  dsimp only
  by_cases div : p ∣ witness-i
  · obtain ⟨pp,all⟩ := Bool.and_eq_true_iff.mp ok
    rw [← (of_decide_eq_true pp)] at div
    obtain ⟨z,hz,hd⟩ := (Prime.dvd_prod_iff hp.prime).mp div
    obtain ⟨⟨q,e⟩,hq,rfl⟩ := List.mem_map.mp hz
    obtain ⟨known,sd,nsd,uc,nc⟩ := of_decide_eq_true (List.all_eq_true.mp all (q,e) hq)
    have hqpr := extendPrimes_prime lucasRows smallPrimes smallPrimes_prime q known
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hqpr).mp (hp.dvd_of_dvd_pow hd)
    have l := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hn).ne').mp sd
    have u := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hn).ne').not.mp nsd
    have eq : (witness-i).factorization p = e := by omega
    rw [eq]
    exact ⟨uc.trans (carries_le hp), nc.trans (carries_le hp)⟩
  · simp [Nat.factorization_eq_zero_of_not_dvd div]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem certified_terms : ∃ n : ℕ, 9 ≤ n ∧ 210^9 ∣ n+1 ∧
    (∀ p : ℕ, p.Prime → p ≤ 9 → p^9 ∣ n+1) ∧ ∀ i ≤ 8, ∀ p : ℕ, p.Prime →
      (n-i).factorization p ≤ ((n-i)/p^((n-i).factorization p)).centralBinom.factorization p ∧
      (n-i).factorization p ≤ n.centralBinom.factorization p := by
  refine ⟨witness, by decide, by decide, ?_, ?_⟩
  · intro p hp bound
    interval_cases p <;> norm_num at hp <;> decide +kernel
  · have dataset : ∀ i : Fin 9, rowGood i.val ((rows[i.val]?).getD []) = true := by decide +kernel
    intro i hi p hp
    exact row_valuations (by dsimp [witness]; omega) (dataset ⟨i,by omega⟩) p hp

end RadicalWindowNine396





namespace RadicalSieve396

open Finset
open scoped Classical

theorem central_card {p m b : ℕ} (hp : p.Prime) (hb : Nat.log p (2*m) < b) :
    m.centralBinom.factorization p = ((Ico 1 b).filter fun j => p^j ≤ 2*(m % p^j)).card := by
  simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul] using
    (Nat.factorization_choose' (n := m) (k := m) hp (by simpa only [two_mul] using hb))

theorem power_ceiling {m p : ℕ} (hp : p.Prime) (hm : 0 < m)
    (balance : m.factorization p ≤ (m / p^m.factorization p).centralBinom.factorization p) :
    p^(2*m.factorization p) ≤ 2*m := by
  let e := m.factorization p
  let q := m / p^e
  have qpos : 0 < q := Nat.ordCompl_pos p hm.ne'
  have eq : p^e*q=m := Nat.ordProj_mul_ordCompl_eq_self m p
  have v : q.centralBinom.factorization p ≤ Nat.log p (2*q) := by
    rw [central_card hp (Nat.lt_succ_self _)]
    simpa using (Finset.card_filter_le (Finset.Ico 1 (Nat.log p (2*q)+1))
      (fun j => p^j ≤ 2*(q % p^j)))
  have lim : p^e ≤ 2*q := Nat.pow_le_of_le_log (by omega) (balance.trans v)
  change p^(2*e) ≤ 2*m
  calc
    p^(2*e) = p^e*p^e := by rw [two_mul, pow_add]
    _ ≤ p^e*(2*q) := Nat.mul_le_mul_left _ lim
    _ = 2*m := by rw [← eq]; ring

theorem two_levels {p q : ℕ} (hp : p.Prime) (cap : 2*q < p^3) :
    1 ≤ q.centralBinom.factorization p ↔
      p ≤ 2*(q%p) ∨ p^2 ≤ 2*(q%p^2) := by
  rw [central_card hp (Nat.log_lt_of_lt_pow' (by decide : 3 ≠ 0) cap), Nat.one_le_iff_ne_zero,
    Finset.card_ne_zero]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨hr,hc⟩ := mem_filter.mp hj
    obtain ⟨lo,hi⟩ := mem_Ico.mp hr
    interval_cases j <;> simp_all
  · rintro (h | h)
    · exact ⟨1, mem_filter.mpr ⟨by decide, by simpa using h⟩⟩
    · exact ⟨2, mem_filter.mpr ⟨by decide,h⟩⟩

theorem large_test {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : p ∣ m) (hi : 2*m<p^4) :
    (m.factorization p ≤ (m / p^m.factorization p).centralBinom.factorization p) ↔
      (¬ p^2 ∣ m ∧ (p ≤ 2*((m/p)%p) ∨ p^2 ≤ 2*((m/p)%p^2))) := by
  have valpos : 0 < m.factorization p := hp.factorization_pos_of_dvd hm.ne' hd
  have sq := hp.pow_dvd_iff_le_factorization (k := 2) hm.ne'
  have split : p*(m/p) = m := Nat.mul_div_cancel' hd
  have qcap : 2*(m/p)<p^3 := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    calc
      p*(2*(m/p)) = 2*m := by rw [← split]; ring_nf; simp [split]
      _ < p^4 := hi
      _ = p*p^3 := by ring
  constructor
  · intro valid
    have limit := power_ceiling hp hm valid
    have small : m.factorization p < 2 := by
      by_contra! above
      have hpow := Nat.pow_le_pow_right hp.pos (show 4 ≤ 2*m.factorization p by omega)
      omega
    have val : m.factorization p = 1 := by omega
    exact ⟨fun h => (by omega : ¬ 2 ≤ m.factorization p) (sq.mp h),
      (two_levels hp qcap).mp (by simpa [val] using valid)⟩
  · rintro ⟨nosq,criterion⟩
    have h := sq.not.mp nosq
    have val : m.factorization p = 1 := by omega
    simpa [val] using (two_levels hp qcap).mpr criterion


/- The following short-shift identity and scaling lemma are due to @betaww
   in the merged R1.H2.R1.H3.R2.H1.R1.H2.R2 reduction. -/
theorem centralBinom_factorization_short_shift {m i p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hm : p ∣ m) (hi : i < p) :
    (m + i).centralBinom.factorization p = m.centralBinom.factorization p +
      (if p ≤ 2 * i then (2 * m + p).factorization p else 0) := by
  induction i with
  | zero => simp [ne_of_gt hi]
  | succ i ih =>
    have hodd := hp.eq_two_or_odd.resolve_left (by omega)
    have htwo : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have hden : ¬ p ∣ m + i + 1 := by
      rw [Nat.add_assoc, Nat.dvd_add_right hm]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hrec := congrArg (fun n : ℕ => n.factorization p)
      (Nat.succ_mul_centralBinom_succ (m + i))
    simp only [Nat.factorization_mul (by omega : m + i + 1 ≠ 0) (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul (by omega : 2 * (2 * (m + i) + 1) ≠ 0) (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul (by decide : 2 ≠ 0) (by omega : 2 * (m + i) + 1 ≠ 0),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd htwo,
      Nat.factorization_eq_zero_of_not_dvd hden, zero_add] at hrec
    rw [show m + (i + 1) = m + i + 1 by omega, hrec, ih (by omega)]
    by_cases he : 2 * i + 1 = p
    · rw [show 2 * (m + i) + 1 = 2 * m + p by omega, if_neg (by omega), if_pos (by omega)]
      omega
    · have hn : ¬ p ∣ 2 * (m + i) + 1 := by
        rw [show 2 * (m + i) + 1 = 2 * m + (2 * i + 1) by omega,
          Nat.dvd_add_right (dvd_mul_of_dvd_right hm 2)]
        intro hd
        exact he (Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega))
      rw [Nat.factorization_eq_zero_of_not_dvd hn, zero_add]
      by_cases hb : p ≤ 2 * i
      · rw [if_pos hb, if_pos (by omega)]
      · rw [if_neg hb, if_neg (by omega)]

lemma central_factorial_balance (n p : ℕ) :
    n.centralBinom.factorization p + n.factorial.factorization p + n.factorial.factorization p =
      (2 * n).factorial.factorization p := by
  have h : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    simpa [Nat.centralBinom_eq_two_mul_choose, two_mul] using
      (Nat.choose_mul_factorial_mul_factorial (n := n + n) (k := n) (by omega))
  have hv := congrArg (fun x : ℕ => x.factorization p) h
  simpa [Nat.factorization_mul, Nat.centralBinom_ne_zero, Nat.factorial_ne_zero,
    Finsupp.add_apply] using hv

lemma scale_central {p : ℕ} (hp : p.Prime) (q : ℕ) :
    (p*q).centralBinom.factorization p = q.centralBinom.factorization p := by
  have h := central_factorial_balance (p*q) p
  rw [show 2 * (p * q) = p * (2*q) by ring, Nat.factorization_factorial_mul hp,
    Nat.factorization_factorial_mul hp] at h
  have hq := central_factorial_balance q p
  omega


theorem scale_pow {p : ℕ} (hp : p.Prime) (e q : ℕ) :
    (p^e*q).centralBinom.factorization p = q.centralBinom.factorization p := by
  induction e with
  | zero => simp
  | succ e ih => simpa only [pow_succ', Nat.mul_assoc, scale_central hp] using ih

theorem cofactor_le_endpoint {p m i : ℕ} (hp : p.Prime) (hp2 : 2<p) (hd : p ∣ m) (hi : i<p) :
    (m / p^m.factorization p).centralBinom.factorization p ≤ (m+i).centralBinom.factorization p := by
  have sc := scale_pow hp (m.factorization p) (m / p^m.factorization p)
  rw [show p^m.factorization p * (m / p^m.factorization p) = m from Nat.ordProj_mul_ordCompl_eq_self m p] at sc
  rw [← sc, centralBinom_factorization_short_shift hp hp2 hd hi]
  omega


theorem period_iff {k x : ℕ} : (∏ p ∈ (Icc 2 (k+1)).filter Nat.Prime, p^(k+1)) ∣ x ↔ ∀ p : ℕ, p.Prime → p ≤ k+1 → p^(k+1) ∣ x := by
  constructor
  · intro hd p hp hpk
    have mem : p ∈ (Icc 2 (k+1)).filter Nat.Prime := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hpk⟩,hp⟩
    exact (Finset.dvd_prod_of_mem (fun p => p^(k+1)) mem).trans hd
  · intro hd
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hpm q hqm neq
      exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes (mem_filter.mp hpm).2
        (mem_filter.mp hqm).2).mpr neq).pow _ _)
    · intro p hm
      exact hd p (mem_filter.mp hm).2 (mem_Icc.mp (mem_filter.mp hm).1).2

theorem period_pos (k : ℕ) : 0 < (∏ p ∈ (Icc 2 (k+1)).filter Nat.Prime, p^(k+1)) := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (mem_filter.mp hp).2.pos _

theorem survives {T C D : ℕ} {s : Finset ℕ} {f : ℕ → Prop} [DecidablePred f]
    (num : T < C*s.card) (both : s.card ≤ D*(s.filter f).card) : ∃ t ∈ s, f t := by
  have nonempty : (s.filter f).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! empty
    have ez : (s.filter f).card = 0 := by omega
    rw [ez, Nat.mul_zero] at both
    have sz : s.card = 0 := by omega
    simp [sz] at num
  obtain ⟨t,ht⟩ := nonempty
  exact ⟨t, mem_filter.mp ht⟩

end RadicalSieve396


namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R3_H2_R2

open Finset
open scoped Classical

/-- Enough candidates survive the two-level test at the large primes. -/
def H1 : Prop :=
  ∀ k : ℕ, 9 ≤ k → ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, ∃ T ≥ M,
    T < C * ((range T).filter fun t =>
      let n := (∏ p ∈ (Icc 2 (k+1)).filter Nat.Prime, p^(k+1))*(t+1)-1
      k+1 ≤ n ∧ ∀ i ≤ k, ∀ p : ℕ, p.Prime → k+1 < p → p ∣ n-i →
        2*(n-i) < p^4 → ¬p^2 ∣ n-i ∧
          (p ≤ 2*(((n-i)/p)%p) ∨ p^2 ≤ 2*(((n-i)/p)%p^2))).card

/-- When the two-level candidates are numerous, a positive fraction
also passes the complementary tests on the same interval. -/
def H2 : Prop :=
  ∀ k C : ℕ, 9 ≤ k → 0<C → ∃ D M : ℕ, 0<D ∧ ∀ T ≥ M,
    let S := (range T).filter fun t =>
      let n := (∏ p ∈ (Icc 2 (k+1)).filter Nat.Prime, p^(k+1))*(t+1)-1
      k+1 ≤ n ∧ ∀ i ≤ k, ∀ p : ℕ, p.Prime → k+1 < p → p ∣ n-i →
        2*(n-i) < p^4 → ¬p^2 ∣ n-i ∧
          (p ≤ 2*(((n-i)/p)%p) ∨ p^2 ≤ 2*(((n-i)/p)%p^2))
    T < C*S.card → S.card ≤ D*(S.filter fun t =>
      let n := (∏ p ∈ (Icc 2 (k+1)).filter Nat.Prime, p^(k+1))*(t+1)-1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → k+1<p → p ∣ n-i → p^4 ≤ 2*(n-i) →
        let e := (n-i).factorization p
        e ≤ ((n-i)/p^e).centralBinom.factorization p).card

open RadicalSieve396

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R3.H2 := by
  intro high survive k hk
  by_cases small : k ≤ 8
  · obtain ⟨n,hn,_hrad,smallP,window⟩ := RadicalWindowNine396.certified_terms
    refine ⟨n,by omega,?_,?_,?_⟩
    · intro p hp hpk
      exact (pow_dvd_pow p (by omega : k+1 ≤ 9)).trans (smallP p hp (by omega))
    · intro p hp _ _ i hi
      exact (window i (by omega) p hp).2
    · intro p hp _ i hi _
      exact (window i (by omega) p hp).1
  · have hk9 : 9 ≤ k := by omega
    obtain ⟨C,hC,often⟩ := high k hk9
    obtain ⟨D,M,_hD,same⟩ := survive k C hk9 hC
    obtain ⟨T,hT,num⟩ := often M
    obtain ⟨t,hs,lower⟩ := survives num (same T hT num)
    obtain ⟨_,upper⟩ := mem_filter.mp hs
    let n := (∏ p ∈ (Icc 2 (k+1)).filter Nat.Prime, p^(k+1))*(t+1)-1
    obtain ⟨hn,test⟩ := upper
    have val (i : ℕ) (hi : i≤k) (p : ℕ) (hp : p.Prime) (pl : k+1<p) (hd : p ∣ n-i) :
        (n-i).factorization p ≤ ((n-i)/p^((n-i).factorization p)).centralBinom.factorization p := by
      by_cases cap : 2*(n-i)<p^4
      · apply (large_test hp (by change k+1≤n at hn; omega) hd cap).mpr
        exact test i hi p hp pl hd cap
      · exact lower i hi p hp pl hd (by change p^4 ≤ 2*(n-i); omega)
    change k+1 ≤ n at hn
    refine ⟨n,hn,?_,?_,?_⟩
    · apply period_iff.mp
      have pos := Nat.mul_pos (period_pos k) (Nat.succ_pos t)
      have eq : n+1=(∏ p ∈ (Icc 2 (k+1)).filter Nat.Prime, p^(k+1))*(t+1) := by dsimp [n]; omega
      rw [eq]
      exact dvd_mul_right ..
    · intro p hp pl _ i hi
      by_cases hd : p ∣ n-i
      · have shift := cofactor_le_endpoint (m := n-i) (i := i) hp (by omega) hd (by omega)
        rw [Nat.sub_add_cancel (by omega)] at shift
        exact (val i hi p hp pl hd).trans shift
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
    · intro p hp pl i hi hd
      exact val i hi p hp (by omega) hd


end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R3_H2_R2

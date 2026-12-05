import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1
import Mathlib

/-!
Unconditional reductions for Step H1 of Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R1:

1. Core deficiency: every solution forces sigma*(c) < 2*c, closing all non-deficient cores.
2. Unconditional prime-power exponent bound: via packet distribution across cyclotomic layers
   and the Mersenne shift-forest bound, every prime s satisfies a.factorization s <= c.
3. Unconditional seed-prime elimination: any prime q dividing both d = ord_p(-2) and 2^a + 1
   with q > max 3 c lies in S and satisfies 1 < ord_q(-2) < q <= d < ord_r(-2). Iterating
   this order descent at most m = a.primeFactors.card times along a.primeFactors, combined
   with the unconditional valuation cap a.factorization s <= c, bounds all seed prime divisors
   of d in terms of any bound on non-seed prime divisors (not dividing 2^a + 1).
4. Complete closure of core c = 9 (all powerful cores c < 27 divisible by 3): splitting u into
   four packets (3, (2^q+1)/3, (2^(q*r1)+1)/(2^q+1), and the cofactor) when 3 divides c (so
   3 is not in S) and applying Graham's Mersenne path and tail bounds to (2^q+1)/3 forces
   every one of the first three packets to carry an odd factor >= 3 from c, giving 27 <= c.
5. For cores not divisible by 3: 3 lies in S, 3 does not divide a, all 2-mod-3 prime divisors
   of a are bounded by c unconditionally, and cores whose prime factors are all 1 mod 3 are
   completely closed with L = c.

This leaves three sharp non-seed regimes on strictly deficient cores with m >= 1:
- H1: cores coprime to 3 having a 2-mod-3 prime factor, at non-seed 1-mod-3 primes q of d.
- H2: cores divisible by 3 with 27 <= c, at non-seed 2-mod-3 primes q of d.
- H3: cores divisible by 3 with 27 <= c, at non-seed 1-mod-3 primes q of d.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R2

open Finset

-- ============================================================================
-- Section 1. Core deficiency and basic divisibility helpers
-- ============================================================================

lemma u_eq_seed_mul_sigma {c a : ℕ} (hc : Odd c) (ha : a ≠ 0) :
    let b := 2 ^ a * c
    (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) =
      (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2a0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)
  have h2ndvd : ¬ 2 ∣ c := hc.not_two_dvd_nat
  have h2nmem : 2 ∉ c.primeFactors := fun h => h2ndvd (Nat.dvd_of_mem_primeFactors h)
  have hcfac2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2ndvd
  let b := 2 ^ a * c
  have hb_pf : b.primeFactors = insert 2 c.primeFactors := by
    dsimp only [b]
    rw [Nat.primeFactors_mul h2a0 hc0, Nat.primeFactors_pow 2 ha,
      Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
  have hb_fac2 : b.factorization 2 = a := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hcfac2, add_zero]
  have hb_fac_odd : ∀ q ∈ c.primeFactors, b.factorization q = c.factorization q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => h2nmem (h ▸ hq)
    have hqndvd : ¬ q ∣ 2 ^ a := fun hd =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow hd))
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hqndvd, zero_add]
  dsimp only
  change (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) = _
  rw [hb_pf, Finset.prod_insert h2nmem, hb_fac2, add_comm 1 (2 ^ a)]
  congr 1
  exact Finset.prod_congr rfl (fun q hq => by rw [hb_fac_odd q hq])

lemma core_deficient {c a σ : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (hp : ∀ p ∈ S, 0 < p)
    (h : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    σ < 2 * c := by
  by_contra! large
  have prodpos : 0 < ∏ p ∈ S, p := Finset.prod_pos hp
  have mono : (∏ p ∈ S, p) ≤ ∏ p ∈ S, (1 + p) :=
    Finset.prod_le_prod' (fun p _ => Nat.le_add_left p 1)
  have strict : (2 ^ a) * (2 * c) < (2 ^ a + 1) * σ := calc
    (2 ^ a) * (2 * c) < (2 ^ a + 1) * (2 * c) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)
    _ ≤ (2 ^ a + 1) * σ := Nat.mul_le_mul_left _ large
  have hh := (Nat.mul_lt_mul_of_pos_right strict prodpos).trans_le
    (Nat.mul_le_mul_left _ mono)
  rw [h] at hh
  nlinarith

lemma numerator_factor {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    2 ^ a + 1 ∣ ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) := by
  have hc0 := hc.pos.ne'
  have hpow : (2 : ℕ) ^ a ≠ 0 := by positivity
  have h2c : ¬ 2 ∣ c := hc.not_two_dvd_nat
  have hv : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul hpow hc0, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd h2c,
      add_zero]
  have hm : 2 ∈ (2 ^ a * c).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c, mul_ne_zero hpow hc0⟩
  simpa [hv, Nat.add_comm] using Finset.dvd_prod_of_mem
    (fun q : ℕ => 1 + q ^ (2 ^ a * c).factorization q) hm

lemma mem_of_prime_dvd_prod {S : Finset ℕ} (hS : ∀ t ∈ S, t.Prime) {s : ℕ} (hs : s.Prime)
    (h : s ∣ ∏ t ∈ S, t) : s ∈ S := by
  obtain ⟨t, ht, hst⟩ := (hs.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp h
  have := ((hS t ht).dvd_iff_eq hs.ne_one).mp hst
  exact this ▸ ht

-- ============================================================================
-- Section 2. Packet distribution and unconditional exponent valuation bound
-- ============================================================================

lemma distribute_packets (I S : Finset ℕ) (B : ℕ → ℕ) (C : ℕ)
    (primes : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (bal : (∏ i ∈ I, B i) * (∏ p ∈ S, (1 + p)) = C * (∏ p ∈ S, p)) :
    ∃ M : ℕ → ℕ, ∃ T : ℕ → Finset ℕ, (∏ i ∈ I, M i) = C ∧
      ∀ i ∈ I, T i ⊆ S ∧ B i * (∏ p ∈ T i, (1 + p)) = M i * (∏ p ∈ T i, p) := by
  classical
  induction S using Finset.induction_on_max generalizing B with
  | empty =>
    refine ⟨B, fun _ => ∅, by simpa using bal, ?_⟩
    simp
  | insert p S smaller ih =>
    have off : p ∉ S := fun h => (smaller p h).false
    have pp := (primes p (mem_insert_self _ _)).1
    have lo := (primes p (mem_insert_self _ _)).2
    have rest (r : ℕ) (hr : r ∈ S) := primes r (mem_insert_of_mem hr)
    have notShift (r : ℕ) (hr : r ∈ insert p S) : ¬ p ∣ 1 + r := by
      rcases mem_insert.mp hr with heq | hr
      · subst r
        intro h
        have : p ∣ 1 := (Nat.dvd_add_left (dvd_refl p)).mp h
        exact pp.not_dvd_one this
      · have lt := smaller r hr
        have ro := (rest r hr).1.odd_of_ne_two (by have := (rest r hr).2; omega)
        have po := pp.odd_of_ne_two (by omega)
        obtain ⟨i, hi⟩ := ro
        obtain ⟨j, hj⟩ := po
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hit : p ∣ (∏ i ∈ I, B i) * (∏ r ∈ insert p S, (1 + r)) := bal ▸
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t : ℕ => t) (mem_insert_self p S)) C
    have into := (pp.dvd_mul.mp hit).resolve_right
      (fun h => by obtain ⟨r, hr, dh⟩ := (pp.prime.dvd_finsetProd_iff _).mp h; exact notShift r hr dh)
    obtain ⟨j, hj, dj⟩ := (pp.prime.dvd_finsetProd_iff _).mp into
    obtain ⟨z, hz⟩ := dj
    let B' := Function.update B j (z * (1 + p))
    have bnew : (∏ i ∈ I, B' i) = z * (1 + p) * ∏ i ∈ I.erase j, B i := by
      simpa [B', Finset.sdiff_singleton_eq_erase] using Finset.prod_update_of_mem hj B (z * (1 + p))
    have bold : (∏ i ∈ I, B i) = p * z * ∏ i ∈ I.erase j, B i := by
      rw [← hz, Finset.mul_prod_erase _ _ hj]
    rw [bold, Finset.prod_insert off, Finset.prod_insert off] at bal
    have newBal : (∏ i ∈ I, B' i) * (∏ r ∈ S, (1 + r)) = C * (∏ r ∈ S, r) := by
      rw [bnew]
      apply Nat.eq_of_mul_eq_mul_left pp.pos
      linear_combination bal
    obtain ⟨M, T, product, tracks⟩ := ih B' rest newBal
    refine ⟨M, Function.update T j (insert p (T j)), product, ?_⟩
    intro i hi
    obtain ⟨sub, track⟩ := tracks i hi
    by_cases eq : i = j
    · subst i
      rw [Function.update_self]
      have nf : p ∉ T j := fun h => off (sub h)
      refine ⟨insert_subset_insert _ sub, ?_⟩
      simp only [B', Function.update_self] at track
      rw [hz, prod_insert nf, prod_insert nf]
      linear_combination p * track
    · rw [Function.update_of_ne eq]
      rw [show B' i = B i by simp [B', eq]] at track
      exact ⟨sub.trans (subset_insert _ _), track⟩

lemma pure_packet {n a c : ℕ} {M : ℕ → ℕ} (odd : Odd c) (large : c < 2 ^ n)
    (eq : (∏ i ∈ range (n + 1), M i) = 2 ^ a * c) :
    ∃ i ∈ range n, ∃ k : ℕ, M i = 2 ^ k := by
  classical
  let oddpart := fun m : ℕ => m / 2 ^ (m.factorization 2)
  have multi (x y : ℕ) : oddpart (x * y) = oddpart x * oddpart y := Nat.ordCompl_mul x y 2
  have prod_rule (s : Finset ℕ) : oddpart (∏ i ∈ s, M i) = ∏ i ∈ s, oddpart (M i) := by
    induction s using Finset.induction_on with
    | empty => simp [oddpart]
    | @insert i s off ih => rw [prod_insert off, prod_insert off, multi, ih]
  have nz : ∀ i ∈ range (n + 1), M i ≠ 0 := Finset.prod_ne_zero_iff.mp
    (eq ▸ (mul_ne_zero (by positivity) odd.pos.ne'))
  have positive (i : ℕ) (hi : i ∈ range (n + 1)) : 0 < oddpart (M i) :=
    Nat.ordCompl_pos 2 (nz i hi)
  have endprod := congrArg oddpart eq
  rw [prod_rule, show oddpart (2 ^ a * c) = c from Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two odd.not_two_dvd_nat,
    Finset.prod_range_succ] at endprod
  by_contra! none
  have two (i : ℕ) (hi : i ∈ range n) : 2 ≤ oddpart (M i) := by
    have pos := positive i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    by_contra! h
    have one : oddpart (M i) = 1 := by omega
    have fac := Nat.ordProj_mul_ordCompl_eq_self (M i) 2
    change 2 ^ ((M i).factorization 2) * oddpart (M i) = M i at fac
    rw [one, mul_one] at fac
    exact none i hi _ fac.symm
  have low : 2 ^ n ≤ ∏ i ∈ range n, oddpart (M i) := by
    simpa using Finset.prod_le_prod (s := range n) (f := fun _ : ℕ => 2) (g := fun i => oddpart (M i))
      (fun _ _ => Nat.zero_le _) two
  have last := positive n (Finset.mem_range.mpr (by omega))
  nlinarith

lemma inherited_seed {a n : ℕ} (oa : Odd a) (h : n ∣ a) :
    2 ^ n + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := h
  simpa [pow_mul] using (Nat.odd_mul.mp oa).2.nat_add_dvd_pow_add_pow (2 ^ n) 1

lemma get_pure_level {q n a c u : ℕ} {S : Finset ℕ} (oq : Odd q) (oa : Odd a) (oc : Odd c)
    (large : c < 2 ^ n) (tower : q ^ (n + 1) ∣ a) (seed : 2 ^ a + 1 ∣ u)
    (primes : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (bal : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    ∃ j < n, ∃ F k : ℕ, ∃ T : Finset ℕ, T ⊆ S ∧
      F * (2 ^ (q ^ (j + 1)) + 1) = (2 ^ (q ^ (j + 1))) ^ q + 1 ∧
      F * (∏ p ∈ T, (1 + p)) = 2 ^ k * (∏ p ∈ T, p) := by
  classical
  let N : ℕ → ℕ := fun j => 2 ^ (q ^ (j + 1)) + 1
  let block : ℕ → ℕ := fun j => N (j + 1) / N j
  have step (j : ℕ) : N j ∣ N (j + 1) :=
    inherited_seed (show Odd (q ^ (j + 1 + 1)) from oq.pow) (Nat.pow_dvd_pow q (by omega))
  have identity (j : ℕ) : block j * N j = N (j + 1) := Nat.div_mul_cancel (step j)
  have telescope (t : ℕ) : (∏ j ∈ range t, block j) * N 0 = N t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [prod_range_succ]
      calc
        _ = block t * ((∏ j ∈ range t, block j) * N 0) := by ring
        _ = N (t + 1) := by rw [ih, identity]
  have ud : (∏ j ∈ range n, block j) ∣ u :=
    ((dvd_mul_right _ (N 0)).trans (show (∏ j ∈ range n, block j) * N 0 ∣ N n from (telescope n) ▸ dvd_refl _)).trans
      ((inherited_seed oa tower).trans seed)
  obtain ⟨z, hz⟩ := ud
  let B := fun i : ℕ => if i = n then z else block i
  have prodB : (∏ i ∈ range (n + 1), B i) = u := by
    rw [prod_range_succ, hz]
    apply congrArg₂ (· * ·)
    · exact prod_congr rfl (fun i hi => if_neg (Nat.ne_of_lt (mem_range.mp hi)))
    · simp [B]
  have eqB : (∏ i ∈ range (n + 1), B i) * (∏ p ∈ S, (1 + p)) = (2 ^ (a + 1) * c) * (∏ p ∈ S, p) := by
    rw [prodB, bal, pow_succ]; ring
  obtain ⟨M, T, prodM, hT⟩ := distribute_packets _ _ _ _ primes eqB
  obtain ⟨j, hj, k, hk⟩ := pure_packet oc large prodM
  have lt := mem_range.mp hj
  have jf : j ∈ range (n + 1) := mem_range.mpr (by omega)
  obtain ⟨sub, track⟩ := hT j jf
  refine ⟨j, lt, block j, k, T j, sub, ?_, ?_⟩
  · change block j * N j = _
    rw [identity]; simp [N, pow_succ (n := j + 1), pow_mul]
  · simpa [B, Nat.ne_of_lt lt, hk] using track

lemma pure_leaf_estimate {F k : ℕ} {T : Finset ℕ}
    (primes : ∀ p ∈ T, p.Prime ∧ 3 ≤ p)
    (eq : F * (∏ p ∈ T, (1 + p)) = 2 ^ k * (∏ p ∈ T, p)) :
    ∃ L ⊆ T, (∀ p ∈ L, ∃ j : ℕ, p + 1 = 2 ^ j) ∧
      (∑ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1)) ≤ 2 * (∑ p ∈ L, (1 : ℝ) / ((p : ℝ) - 1)) := by
  classical
  let L := T.filter (fun p => ∃ j : ℕ, p + 1 = 2 ^ j)
  let N := T \ L
  have sub : L ⊆ T := filter_subset _ _
  have tpos : (∏ p ∈ T, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (primes p hp).1.ne_zero)
  have spos : (∏ p ∈ T, (1 + p)) ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have fpos : F ≠ 0 := by rintro rfl; simp [tpos] at eq
  have one (r : ℕ) (hr : r ∈ T) : (∑ p ∈ T, (1 + p).factorization r) ≤ 1 := by
    have pr := (primes r hr).1
    have r2 : r ≠ 2 := by have := (primes r hr).2; omega
    have not2 : ¬ r ∣ 2 ^ k := fun dv => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv))
    have val : (∏ p ∈ T, p).factorization r = 1 := by
      rw [Nat.factorization_prod (fun p hp => (primes p hp).1.ne_zero), Finsupp.finsetSum_apply]
      rw [sum_congr rfl (fun p hp => by rw [(primes p hp).1.factorization, Finsupp.single_apply])]
      simp [hr]
    have factor := congrArg (fun m : ℕ => m.factorization r) eq
    simp only [Nat.factorization_mul fpos spos, Nat.factorization_mul (by positivity : 2 ^ k ≠ 0) tpos,
      Finsupp.add_apply, val, Nat.factorization_eq_zero_of_not_dvd not2, zero_add,
      Nat.factorization_prod_apply (g := fun p : ℕ => 1 + p) (fun _ _ => by omega)] at factor
    omega
  have child (p : ℕ) (hp : p ∈ N) : ∃ r ∈ T, r ∣ 1 + p ∧ 2 * r ≤ 1 + p := by
    obtain ⟨ht, notleaf⟩ := mem_sdiff.mp hp
    have nz : 1 + p ≠ 0 := by omega
    let j := (1 + p) / 2 ^ ((1 + p).factorization 2)
    have notone : j ≠ 1 := by
      intro hj
      have fac := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
      change 2 ^ ((1 + p).factorization 2) * j = 1 + p at fac
      rw [hj, mul_one] at fac
      exact notleaf (mem_filter.mpr ⟨ht, _, by simpa [Nat.add_comm] using fac.symm⟩)
    obtain ⟨r, prime, dvdj⟩ := Nat.exists_prime_and_dvd notone
    have dvd : r ∣ 1 + p := dvdj.trans (Nat.ordCompl_dvd _ _)
    have r2 : r ≠ 2 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two nz dvdj
    have notpow : ¬ r ∣ 2 ^ k := fun h => r2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h))
    have rhs : r ∣ 2 ^ k * (∏ p ∈ T, p) := eq ▸ dvd_mul_of_dvd_right (dvd.trans (dvd_prod_of_mem _ ht)) _
    obtain ⟨s, hs, ds⟩ := (prime.prime.dvd_finsetProd_iff _).mp ((prime.dvd_mul.mp rhs).resolve_left notpow)
    have rt : r ∈ T := (Nat.prime_dvd_prime_iff_eq prime (primes s hs).1).mp ds ▸ hs
    have op := (primes p ht).1.odd_of_ne_two (by have := (primes p ht).2; omega)
    obtain ⟨v, hv⟩ := op
    have d2 : 2 ∣ 1 + p := by omega
    have both := ((Nat.coprime_primes Nat.prime_two prime).mpr (Ne.symm r2)).mul_dvd_of_dvd_of_dvd d2 dvd
    exact ⟨r, rt, dvd, Nat.le_of_dvd (by omega) both⟩
  let successor := fun p : ℕ => if hp : p ∈ N then (child p hp).choose else 0
  have good (p : ℕ) (hp : p ∈ N) : successor p ∈ T ∧ successor p ∣ 1 + p ∧ 2 * successor p ≤ 1 + p := by
    simpa [successor, hp] using (child p hp).choose_spec
  have inject : Set.InjOn successor N := by
    intro p hp s hs same
    by_contra different
    let r := successor p
    have rp := good p hp
    have rs := good s hs
    rw [← same] at rs
    have pr := (primes r rp.1).1
    have pair : ({p, s} : Finset ℕ) ⊆ T := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact (mem_sdiff.mp hp).1
      · exact (mem_sdiff.mp hs).1
    have sumle := sum_le_sum_of_subset_of_nonneg (f := fun t : ℕ => (1 + t).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair different] at sumle
    have first := pr.factorization_pos_of_dvd (by omega : 1 + p ≠ 0) rp.2.1
    have second := pr.factorization_pos_of_dvd (by omega : 1 + s ≠ 0) rs.2.1
    have total := one r rp.1
    omega
  let w := fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1)
  have contract (p : ℕ) (hp : p ∈ N) : 2 * w p ≤ w (successor p) := by
    obtain ⟨hit, _, bound⟩ := good p hp
    have pbound := (primes p (mem_sdiff.mp hp).1).2
    have sbound := (primes _ hit).2
    have preal : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    have sreal : (1 : ℝ) < successor p := by exact_mod_cast (by omega : 1 < successor p)
    have chain : 2 * (successor p : ℝ) ≤ 1 + p := by exact_mod_cast bound
    dsimp [w]
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have shrink := sum_le_sum contract
  rw [← mul_sum, ← sum_image inject] at shrink
  have inside : N.image successor ⊆ T := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    exact (good p hp).1
  have cost := sum_le_sum_of_subset_of_nonneg (f := w) inside (fun p hp _ => by
    have h := (primes p hp).2
    have : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    exact div_nonneg (by norm_num) (by linarith))
  have split : (∑ p ∈ N, w p) + (∑ p ∈ L, w p) = ∑ p ∈ T, w p := sum_sdiff sub
  refine ⟨L, sub, fun p hp => (mem_filter.mp hp).2, ?_⟩
  change (∑ p ∈ T, w p) ≤ 2 * (∑ p ∈ L, w p)
  linarith

lemma ratio_budget {b u : ℕ} {S T : Finset ℕ} (bnz : 0 < b)
    (bu : b ≤ u) (pr : ∀ p ∈ S, p.Prime) (sub : T ⊆ S)
    (eq : u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p)) :
    (∏ p ∈ T, (1 + 1 / (p : ℝ))) ≤ 2 := by
  have subset := Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => 1 + 1 / (p : ℝ)) sub
    (fun _ _ => by positivity) (fun p _ _ => by linarith [show 0 ≤ 1 / (p : ℝ) by positivity])
  apply subset.trans
  have den0 : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) := Finset.prod_pos (fun p hp => by exact_mod_cast (pr p hp).pos)
  have eqr := congrArg (fun n : ℕ => (n : ℝ)) eq
  push_cast at eqr
  have mono : (b : ℝ) ≤ u := by exact_mod_cast bu
  have upos : (0 : ℝ) < u := by exact_mod_cast bnz.trans_le bu
  have prod : (∏ p ∈ S, (1 + 1 / (p : ℝ))) =
      (∏ p ∈ S, (1 + (p : ℝ))) / ∏ p ∈ S, (p : ℝ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have non : (p : ℝ) ≠ 0 := by exact_mod_cast (pr p hp).ne_zero
    field_simp
    ring
  rw [prod]
  apply (div_le_iff₀ den0).mpr
  apply le_of_mul_le_mul_left (a := (u : ℝ)) _ upos
  rw [eqr]
  nlinarith [mul_nonneg (sub_nonneg.mpr mono) den0.le]

lemma leaf_weights (L : Finset ℕ) (i : ℕ → ℕ) (X : ℝ) (hX : 8 ≤ X)
    (shape : ∀ p ∈ L, (p : ℝ) + 1 = 4 * X * 4 ^ i p) :
    X * (∑ p ∈ L, 1 / ((p : ℝ) - 1)) ≤ 16 / 45 := by
  classical
  have inj : Set.InjOn i ↑L := by
    intro a ha b hb he
    have hab := shape a ha
    rw [he, ← shape b hb] at hab
    exact_mod_cast (show (a : ℝ) = b by linarith)
  have single (p : ℕ) (hp : p ∈ L) : X * (1 / ((p : ℝ) - 1)) ≤
      (4 / 15 : ℝ) * (1 / 4 : ℝ) ^ i p := by
    have pows : 1 ≤ (4 : ℝ) ^ i p := one_le_pow₀ (by norm_num)
    have prod : 8 ≤ X * 4 ^ i p := by nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr pows)]
    have form := shape p hp
    have pos : 0 < (p : ℝ) - 1 := by nlinarith
    rw [div_pow, one_pow, mul_one_div, mul_one_div]
    apply (div_le_div_iff₀ pos (by positivity)).mpr
    nlinarith
  have series := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hs := series.summable.sum_le_tsum (L.image i) (fun n _ => by positivity)
  rw [series.tsum_eq, Finset.sum_image inj] at hs
  norm_num only [show (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num] at hs
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ L, (4 / 15 : ℝ) * (1 / 4 : ℝ) ^ i p := Finset.sum_le_sum single
    _ ≤ 16 / 45 := by rw [← Finset.mul_sum]; linarith

lemma reciprocal_product (T : Finset ℕ) (hp : ∀ p ∈ T, 2 ≤ p) :
    1 - (∑ p ∈ T, 1 / ((p : ℝ) - 1)) ≤
      ∏ p ∈ T, (1 + 1 / (p : ℝ))⁻¹ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T ht ih =>
    have p2 : 2 ≤ p := hp p (by simp)
    have pr : (2 : ℝ) ≤ p := by exact_mod_cast p2
    have sub : ∀ k ∈ T, 2 ≤ k := fun k hk => hp k (by simp [hk])
    have acc := ih sub
    have sumNonneg : 0 ≤ ∑ k ∈ T, 1 / ((k : ℝ) - 1) := by
      apply Finset.sum_nonneg
      intro k hk
      have bound : (2 : ℝ) ≤ k := by exact_mod_cast sub k hk
      exact one_div_nonneg.mpr (by linarith)
    have pos : 0 < (p : ℝ) := by linarith
    have den : 0 < (p : ℝ) - 1 := by linarith
    have scal : (1 + 1 / (p : ℝ))⁻¹ = (p : ℝ) / (p + 1) := by field_simp
    rw [Finset.sum_insert ht, Finset.prod_insert ht, scal]
    apply le_trans _ (mul_le_mul_of_nonneg_left acc (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hdiv : 1 ≤ (1 / ((p : ℝ) - 1)) * (p + 1) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ den]; linarith
    linarith

lemma forest_impossible (T L : Finset ℕ) (i : ℕ → ℕ) (X : ℝ) (q : ℕ)
    (hX : 8 ≤ X) (hq : 2 ≤ q) (hp : ∀ p ∈ T, 2 ≤ p)
    (shape : ∀ p ∈ L, (p : ℝ) + 1 = 4 * X * 4 ^ i p)
    (tree : (∑ p ∈ T, 1 / ((p : ℝ) - 1)) ≤ 2 * ∑ p ∈ L, 1 / ((p : ℝ) - 1))
    (ratio : (∏ p ∈ T, (1 + 1 / (p : ℝ))⁻¹) = (1 + 1 / X ^ q) / (1 + 1 / X)) : False := by
  have b := leaf_weights L i X hX shape
  have a := reciprocal_product T hp
  rw [ratio] at a
  have xp : 0 < X := by linarith
  have havePow : X ^ 2 ≤ X ^ q := pow_le_pow_right₀ (by linarith) hq
  have hi : 1 / X ^ q ≤ 1 / X ^ 2 := one_div_le_one_div_of_le (by positivity) havePow
  have scaled := mul_le_mul_of_nonneg_left tree xp.le
  have cut : (1 - 32 / (45 * X)) ≤ (1 + 1 / X ^ 2) / (1 + 1 / X) := by
    apply le_trans _ (a.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    have : (∑ p ∈ T, 1 / ((p : ℝ) - 1)) ≤ 32 / (45 * X) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    linarith
  field_simp [ne_of_gt xp] at cut
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) xp.le]

lemma pure_packet_impossible (x q : ℕ) (T L : Finset ℕ) (ox : Odd x) (hx : 3 ≤ x)
    (hq : 2 ≤ q) (sub : L ⊆ T) (ps : ∀ p ∈ T, p.Prime ∧ 2 ^ x < p)
    (leaves : ∀ p ∈ L, ∃ k : ℕ, p + 1 = 2 ^ k)
    (tree : (∑ p ∈ T, 1 / ((p : ℝ) - 1)) ≤ 2 * ∑ p ∈ L, 1 / ((p : ℝ) - 1))
    (ratio : (∏ p ∈ T, (1 + 1 / (p : ℝ))) =
        (1 + 1 / (2 : ℝ) ^ x) / (1 + 1 / ((2 : ℝ) ^ x) ^ q)) : False := by
  classical
  have lift (p : ℕ) (hp : p ∈ L) : ∃ i : ℕ, (p : ℝ) + 1 = 4 * (2 : ℝ) ^ x * 4 ^ i := by
    obtain ⟨k, hk⟩ := leaves p hp
    obtain ⟨pp, g⟩ := ps p (sub hp)
    have xk : x < k := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have mm : mersenne k = p := by unfold mersenne; omega
    have oddk := (Nat.Prime.of_mersenne (mm ▸ pp)).odd_of_ne_two (by omega)
    obtain ⟨u, hu⟩ := oddk
    obtain ⟨v, hv⟩ := ox
    let i := (k - x - 2) / 2
    have ki : k = x + 2 + 2 * i := by dsimp [i]; omega
    refine ⟨i, ?_⟩
    have realHK : (p : ℝ) + 1 = 2 ^ k := by exact_mod_cast hk
    rw [realHK, ki, pow_add, pow_add, pow_mul]
    ring
  let i : ℕ → ℕ := fun p => if hp : p ∈ L then (lift p hp).choose else 0
  have shape (p : ℕ) (hp : p ∈ L) : (p : ℝ) + 1 = 4 * (2 : ℝ) ^ x * 4 ^ (i p) := by
    simpa [i, hp] using (lift p hp).choose_spec
  apply forest_impossible T L i ((2 : ℝ) ^ x) q _ hq (fun p h => (ps p h).1.two_le) shape tree
  · rw [Finset.prod_inv_distrib, ratio, inv_div]
  · calc
      (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ x := pow_le_pow_right₀ (by norm_num) hx

lemma packet_ratio (x q F k : ℕ) (T : Finset ℕ) (hx : 3 ≤ x) (hq : 2 ≤ q)
    (ps : ∀ p ∈ T, p.Prime)
    (block : F * (2 ^ x + 1) = (2 ^ x) ^ q + 1)
    (track : F * (∏ p ∈ T, (1 + p)) = 2 ^ k * (∏ p ∈ T, p))
    (budget : (∏ p ∈ T, (1 + 1 / (p : ℝ))) ≤ 2) :
    (∀ p ∈ T, 2 ^ x < p) ∧ (∏ p ∈ T, (1 + 1 / (p : ℝ))) =
        (1 + 1 / (2 : ℝ) ^ x) / (1 + 1 / ((2 : ℝ) ^ x) ^ q) := by
  classical
  let X : ℕ := 2 ^ x
  let w := x * (q - 1)
  let W : ℕ := 2 ^ w
  let P := ∏ p ∈ T, (1 + 1 / (p : ℝ))
  have xbig : 8 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) hx
  have ab : X ^ q = W * X := by
    have : q = (q - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    simp [X, W, w, pow_mul]
  have wbig : 2 ≤ W := by
    have : 1 ≤ w := by dsimp [w]; exact Nat.mul_pos (by omega) (by omega)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) this
  have bc : F * (X + 1) = W * X + 1 := by simpa only [← ab] using block
  have fw : F < W := by
    by_contra! bad
    have := Nat.mul_le_mul_right (X + 1) bad
    nlinarith
  have wf : W < 2 * F := by
    by_contra! bad
    have := Nat.mul_le_mul_right X bad
    nlinarith [Nat.mul_le_mul_left F (by omega : 1 ≤ X)]
  have ft : 0 < F := by omega
  have scale : (F : ℝ) * P = 2 ^ k := by
    have nz : (∏ p ∈ T, (p : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (ps p hp).ne_zero)
    have z : (F : ℝ) * (∏ p ∈ T, (1 + (p : ℝ))) = (2 : ℝ) ^ k * (∏ p ∈ T, (p : ℝ)) := by
      have eq := congrArg (Nat.castRingHom ℝ) track
      simpa using eq
    apply mul_right_cancel₀ nz
    dsimp [P]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    convert z using 2
    apply Finset.prod_congr rfl
    intro p hp
    have pn : (p : ℝ) ≠ 0 := by exact_mod_cast (ps p hp).ne_zero
    field_simp
    ring
  have p1 : 1 ≤ P := Finset.one_le_prod (fun p _ => by linarith [show 0 ≤ 1 / (p : ℝ) by positivity])
  have sk1 : F ≤ 2 ^ k := by
    exact_mod_cast (show (F : ℝ) ≤ (2 : ℝ) ^ k by nlinarith [show 0 ≤ (F : ℝ) by positivity])
  have sk2 : 2 ^ k ≤ 2 * F := by
    change P ≤ 2 at budget
    exact_mod_cast (show (2 : ℝ) ^ k ≤ 2 * F by nlinarith [mul_nonneg (show 0 ≤ (F : ℝ) by positivity) (sub_nonneg.mpr budget)])
  have kw : k = w := by
    rcases lt_trichotomy k w with h | h | h
    · have a : 2 ^ (k + 1) ≤ W := Nat.pow_le_pow_right (by decide) h
      rw [pow_succ] at a
      omega
    · exact h
    · have a := Nat.pow_le_pow_right (by decide : 0 < 2) (show w + 1 ≤ k by omega)
      rw [pow_succ] at a
      change W * 2 ≤ 2 ^ k at a
      omega
  have wb : (W : ℝ) > 0 := by exact_mod_cast (show 0 < W by omega)
  have xb : (X : ℝ) > 0 := by exact_mod_cast (show 0 < X by omega)
  have fb : (F : ℝ) > 0 := by exact_mod_cast ft
  have sr : (F : ℝ) * P = W := by simpa [W, kw] using scale
  have br : (F : ℝ) * ((X : ℝ) + 1) = (W : ℝ) * X + 1 := by exact_mod_cast bc
  have wr : (X : ℝ) ^ q = (W : ℝ) * X := by exact_mod_cast ab
  have key : P = (1 + 1 / (X : ℝ)) / (1 + 1 / (X : ℝ) ^ q) := by
    rw [wr]
    apply (eq_div_iff (by positivity)).mpr
    field_simp
    linear_combination ((X : ℝ) + 1) * sr - P * br
  have small : P < 1 + 1 / (X : ℝ) := by
    rw [key]
    apply div_lt_self (by positivity) (by linarith [show 0 < 1 / (X : ℝ) ^ q by positivity])
  refine ⟨?_, by simpa [X, P] using key⟩
  intro p hp
  have pn : 0 < (p : ℝ) := by exact_mod_cast (ps p hp).pos
  have term : 1 + 1 / (p : ℝ) ≤ P := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun r : ℕ => 1 + 1 / (r : ℝ))
      (Finset.singleton_subset_iff.mpr hp)
      (fun _ _ => by positivity) (fun r _ _ => by linarith [show 0 ≤ 1 / (r : ℝ) by positivity])
    simpa [P] using h
  have lt : 1 / (p : ℝ) < 1 / (X : ℝ) := by linarith
  exact_mod_cast (lt_of_not_ge (fun h => (not_lt_of_ge (one_div_le_one_div_of_le pn h)) lt) : (X : ℝ) < p)

lemma unconditional_valuation_le_core {s a c : ℕ} {S : Finset ℕ}
    (hs : s.Prime) (oa : Odd a) (oc : Odd c)
    (primes : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (bal : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    a.factorization s ≤ c := by
  classical
  by_cases hs2 : s = 2
  · subst hs2
    rw [Nat.factorization_eq_zero_of_not_dvd oa.not_two_dvd_nat]
    exact Nat.zero_le _
  by_contra! large
  have slo : 3 ≤ s := by have := hs.two_le; omega
  have os : Odd s := hs.odd_of_ne_two hs2
  have tower : s ^ (c + 1) ∣ a := (hs.pow_dvd_iff_le_factorization oa.pos.ne').mpr large
  let b := 2 ^ a * c
  let u := ∏ t ∈ b.primeFactors, (1 + t ^ b.factorization t)
  have seed : 2 ^ a + 1 ∣ u := numerator_factor oa.pos oc
  obtain ⟨j, _, F, k, T, sub, block, track⟩ :=
    get_pure_level os oa oc c.lt_two_pow_self tower seed primes bal
  let x := s ^ (j + 1)
  have ox : Odd x := os.pow
  have hx : 3 ≤ x := slo.trans (by simpa using Nat.pow_le_pow_right hs.pos (show 1 ≤ j + 1 by omega))
  have nz : b ≠ 0 := mul_ne_zero (by positivity) oc.pos.ne'
  have base : b ≤ u := calc
    b = ∏ t ∈ b.primeFactors, t ^ b.factorization t := (Nat.prod_factorization_pow_eq_self nz).symm
    _ ≤ u := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => by omega)
  have budget := ratio_budget (Nat.pos_of_ne_zero nz) base (fun z hz => (primes z hz).1) sub bal
  have tp (t : ℕ) (ht : t ∈ T) := primes t (sub ht)
  obtain ⟨minimum, ratio⟩ := packet_ratio x s F k T hx hs.two_le (fun t ht => (tp t ht).1)
    block track budget
  obtain ⟨leaves, leafsub, shape, mass⟩ := pure_leaf_estimate tp track
  exact pure_packet_impossible x s T leaves ox hx hs.two_le leafsub
    (fun t ht => ⟨(tp t ht).1, minimum t ht⟩) shape mass ratio

-- ============================================================================
-- Section 3. Graham Mersenne path/tail bound on (2^q+1)/3 and closure of c = 9
-- ============================================================================

lemma B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

lemma one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

lemma tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

lemma exists_child : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧ (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → g p ≤ c) := by
  refine ⟨fun p => Nat.minFac ((p + 1) / 2 ^ (p + 1).factorization 2), fun p => ?_⟩
  beta_reduce
  have hN : p + 1 ≠ 0 := by omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hodvd : (p + 1) / 2 ^ (p + 1).factorization 2 ∣ p + 1 := Dvd.intro_left _ hmul
  refine ⟨(Nat.minFac_dvd _).trans hodvd, ?_, ?_, ?_⟩
  · intro h
    have h1 : (p + 1) / 2 ^ (p + 1).factorization 2 = 1 := Nat.minFac_eq_one_iff.mp h
    exact ⟨(p + 1).factorization 2, by rw [h1, mul_one] at hmul; exact hmul.symm⟩
  · intro h
    have ho1 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 := fun h' => h (Nat.minFac_eq_one_iff.mpr h')
    refine ⟨Nat.minFac_prime ho1, fun h2 => ?_⟩
    have hd := Nat.minFac_dvd ((p + 1) / 2 ^ (p + 1).factorization 2)
    rw [h2] at hd
    exact Nat.not_dvd_ordCompl Nat.prime_two hN hd
  · intro c hc hc2 hcd
    apply Nat.minFac_le_of_dvd hc.two_le
    have h1 : c ∣ 2 ^ (p + 1).factorization 2 * ((p + 1) / 2 ^ (p + 1).factorization 2) := by
      rw [hmul]; exact hcd
    exact (Nat.Coprime.dvd_mul_left
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hc Nat.prime_two).mpr hc2))).mp h1

lemma mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

lemma two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

lemma ratio_budget_rat {b u : ℕ} {S T : Finset ℕ} (bnz : 0 < b)
    (bu : b ≤ u) (pr : ∀ p ∈ S, p.Prime) (sub : T ⊆ S)
    (eq : u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p)) :
    (∏ p ∈ T, (1 + 1 / (p : ℚ))) ≤ 2 := by
  have subset := Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => 1 + 1 / (p : ℚ)) sub
    (fun _ _ => by positivity) (fun p _ _ => by linarith [show 0 ≤ 1 / (p : ℚ) by positivity])
  apply subset.trans
  have den0 : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast (pr p hp).pos)
  have eqq := congrArg (fun n : ℕ => (n : ℚ)) eq
  push_cast at eqq
  have mono : (b : ℚ) ≤ u := by exact_mod_cast bu
  have upos : (0 : ℚ) < u := by exact_mod_cast bnz.trans_le bu
  have prod : (∏ p ∈ S, (1 + 1 / (p : ℚ))) =
      (∏ p ∈ S, (1 + (p : ℚ))) / ∏ p ∈ S, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have non : (p : ℚ) ≠ 0 := by exact_mod_cast (pr p hp).ne_zero
    field_simp
    ring
  rw [prod]
  apply (div_le_iff₀ den0).mpr
  apply le_of_mul_le_mul_left (a := (u : ℚ)) _ upos
  rw [eqq]
  nlinarith [mul_nonneg (sub_nonneg.mpr mono) den0.le]

lemma wagstaff_pure_packet_impossible {q B₁ k : ℕ} {T : Finset ℕ}
    (hq5 : 5 ≤ q) (ps : ∀ p ∈ T, p.Prime ∧ 3 ≤ p) (hno3 : 3 ∉ T)
    (hB₁ : 3 * B₁ = 2 ^ q + 1)
    (track : B₁ * (∏ p ∈ T, (1 + p)) = 2 ^ k * (∏ p ∈ T, p))
    (budget : (∏ p ∈ T, (1 + 1 / (p : ℚ))) ≤ 2) : False := by
  classical
  let P : ℚ := ∏ p ∈ T, (1 + 1 / (p : ℚ))
  have track3 : (2 ^ q + 1) * (∏ p ∈ T, (1 + p)) = 3 * 2 ^ k * (∏ p ∈ T, p) := by
    calc (2 ^ q + 1) * (∏ p ∈ T, (1 + p))
        = 3 * (B₁ * (∏ p ∈ T, (1 + p))) := by rw [← mul_assoc, hB₁]
      _ = 3 * (2 ^ k * (∏ p ∈ T, p)) := by rw [track]
      _ = 3 * 2 ^ k * (∏ p ∈ T, p) := by ring
  have scale : ((2 ^ q + 1 : ℕ) : ℚ) * P = 3 * (2 : ℚ) ^ k := by
    have nz : (∏ p ∈ T, (p : ℚ)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (ps p hp).1.ne_zero)
    have z : ((2 ^ q + 1 : ℕ) : ℚ) * (∏ p ∈ T, (1 + (p : ℚ))) =
        3 * (2 : ℚ) ^ k * (∏ p ∈ T, (p : ℚ)) := by
      have eq := congrArg (Nat.castRingHom ℚ) track3
      simpa [mul_assoc] using eq
    apply mul_right_cancel₀ nz
    dsimp [P]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    convert z using 2
    apply Finset.prod_congr rfl
    intro p hp
    have pn : (p : ℚ) ≠ 0 := by exact_mod_cast (ps p hp).1.ne_zero
    field_simp
    ring
  have p1 : 1 ≤ P := Finset.one_le_prod (fun p _ => by linarith [show 0 ≤ 1 / (p : ℚ) by positivity])
  have hlo_nat : 2 ^ q + 1 ≤ 3 * 2 ^ k := by
    exact_mod_cast (show ((2 ^ q + 1 : ℕ) : ℚ) ≤ 3 * (2 : ℚ) ^ k by
      nlinarith [show (0 : ℚ) ≤ ((2 ^ q + 1 : ℕ) : ℚ) by positivity])
  have hhi_nat : 3 * 2 ^ k ≤ 2 * (2 ^ q + 1) := by
    change P ≤ 2 at budget
    exact_mod_cast (show 3 * (2 : ℚ) ^ k ≤ 2 * ((2 ^ q + 1 : ℕ) : ℚ) by
      nlinarith [show (0 : ℚ) ≤ ((2 ^ q + 1 : ℕ) : ℚ) by positivity])
  have hkq : k = q - 1 := by
    rcases lt_trichotomy k (q - 1) with hlt | heq | hgt
    · have hpow : 2 ^ (k + 2) ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_add] at hpow
      norm_num at hpow
      omega
    · exact heq
    · have hpow : 2 ^ q ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have h32 : 2 ^ 5 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq5
      norm_num at h32
      omega
  have hP_ge : (16 / 11 : ℚ) ≤ P := by
    have hpow4 : 2 ^ 4 ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow4
    have hsplit : 2 ^ q = 2 * 2 ^ (q - 1) := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
      ring
    have hineq_nat : 16 * (2 ^ q + 1) ≤ 33 * 2 ^ (q - 1) := by omega
    have hineq_rat : (16 : ℚ) * ((2 ^ q + 1 : ℕ) : ℚ) ≤ 11 * (3 * (2 : ℚ) ^ k) := by
      rw [hkq]
      have hcast : ((16 * (2 ^ q + 1) : ℕ) : ℚ) ≤ ((33 * 2 ^ (q - 1) : ℕ) : ℚ) := by
        exact_mod_cast hineq_nat
      push_cast at hcast ⊢
      linarith
    rw [← scale] at hineq_rat
    have hpos : (0 : ℚ) < ((2 ^ q + 1 : ℕ) : ℚ) := by positivity
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 11)]
    nlinarith
  obtain ⟨g, hg⟩ := exists_child
  let β : ℕ → ℚ := fun p => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hg_lt : ∀ p ∈ T, g p ∈ T → g p < p := by
    intro p hp hgp
    have hp_pr := (ps p hp).1
    have hp3 := (ps p hp).2
    have hgp_pr := (ps (g p) hgp).1
    have hgp3 := (ps (g p) hgp).2
    have h2le := two_mul_le hgp_pr (by omega) hp_pr (by omega) (hg p).1
    omega
  have hg_inj : ∀ p ∈ T, ∀ p' ∈ T, g p ∈ T → g p = g p' → p = p' := by
    intro p hp p' hp' hgp heq
    by_contra hne
    let r := g p
    have hrT : r ∈ T := hgp
    have hr_pr := (ps r hrT).1
    have hr3 := (ps r hrT).2
    have hr_p : r ∣ 1 + p := by simpa [add_comm] using (hg p).1
    have hr_p' : r ∣ 1 + p' := by
      have := (hg p').1
      rw [← heq] at this
      simpa [add_comm] using this
    have hpair_sub : ({p, p'} : Finset ℕ) ⊆ T := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair_dvd : (1 + p) * (1 + p') ∣ ∏ x ∈ T, (1 + x) := by
      rw [← Finset.prod_pair hne]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hpair_sub
    have hrr : r * r ∣ 2 ^ k * ∏ x ∈ T, x :=
      track ▸ dvd_mul_of_dvd_right ((Nat.mul_dvd_mul hr_p hr_p').trans hpair_dvd) B₁
    have hcop : Nat.Coprime (r * r) (2 ^ k) := by
      have hc1 : Nat.Coprime r 2 := (Nat.coprime_primes hr_pr Nat.prime_two).mpr (by omega)
      exact (hc1.mul_left hc1).pow_right k
    have hrr_prod : r * r ∣ ∏ x ∈ T, x := hcop.dvd_of_dvd_mul_left hrr
    rw [← Finset.mul_prod_erase T (fun x : ℕ => x) hrT] at hrr_prod
    have hr_er : r ∣ ∏ x ∈ T.erase r, x := Nat.dvd_of_mul_dvd_mul_left hr_pr.pos hrr_prod
    have hmem := mem_of_prime_dvd_prod (fun x hx => (ps x (Finset.mem_of_mem_erase hx)).1) hr_pr hr_er
    simp at hmem
  have hpath := path_bound g β T.card T rfl
    (fun p hp => by have := (ps p hp).2; omega)
    hg_lt hg_inj
    (fun p hp => one_add_le_B (ps p hp).1.two_le)
    (fun p hp hgp => B_step (ps (g p) hgp).1.two_le
      (two_mul_le (ps (g p) hgp).1 (by have := (ps (g p) hgp).2; omega)
        (ps p hp).1 (by have := (ps p hp).2; omega) (hg p).1))
  let R := T.filter (fun x => g x ∉ T)
  change P ≤ ∏ x ∈ R, β x at hpath
  have hR_mers : ∀ x ∈ R, ∃ j, x + 1 = 2 ^ j := by
    intro x hx
    obtain ⟨hxT, hgxT⟩ := Finset.mem_filter.mp hx
    by_cases h1 : g x = 1
    · exact (hg x).2.1 h1
    · exfalso
      obtain ⟨hgx_pr, hgx2⟩ := (hg x).2.2.1 h1
      have hgx_dvd : g x ∣ 1 + x := by simpa [add_comm] using (hg x).1
      have hgx_rhs : g x ∣ 2 ^ k * ∏ t ∈ T, t :=
        track ▸ dvd_mul_of_dvd_right (hgx_dvd.trans (Finset.dvd_prod_of_mem (fun t : ℕ => 1 + t) hxT)) B₁
      have hnot2 : ¬ g x ∣ 2 ^ k := fun hd =>
        hgx2 ((Nat.prime_dvd_prime_iff_eq hgx_pr Nat.prime_two).mp (hgx_pr.dvd_of_dvd_pow hd))
      have hgx_prod : g x ∣ ∏ t ∈ T, t := (hgx_pr.dvd_mul.mp hgx_rhs).resolve_left hnot2
      exact hgxT (mem_of_prime_dvd_prod (fun t ht => (ps t ht).1) hgx_pr hgx_prod)
  let R_small := R.filter (fun x => x < 8191)
  let R_big := R.filter (fun x => ¬ x < 8191)
  have hsplit_R : (∏ x ∈ R_small, β x) * (∏ x ∈ R_big, β x) = ∏ x ∈ R, β x :=
    Finset.prod_filter_mul_prod_filter_not R (fun x => x < 8191) β
  have hsmall_sub : R_small ⊆ ({7, 31, 127} : Finset ℕ) := by
    intro x hx
    obtain ⟨hxR, hxlt⟩ := Finset.mem_filter.mp hx
    have hxT : x ∈ T := (Finset.mem_filter.mp hxR).1
    obtain ⟨jx, hjx⟩ := hR_mers x hxR
    rcases mersenne_small (ps x hxT).1 hjx hxlt with rfl | rfl | rfl | rfl
    · exact absurd hxT hno3
    · simp
    · simp
    · simp
  have hsmall_bound : ∏ x ∈ R_small, β x ≤ 4096 / 2835 := by
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsmall_sub
      (fun x hx => by
        have hx' := hsmall_sub hx
        simp only [mem_insert, mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl <;> norm_num [β])
      (fun x hx _ => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num [β])
    have heval : ∏ x ∈ ({7, 31, 127} : Finset ℕ), β x = (4096 / 2835 : ℚ) := by
      norm_num [β]
    linarith
  have hbig_bound : ∏ x ∈ R_big, β x ≤ 2048 / 2047 := by
    have ht := tail_bound R_big.card R_big 8191 rfl (by norm_num)
      (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
      (fun x hx y hy hxy => by
        obtain ⟨jx, hjx⟩ := hR_mers x (Finset.mem_filter.mp hx).1
        obtain ⟨jy, hjy⟩ := hR_mers y (Finset.mem_filter.mp hy).1
        have hjlt : jx < jy := by
          by_contra hge
          have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show jy ≤ jx by omega)
          omega
        have hpow : 2 ^ (jx + 1) ≤ 2 ^ jy := Nat.pow_le_pow_right (by decide) hjlt
        rw [pow_succ] at hpow
        omega)
    have heval : (((8191 : ℕ) : ℚ) + 1) / (((8191 : ℕ) : ℚ) - 3) = 2048 / 2047 := by norm_num
    exact ht.trans_eq heval
  have hbig_nonneg : 0 ≤ ∏ x ∈ R_big, β x :=
    Finset.prod_nonneg (fun x hx => by
      have hxT := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have : (3 : ℚ) ≤ x := by exact_mod_cast (ps x hxT).2
      exact div_nonneg (by linarith) (by linarith))
  have hprod_bound : ∏ x ∈ R, β x ≤ (4096 / 2835) * (2048 / 2047) := by
    rw [← hsplit_R]
    calc (∏ x ∈ R_small, β x) * (∏ x ∈ R_big, β x)
        ≤ (4096 / 2835) * (∏ x ∈ R_big, β x) := mul_le_mul_of_nonneg_right hsmall_bound hbig_nonneg
      _ ≤ (4096 / 2835) * (2048 / 2047) := mul_le_mul_of_nonneg_left hbig_bound (by norm_num)
  linarith

lemma three_dvd_core_ge_27 {a c p r q : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (oa : Odd a) (oc : Odd c) (h3c : 3 ∣ c)
    (hsub : S ⊆ Finset.Icc 3 (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)))
    (hS : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2 ^ a * c)
    (bal : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) * (∏ t ∈ S, (1 + t)) =
      (2 * (2 ^ a * c)) * (∏ t ∈ S, t))
    (hp : p ∈ S) (hr : r ∈ S) (hpr : p * r ∣ 2 ^ a + 1)
    (hdlt : orderOf (-2 : ZMod p) < orderOf (-2 : ZMod r))
    (hq : q ∈ (orderOf (-2 : ZMod p)).primeFactors) (hq5 : 5 ≤ q) :
    27 ≤ c := by
  classical
  let b := 2 ^ a * c
  let u := ∏ t ∈ b.primeFactors, (1 + t ^ b.factorization t)
  have primes : ∀ z ∈ S, z.Prime ∧ 3 ≤ z :=
    fun z hz => ⟨(hS z hz).1, (Finset.mem_Icc.mp (hsub hz)).1⟩
  have hno3S : 3 ∉ S := fun h3S => (hS 3 h3S).2 (dvd_mul_of_dvd_right h3c _)
  let d := orderOf (-2 : ZMod p)
  let e := orderOf (-2 : ZMod r)
  obtain ⟨da, od, _, _⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.odd_index
    oa (primes p hp).1 (by have := (primes p hp).2; omega) ((dvd_mul_right p r).trans hpr)
  obtain ⟨ea, _, _, _⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.odd_index
    oa (primes r hr).1 (by have := (primes r hr).2; omega) ((dvd_mul_left r p).trans hpr)
  change d ∣ a at da
  change e ∣ a at ea
  change Odd d at od
  change d < e at hdlt
  obtain ⟨k, hak⟩ := da
  have ele : e ≤ a := Nat.le_of_dvd oa.pos ea
  have hk_gt1 : 1 < k := by
    by_contra hle
    have hk1 : k ≤ 1 := by omega
    have := Nat.mul_le_mul_left d hk1
    omega
  obtain ⟨r₁, hr₁, hr₁k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have ok : Odd k := Nat.Odd.of_mul_right (hak ▸ oa)
  have or₁ : Odd r₁ := Odd.of_dvd_nat ok hr₁k
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
  have oq : Odd q := Odd.of_dvd_nat od hqd
  obtain ⟨d', hd'⟩ := hqd
  obtain ⟨k', hk'⟩ := hr₁k
  have hqra : q * r₁ ∣ a := ⟨d' * k', by rw [hak, hd', hk']; ring⟩
  have h3q : 3 ∣ 2 ^ q + 1 := by
    have := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree oq
    omega
  let B₁ := (2 ^ q + 1) / 3
  have hB₁ : 3 * B₁ = 2 ^ q + 1 := Nat.mul_div_cancel' h3q
  have hdiv_qr : 2 ^ q + 1 ∣ 2 ^ (q * r₁) + 1 := inherited_seed (oq.mul or₁) ⟨r₁, rfl⟩
  let B₂ := (2 ^ (q * r₁) + 1) / (2 ^ q + 1)
  have hB₂_mul : B₂ * (2 ^ q + 1) = 2 ^ (q * r₁) + 1 := Nat.div_mul_cancel hdiv_qr
  have hB₂ : B₂ * (2 ^ q + 1) = (2 ^ q) ^ r₁ + 1 := by rw [← pow_mul]; exact hB₂_mul
  have hdiv_u : 2 ^ (q * r₁) + 1 ∣ u := (inherited_seed oa hqra).trans (numerator_factor (by omega) oc)
  let B₃ := u / (2 ^ (q * r₁) + 1)
  have hB₃ : (2 ^ (q * r₁) + 1) * B₃ = u := Nat.mul_div_cancel' hdiv_u
  let B : ℕ → ℕ := fun i => if i = 0 then 3 else if i = 1 then B₁ else if i = 2 then B₂ else B₃
  have prodB : (∏ i ∈ range 4, B i) = u := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    dsimp [B]
    calc 3 * B₁ * B₂ * B₃ = B₂ * (3 * B₁) * B₃ := by ring
      _ = u := by rw [hB₁, hB₂_mul, hB₃]
  have eqB : (∏ i ∈ range 4, B i) * (∏ t ∈ S, (1 + t)) = (2 ^ (a + 1) * c) * (∏ t ∈ S, t) := by
    rw [prodB, bal, pow_succ]; ring
  obtain ⟨M, T, prodM, hT⟩ := distribute_packets (range 4) S B (2 ^ (a + 1) * c) primes eqB
  have hM_nz : ∀ i ∈ range 4, M i ≠ 0 := Finset.prod_ne_zero_iff.mp
    (prodM ▸ mul_ne_zero (by positivity) oc.pos.ne')
  have hodd_prod : ordCompl[2] (M 0) * ordCompl[2] (M 1) * ordCompl[2] (M 2) * ordCompl[2] (M 3) = c := by
    have h := congrArg (fun m : ℕ => ordCompl[2] m) prodM
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
      Nat.ordCompl_mul, Nat.ordCompl_mul, Nat.ordCompl_mul,
      Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two oc.not_two_dvd_nat] at h
    exact h
  have hge3_of_not_pow : ∀ i ∈ range 4, (∀ k : ℕ, M i ≠ 2 ^ k) → 3 ≤ ordCompl[2] (M i) := by
    intro i hi hnot
    have hpos : 0 < ordCompl[2] (M i) := Nat.ordCompl_pos 2 (hM_nz i hi)
    have hne2 : ordCompl[2] (M i) ≠ 2 := by
      intro h2
      have hd2 : 2 ∣ ordCompl[2] (M i) := by rw [h2]
      exact Nat.not_dvd_ordCompl Nat.prime_two (hM_nz i hi) hd2
    have hne1 : ordCompl[2] (M i) ≠ 1 := by
      intro h1
      have fac := Nat.ordProj_mul_ordCompl_eq_self (M i) 2
      rw [h1, mul_one] at fac
      exact hnot ((M i).factorization 2) fac.symm
    omega
  have nz_b : b ≠ 0 := mul_ne_zero (by positivity) oc.pos.ne'
  have base : b ≤ u := calc
    b = ∏ t ∈ b.primeFactors, t ^ b.factorization t := (Nat.prod_factorization_pow_eq_self nz_b).symm
    _ ≤ u := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => by omega)
  have h0_ge3 : 3 ≤ ordCompl[2] (M 0) := by
    apply hge3_of_not_pow 0 (by simp)
    intro k₀ hk₀
    obtain ⟨sub₀, track₀⟩ := hT 0 (by simp)
    simp only [B, ↓reduceIte, hk₀] at track₀
    have h3_rhs : 3 ∣ 2 ^ k₀ * ∏ t ∈ T 0, t := track₀ ▸ dvd_mul_right 3 _
    have hnot2 : ¬ 3 ∣ 2 ^ k₀ := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp (Nat.prime_three.dvd_of_dvd_pow hd)
      omega
    have h3_prod : 3 ∣ ∏ t ∈ T 0, t := (Nat.prime_three.dvd_mul.mp h3_rhs).resolve_left hnot2
    have h3T0 : 3 ∈ T 0 := mem_of_prime_dvd_prod (fun t ht => (primes t (sub₀ ht)).1) Nat.prime_three h3_prod
    exact hno3S (sub₀ h3T0)
  have h1_ge3 : 3 ≤ ordCompl[2] (M 1) := by
    apply hge3_of_not_pow 1 (by simp)
    intro k₁ hk₁
    obtain ⟨sub₁, track₁⟩ := hT 1 (by simp)
    have hB1_eq : B 1 = B₁ := by simp [B]
    rw [hB1_eq, hk₁] at track₁
    have bud₁ := ratio_budget_rat (Nat.pos_of_ne_zero nz_b) base (fun z hz => (primes z hz).1) sub₁ bal
    exact wagstaff_pure_packet_impossible hq5 (fun t ht => primes t (sub₁ ht))
      (fun h3T1 => hno3S (sub₁ h3T1)) hB₁ track₁ bud₁
  have h2_ge3 : 3 ≤ ordCompl[2] (M 2) := by
    apply hge3_of_not_pow 2 (by simp)
    intro k₂ hk₂
    obtain ⟨sub₂, track₂⟩ := hT 2 (by simp)
    have hB2_eq : B 2 = B₂ := by simp [B]
    rw [hB2_eq, hk₂] at track₂
    have bud₂ := ratio_budget (Nat.pos_of_ne_zero nz_b) base (fun z hz => (primes z hz).1) sub₂ bal
    have tp₂ (t : ℕ) (ht : t ∈ T 2) := primes t (sub₂ ht)
    obtain ⟨minimum, ratio⟩ := packet_ratio q r₁ B₂ k₂ (T 2) (by omega) hr₁.two_le
      (fun t ht => (tp₂ t ht).1) hB₂ track₂ bud₂
    obtain ⟨leaves, leafsub, shape, mass⟩ := pure_leaf_estimate tp₂ track₂
    exact pure_packet_impossible q r₁ (T 2) leaves oq (by omega) hr₁.two_le leafsub
      (fun t ht => ⟨(tp₂ t ht).1, minimum t ht⟩) shape mass ratio
  have h3_ge1 : 1 ≤ ordCompl[2] (M 3) := Nat.ordCompl_pos 2 (hM_nz 3 (by simp))
  have h27 : 3 * 3 * 3 * 1 ≤ ordCompl[2] (M 0) * ordCompl[2] (M 1) * ordCompl[2] (M 2) * ordCompl[2] (M 3) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0_ge3 h1_ge3) h2_ge3) h3_ge1
  omega

-- ============================================================================
-- Section 4. Cores coprime to 3: 3-adic ledger and residue elimination
-- ============================================================================

lemma not_nine_dvd {c : ℕ} {S : Finset ℕ} (hS : ∀ t ∈ S, t.Prime) (h3 : 3 ∈ S)
    (h3c : ¬ 3 ∣ c) : ¬ 9 ∣ c * ∏ t ∈ S, t := by
  intro h9
  rw [← Finset.mul_prod_erase S (fun t : ℕ => t) h3] at h9
  have h3' : ¬ 3 ∣ ∏ t ∈ S.erase 3, t := by
    intro hd
    have hm := mem_of_prime_dvd_prod (fun t ht => hS t (Finset.mem_of_mem_erase ht)) Nat.prime_three hd
    simp at hm
  have : 3 ∣ c * ∏ t ∈ S.erase 3, t := by
    have e : c * (3 * ∏ t ∈ S.erase 3, t) = 3 * (c * ∏ t ∈ S.erase 3, t) := by ring
    rw [e] at h9
    exact Nat.dvd_of_mul_dvd_mul_left (show 0 < 3 by norm_num) (show 3 * 3 ∣ 3 * (c * ∏ t ∈ S.erase 3, t) from h9)
  rcases (Nat.prime_three.dvd_mul).mp this with h | h
  · exact h3c h
  · exact h3' h

lemma three_simple {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hodd : Odd a) (hc : Odd c)
    (hS : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ t ∈ S, (1 + t)) =
      2 * (2 ^ a * c) * (∏ t ∈ S, t))
    (h3 : 3 ∈ S) : (∀ t ∈ S, t ≠ 3 → t % 3 = 1) ∧ ¬ 3 ∣ a := by
  have key := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hP : ∀ t ∈ S, t.Prime := fun t ht => (hS t ht).1
  have h3c : ¬ 3 ∣ c := fun h => (hS 3 h3).2 (dvd_mul_of_dvd_right h _)
  have hnine := not_nine_dvd hP h3 h3c
  have hseed : 3 ∣ 2 ^ a + 1 := by
    have := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree hodd
    omega
  have hsplit : 2 ^ a + 1 ∣ c * ∏ t ∈ S, t := (dvd_mul_right _ _).trans key
  refine ⟨fun t ht hne => ?_, fun h3a => ?_⟩
  · by_contra hres
    have tp := hP t ht
    have t2 : t % 3 = 2 := by
      have h0 : t % 3 ≠ 0 := fun h0 => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three tp).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    have h3t : 3 ∣ ordCompl[2] (1 + t) := by
      have : 3 ∣ 1 + t := by omega
      exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 3 2))
        (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact this)
    have hprodt : ordCompl[2] (1 + t) ∣ ∏ q ∈ S, ordCompl[2] (1 + q) :=
      Finset.dvd_prod_of_mem (fun q => ordCompl[2] (1 + q)) ht
    apply hnine
    exact (Nat.mul_dvd_mul hseed (h3t.trans hprodt)).trans key
  · obtain ⟨k, rfl⟩ := h3a
    have hk : Odd k := Nat.Odd.of_mul_right hodd
    have h9 : 9 ∣ 2 ^ (3 * k) + 1 := by
      have e : 2 ^ (3 * k) + 1 = (2 ^ k) ^ 3 + 1 := by rw [mul_comm 3 k, pow_mul]
      have hx := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree hk
      rw [e]
      obtain ⟨y, hy⟩ : ∃ y, 2 ^ k = 3 * y + 2 := ⟨2 ^ k / 3, by omega⟩
      rw [hy]
      exact ⟨3 * y ^ 3 + 6 * y ^ 2 + 4 * y + 1, by ring⟩
    exact hnine (h9.trans hsplit)

lemma exists_prime_two_mod_three (n : ℕ) (hn : n % 3 = 2) :
    ∃ s, s.Prime ∧ s ∣ n ∧ s % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases h : p % 3 = 2
    · exact ⟨p, hp, hpn, h⟩
    · obtain ⟨k, rfl⟩ := hpn
      have hp3 : p % 3 = 1 := by
        have h0 : p % 3 ≠ 0 := by
          intro h0
          have : 3 ∣ p * k := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) k
          omega
        omega
      have hk : k % 3 = 2 := by
        rw [Nat.mul_mod, hp3, one_mul, Nat.mod_mod] at hn
        exact hn
      have hk0 : k ≠ 0 := by rintro rfl; simp at hn
      have hlt : k < p * k := by
        have := hp.two_le
        nlinarith [Nat.pos_of_ne_zero hk0]
      obtain ⟨s, hs, hsk, hs3⟩ := ih k hlt hk
      exact ⟨s, hs, dvd_mul_of_dvd_right hsk p, hs3⟩

lemma two_mod_three_le_core {a c q : ℕ} {S : Finset ℕ} (ha : 0 < a) (hodd : Odd a) (hc : Odd c)
    (hS : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ t ∈ S, (1 + t)) =
      2 * (2 ^ a * c) * (∏ t ∈ S, t))
    (h3 : 3 ∈ S) (hq : q.Prime) (hq3 : q % 3 = 2) (hqa : q ∣ a) : q ≤ c := by
  obtain ⟨hone, -⟩ := three_simple ha hodd hc hS hbal h3
  have key := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hsplit : 2 ^ a + 1 ∣ c * ∏ t ∈ S, t := (dvd_mul_right _ _).trans key
  obtain ⟨k, rfl⟩ := hqa
  obtain ⟨hqo, hk⟩ := Nat.odd_mul.mp hodd
  have hx : 2 ^ k % 3 = 2 := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree hk
  obtain ⟨Q, hQ, hQ3⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.oddPowerPlusOneFactor hx hqo
  rw [hq3] at hQ3
  obtain ⟨s, hs, hsQ, hs3⟩ := exists_prime_two_mod_three Q hQ3
  have hpow : (2 ^ k) ^ q = 2 ^ (q * k) := by rw [← pow_mul, mul_comm]
  have hsA : s ∣ 2 ^ (q * k) + 1 := by rw [← hpow, hQ]; exact dvd_mul_of_dvd_right hsQ _
  have hs2 : s ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ (q * k) := dvd_pow_self 2 (by omega)
    omega
  have hsc : s ∣ c := by
    rcases hs.dvd_mul.mp (hsA.trans hsplit) with h | h
    · exact h
    · have hmem := mem_of_prime_dvd_prod (fun t ht => (hS t ht).1) hs h
      have := hone s hmem (by omega)
      omega
  have hsle : s ≤ c := Nat.le_of_dvd hc.pos hsc
  suffices q ≤ s by omega
  have : Fact s.Prime := ⟨hs⟩
  have hso : Odd s := hs.odd_of_ne_two hs2
  have hsx : ¬ s ∣ 2 ^ k := fun h => hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow h))
  by_cases hdx : s ∣ 2 ^ k + 1
  · have lte := padicValNat.pow_add_pow (x := 2 ^ k) (y := 1) hso (by simpa using hdx) hsx hqo
    rw [one_pow, hQ, padicValNat.mul (by positivity) (by rintro rfl; simp at hQ3)] at lte
    have h1 : 1 ≤ padicValNat s Q := one_le_padicValNat_of_dvd (by rintro rfl; simp at hQ3) hsQ
    have h2 : 1 ≤ padicValNat s q := by omega
    have hsq : s ∣ q := dvd_of_one_le_padicValNat h2
    exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hs hq).mp hsq).symm
  · have hz : ((2 : ZMod s) ^ k) ^ q + 1 = 0 := by
      have := (ZMod.natCast_eq_zero_iff ((2 ^ k) ^ q + 1) s).mpr (by rw [hpow]; exact hsA)
      push_cast at this
      exact this
    have hy : (-(2 : ZMod s) ^ k) ^ q = 1 := by
      rw [hqo.neg_pow]
      linear_combination -hz
    have hord := orderOf_dvd_of_pow_eq_one hy
    rcases (Nat.dvd_prime hq).mp hord with h1 | hqq
    · exfalso
      rw [orderOf_eq_one_iff] at h1
      apply hdx
      apply (ZMod.natCast_eq_zero_iff (2 ^ k + 1) s).mp
      push_cast
      linear_combination -h1
    · have hne : (-(2 : ZMod s) ^ k) ≠ 0 := by
        intro h0
        rw [h0, zero_pow hq.ne_zero] at hy
        exact zero_ne_one hy
      have hdvd := ZMod.orderOf_dvd_card_sub_one hne
      rw [hqq] at hdvd
      have := Nat.le_of_dvd (by have := hs.two_le; omega) hdvd
      omega

lemma seed_mod_eight {a s : ℕ} (ha : Odd a) (hs : s.Prime) (hd : s ∣ 2 ^ a + 1) :
    s % 8 = 1 ∨ s % 8 = 3 := by
  obtain ⟨k, hk⟩ := ha
  have hne : s ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have : Fact s.Prime := ⟨hs⟩
  have hz : (2 : ZMod s) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2 ^ a + 1) s).2 hd
  apply (ZMod.exists_sq_eq_neg_two_iff hne).mp
  refine ⟨(2 : ZMod s) ^ (k + 1), ?_⟩
  rw [← pow_add, show k + 1 + (k + 1) = a + 1 by omega, pow_succ]
  linear_combination -2 * hz

lemma exists_prime_three_mod_eight (n : ℕ) (hn : n % 8 = 3)
    (hall : ∀ p, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 3) :
    ∃ s, s.Prime ∧ s ∣ n ∧ s % 8 = 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    rcases hall p hp hpn with h1 | h3
    · obtain ⟨k, rfl⟩ := hpn
      have hk : k % 8 = 3 := by
        rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod] at hn
        exact hn
      have hk0 : k ≠ 0 := by rintro rfl; simp at hn
      have hlt : k < p * k := by
        have := hp.two_le
        nlinarith [Nat.pos_of_ne_zero hk0]
      obtain ⟨s, hs, hsk, hs3⟩ := ih k hlt hk (fun r hr hrk => hall r hr (dvd_mul_of_dvd_right hrk p))
      exact ⟨s, hs, dvd_mul_of_dvd_right hsk p, hs3⟩
    · exact ⟨p, hp, hpn, h3⟩

lemma not_nine_dvd_pow_add_one {q : ℕ} (hq : ¬ 3 ∣ q) : ¬ 9 ∣ 2 ^ q + 1 := by
  intro h
  have e : 2 ^ q = 64 ^ (q / 6) * 2 ^ (q % 6) := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have hm : (2 ^ q + 1) % 9 = (2 ^ (q % 6) + 1) % 9 := by
    rw [e, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hr : q % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h3 : q % 6 ≠ 0 ∧ q % 6 ≠ 3 := by omega
  interval_cases hq6 : q % 6 <;> simp_all <;> omega

lemma one_mod_three_le_core {a c q : ℕ} {S : Finset ℕ} (ha : 0 < a) (hodd : Odd a) (hc : Odd c)
    (hc1 : ∀ t ∈ c.primeFactors, t % 3 = 1)
    (hS : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ t ∈ S, (1 + t)) =
      2 * (2 ^ a * c) * (∏ t ∈ S, t))
    (h3 : 3 ∈ S) (hq : q.Prime) (hq3 : q % 3 = 1) (hqa : q ∣ a) : q ≤ c := by
  obtain ⟨hone, -⟩ := three_simple ha hodd hc hS hbal h3
  have key := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hsplit : 2 ^ a + 1 ∣ c * ∏ t ∈ S, t := (dvd_mul_right _ _).trans key
  have hP : ∀ t ∈ S, t.Prime := fun t ht => (hS t ht).1
  have hq2 : q ≠ 2 := by rintro rfl; norm_num at hq3
  have hqo : Odd q := hq.odd_of_ne_two hq2
  have hq3' : ¬ 3 ∣ q := by omega
  have hqge : 3 ≤ q := by have := hq.two_le; omega
  obtain ⟨k, rfl⟩ := hqa
  obtain ⟨-, hk⟩ := Nat.odd_mul.mp hodd
  have hdivq : 2 ^ q + 1 ∣ 2 ^ (q * k) + 1 := by
    have := hk.nat_add_dvd_pow_add_pow (2 ^ q) 1
    simpa [← pow_mul] using this
  have h3q : 3 ∣ 2 ^ q + 1 := by
    have := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree hqo
    omega
  obtain ⟨W, hW⟩ := h3q
  have h8 : (2 ^ q + 1) % 8 = 1 := by
    have h83 : 2 ^ 3 ∣ 2 ^ q := pow_dvd_pow 2 hqge
    norm_num at h83
    omega
  have hW8 : W % 8 = 3 := by omega
  have hWall : ∀ p, p.Prime → p ∣ W → p % 8 = 1 ∨ p % 8 = 3 := fun p hp hpW =>
    seed_mod_eight hodd hp ((dvd_mul_of_dvd_right hpW 3).trans (hW ▸ hdivq))
  obtain ⟨s, hs, hsW, hs8⟩ := exists_prime_three_mod_eight W hW8 hWall
  have hsq : s ∣ 2 ^ q + 1 := hW ▸ dvd_mul_of_dvd_right hsW 3
  have hsA : s ∣ 2 ^ (q * k) + 1 := hsq.trans hdivq
  have hs3 : s ≠ 3 := by
    rintro rfl
    exact not_nine_dvd_pow_add_one hq3' (hW ▸ Nat.mul_dvd_mul_left 3 hsW)
  have hqs : q < s := by
    have : Fact s.Prime := ⟨hs⟩
    have hz : (2 : ZMod s) ^ q + 1 = 0 := by simpa using (ZMod.natCast_eq_zero_iff (2 ^ q + 1) s).2 hsq
    have hy : (-2 : ZMod s) ^ q = 1 := by rw [hqo.neg_pow]; linear_combination -hz
    rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hy) with h1 | hqq
    · exfalso
      rw [orderOf_eq_one_iff] at h1
      have h3s : ((3 : ℕ) : ZMod s) = 0 := by push_cast; linear_combination -h1
      have := (ZMod.natCast_eq_zero_iff 3 s).mp h3s
      exact hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp this)
    · have hne : (-2 : ZMod s) ≠ 0 := by
        intro h0; rw [h0, zero_pow hq.ne_zero] at hy; exact zero_ne_one hy
      have hdvd := ZMod.orderOf_dvd_card_sub_one hne
      rw [hqq] at hdvd
      have := Nat.le_of_dvd (by have := hs.two_le; omega) hdvd
      omega
  have hsS : s ∉ S := by
    intro hsS
    have hs1 : s % 3 = 1 := hone s hsS hs3
    obtain ⟨z, hz⟩ : ∃ z, 1 + s = 4 * z := ⟨(1 + s) / 4, by omega⟩
    have hz3 : z % 3 = 2 := by omega
    obtain ⟨s', hs', hs'z, hs'3⟩ := exists_prime_two_mod_three z hz3
    have hs'2 : s' ≠ 2 := by rintro rfl; omega
    have hs'1 : s' ∣ ordCompl[2] (1 + s) := by
      have h1 : s' ∣ 1 + s := hz ▸ dvd_mul_of_dvd_right hs'z 4
      exact Nat.Coprime.dvd_of_dvd_mul_left
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes hs' Nat.prime_two).mpr hs'2))
        (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact h1)
    have hprod : ordCompl[2] (1 + s) ∣ ∏ t ∈ S, ordCompl[2] (1 + t) :=
      Finset.dvd_prod_of_mem (fun t => ordCompl[2] (1 + t)) hsS
    have hc' : s' ∣ c * ∏ t ∈ S, t := (hs'1.trans hprod).trans ((dvd_mul_left _ _).trans key)
    rcases hs'.dvd_mul.mp hc' with h | h
    · have := hc1 s' (Nat.mem_primeFactors.mpr ⟨hs', h, hc.pos.ne'⟩)
      omega
    · have hmem := mem_of_prime_dvd_prod hP hs' h
      have := hone s' hmem (by omega)
      omega
  have hsc : s ∣ c := by
    rcases hs.dvd_mul.mp (hsA.trans hsplit) with h | h
    · exact h
    · exact absurd (mem_of_prime_dvd_prod hP hs h) hsS
  exact hqs.le.trans (Nat.le_of_dvd hc.pos hsc)

-- ============================================================================
-- Section 5. Order-descent elimination of seed prime factors q | 2^a + 1
-- ============================================================================

set_option maxHeartbeats 800000 in
lemma descent_bound {a c m L₀ p r : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (oa : Odd a) (oc : Odd c) (hm : a.primeFactors.card = m)
    (hsub : S ⊆ Finset.Icc 3 (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)))
    (hS : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2 ^ a * c)
    (bal : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) * (∏ t ∈ S, (1 + t)) =
      (2 * (2 ^ a * c)) * (∏ t ∈ S, t))
    (nonseed : ∀ p' : ℕ, p' ∈ S → p' * r ∣ 2 ^ a + 1 →
      1 < orderOf (-2 : ZMod p') → orderOf (-2 : ZMod p') < orderOf (-2 : ZMod r) →
      ∀ q' ∈ (orderOf (-2 : ZMod p')).primeFactors, ¬ q' ∣ 2 ^ a + 1 → q' ≤ L₀)
    (hp : p ∈ S) (hr : r ∈ S) (hpr : p * r ∣ 2 ^ a + 1)
    (hd1 : 1 < orderOf (-2 : ZMod p)) (hdlt : orderOf (-2 : ZMod p) < orderOf (-2 : ZMod r)) :
    let M₀ := max (max 3 c) L₀
    let stepF := fun X : ℕ => max M₀ (2 ^ ((X ^ c) ^ m) + 1)
    ∀ q ∈ (orderOf (-2 : ZMod p)).primeFactors, q ≤ stepF^[m] M₀ := by
  classical
  dsimp only
  let M₀ := max (max 3 c) L₀
  let stepF := fun X : ℕ => max M₀ (2 ^ ((X ^ c) ^ m) + 1)
  have primes : ∀ z ∈ S, z.Prime ∧ 3 ≤ z :=
    fun z hz => ⟨(hS z hz).1, (Finset.mem_Icc.mp (hsub hz)).1⟩
  have hsplit : 2 ^ a + 1 ∣ c * ∏ t ∈ S, t :=
    (dvd_mul_right _ _).trans (OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) oc S bal)
  have hr_seed : r ∣ 2 ^ a + 1 := (dvd_mul_left r p).trans hpr
  have hM0_ge3 : 3 ≤ M₀ := (le_max_left 3 c).trans (le_max_left _ _)
  have hM0_gec : c ≤ M₀ := (le_max_right 3 c).trans (le_max_left _ _)
  have hM0_geL : L₀ ≤ M₀ := le_max_right _ _
  have hM0_iter : ∀ k : ℕ, M₀ ≤ stepF^[k] M₀ := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ k _ =>
      rw [Function.iterate_succ_apply']
      exact le_max_left _ _
  have aux : ∀ k : ℕ, ∀ q ∈ a.primeFactors,
      (a.primeFactors.filter (fun x => x < q)).card ≤ k →
      q < orderOf (-2 : ZMod r) →
      (q ≤ L₀ ∨ q ∣ 2 ^ a + 1) →
      q ≤ stepF^[k] M₀ := by
    intro k
    induction k with
    | zero =>
      intro q hqa hcard hq_lt_e hq_or
      by_cases hle : q ≤ M₀
      · exact hle
      · exfalso
        have hq_gt3 : 3 < q := by omega
        have hq_gtc : c < q := by omega
        have hq_seed : q ∣ 2 ^ a + 1 := hq_or.resolve_left (by omega)
        have hqP : q.Prime := Nat.prime_of_mem_primeFactors hqa
        have hqnc : ¬ q ∣ c := fun hdc => (Nat.le_of_dvd oc.pos hdc).not_gt hq_gtc
        have hqS : q ∈ S := mem_of_prime_dvd_prod (fun t ht => (primes t ht).1) hqP
          ((hqP.dvd_mul.mp (hq_seed.trans hsplit)).resolve_left hqnc)
        obtain ⟨hd₁a, od₁, _, hq_d₁⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.odd_index
          oa hqP (by omega) hq_seed
        let d₁ := orderOf (-2 : ZMod q)
        change d₁ ∣ a at hd₁a
        change Odd d₁ at od₁
        change q ∣ 2 ^ d₁ + 1 at hq_d₁
        have hd₁_ne1 : d₁ ≠ 1 := by
          intro hd1eq
          rw [hd1eq] at hq_d₁
          have := Nat.le_of_dvd (by decide : 0 < 3) hq_d₁
          omega
        have hd₁_lt_q : d₁ < q := by
          have : Fact q.Prime := ⟨hqP⟩
          have hne0 : (-2 : ZMod q) ≠ 0 := by
            intro h0
            have h20 : ((2 : ℕ) : ZMod q) = 0 := by linear_combination -h0
            have := (ZMod.natCast_eq_zero_iff 2 q).mp h20
            have := (Nat.prime_dvd_prime_iff_eq hqP Nat.prime_two).mp this
            omega
          have hdvd := ZMod.orderOf_dvd_card_sub_one hne0
          have := Nat.le_of_dvd (by omega : 0 < q - 1) hdvd
          omega
        obtain ⟨s, hsP, hsd₁⟩ := Nat.exists_prime_and_dvd hd₁_ne1
        have hsa : s ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hsP, hsd₁.trans hd₁a, oa.pos.ne'⟩
        have hs_lt_q : s < q := (Nat.le_of_dvd od₁.pos hsd₁).trans_lt hd₁_lt_q
        have hs_mem : s ∈ a.primeFactors.filter (fun x => x < q) := Finset.mem_filter.mpr ⟨hsa, hs_lt_q⟩
        have hpos_card : 0 < (a.primeFactors.filter (fun x => x < q)).card := Finset.card_pos.mpr ⟨s, hs_mem⟩
        omega
    | succ k ih =>
      intro q hqa hcard hq_lt_e hq_or
      by_cases hle : q ≤ M₀
      · exact hle.trans (hM0_iter (k + 1))
      · have hq_gt3 : 3 < q := by omega
        have hq_gtc : c < q := by omega
        have hq_seed : q ∣ 2 ^ a + 1 := hq_or.resolve_left (by omega)
        have hqP : q.Prime := Nat.prime_of_mem_primeFactors hqa
        have hqnc : ¬ q ∣ c := fun hdc => (Nat.le_of_dvd oc.pos hdc).not_gt hq_gtc
        have hqS : q ∈ S := mem_of_prime_dvd_prod (fun t ht => (primes t ht).1) hqP
          ((hqP.dvd_mul.mp (hq_seed.trans hsplit)).resolve_left hqnc)
        obtain ⟨hd₁a, od₁, _, hq_d₁⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.odd_index
          oa hqP (by omega) hq_seed
        let d₁ := orderOf (-2 : ZMod q)
        change d₁ ∣ a at hd₁a
        change Odd d₁ at od₁
        change q ∣ 2 ^ d₁ + 1 at hq_d₁
        have hd₁_gt1 : 1 < d₁ := by
          have := od₁.pos
          by_contra hle1
          have hd1eq : d₁ = 1 := by omega
          rw [hd1eq] at hq_d₁
          have := Nat.le_of_dvd (by decide : 0 < 3) hq_d₁
          omega
        have hd₁_lt_q : d₁ < q := by
          have : Fact q.Prime := ⟨hqP⟩
          have hne0 : (-2 : ZMod q) ≠ 0 := by
            intro h0
            have h20 : ((2 : ℕ) : ZMod q) = 0 := by linear_combination -h0
            have := (ZMod.natCast_eq_zero_iff 2 q).mp h20
            have := (Nat.prime_dvd_prime_iff_eq hqP Nat.prime_two).mp this
            omega
          have hdvd := ZMod.orderOf_dvd_card_sub_one hne0
          have := Nat.le_of_dvd (by omega : 0 < q - 1) hdvd
          omega
        have hd₁_lt_e : d₁ < orderOf (-2 : ZMod r) := hd₁_lt_q.trans hq_lt_e
        have hqr_ne : q ≠ r := by
          rintro rfl
          exact hd₁_lt_e.false
        have hqr_seed : q * r ∣ 2 ^ a + 1 :=
          ((Nat.coprime_primes hqP (primes r hr).1).mpr hqr_ne).mul_dvd_of_dvd_of_dvd hq_seed hr_seed
        let X := stepF^[k] M₀
        have hX1 : 1 ≤ X := (by decide : 1 ≤ 3).trans (hM0_ge3.trans (hM0_iter k))
        have hs_bound : ∀ s ∈ d₁.primeFactors, s ≤ X ∧ d₁.factorization s ≤ c := by
          intro s hs
          have hsP : s.Prime := Nat.prime_of_mem_primeFactors hs
          have hsd₁ : s ∣ d₁ := Nat.dvd_of_mem_primeFactors hs
          have hsa : s ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hsP, hsd₁.trans hd₁a, oa.pos.ne'⟩
          have hs_lt_q : s < q := (Nat.le_of_dvd od₁.pos hsd₁).trans_lt hd₁_lt_q
          have hssub : a.primeFactors.filter (fun x => x < s) ⊂ a.primeFactors.filter (fun x => x < q) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · obtain ⟨hxa, hxs⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨hxa, hxs.trans hs_lt_q⟩
            · have hsmem : s ∈ a.primeFactors.filter (fun x => x < q) := Finset.mem_filter.mpr ⟨hsa, hs_lt_q⟩
              rw [← heq] at hsmem
              exact (Finset.mem_filter.mp hsmem).2.false
          have hscard : (a.primeFactors.filter (fun x => x < s)).card ≤ k := by
            have hlt := Finset.card_lt_card hssub
            omega
          have hs_or : s ≤ L₀ ∨ s ∣ 2 ^ a + 1 := by
            by_cases hss : s ∣ 2 ^ a + 1
            · exact Or.inr hss
            · exact Or.inl (nonseed q hqS hqr_seed hd₁_gt1 hd₁_lt_e s hs hss)
          have hsleX : s ≤ X := ih s hsa hscard (hs_lt_q.trans hq_lt_e) hs_or
          have hfac : d₁.factorization s ≤ c :=
            ((Nat.factorization_le_iff_dvd od₁.pos.ne' oa.pos.ne').mpr hd₁a s).trans
              (unconditional_valuation_le_core hsP oa oc primes bal)
          exact ⟨hsleX, hfac⟩
        have hcards : d₁.primeFactors.card ≤ m :=
          hm ▸ Finset.card_le_card (Nat.primeFactors_mono hd₁a oa.pos.ne')
        have hd₁_cap : d₁ ≤ (X ^ c) ^ m := calc
          d₁ = ∏ s ∈ d₁.primeFactors, s ^ d₁.factorization s :=
            (Nat.prod_factorization_pow_eq_self od₁.pos.ne').symm
          _ ≤ ∏ _s ∈ d₁.primeFactors, X ^ c := by
            apply Finset.prod_le_prod' (fun s hs => ?_)
            exact (Nat.pow_le_pow_left (hs_bound s hs).1 _).trans
              (pow_le_pow_right₀ hX1 (hs_bound s hs).2)
          _ = (X ^ c) ^ d₁.primeFactors.card := Finset.prod_const _
          _ ≤ (X ^ c) ^ m := pow_le_pow_right₀ (one_le_pow₀ hX1) hcards
        rw [Function.iterate_succ_apply']
        exact (Nat.le_of_dvd (by positivity) hq_d₁).trans
          ((Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) hd₁_cap) 1).trans (le_max_right _ _))
  intro q hq
  obtain ⟨hda, od, _, _⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.odd_index
    oa (primes p hp).1 (by have := (primes p hp).2; omega) ((dvd_mul_right p r).trans hpr)
  change orderOf (-2 : ZMod p) ∣ a at hda
  change Odd (orderOf (-2 : ZMod p)) at od
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ orderOf (-2 : ZMod p) := Nat.dvd_of_mem_primeFactors hq
  have hqa : q ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hqP, hqd.trans hda, oa.pos.ne'⟩
  have hcard : (a.primeFactors.filter (fun x => x < q)).card ≤ m :=
    hm ▸ Finset.card_filter_le _ _
  have hq_lt_e : q < orderOf (-2 : ZMod r) := (Nat.le_of_dvd od.pos hqd).trans_lt hdlt
  have hq_or : q ≤ L₀ ∨ q ∣ 2 ^ a + 1 := by
    by_cases hqs : q ∣ 2 ^ a + 1
    · exact Or.inr hqs
    · exact Or.inl (nonseed p hp hpr hd1 hdlt q hq hqs)
  exact aux m q hqa hcard hq_lt_e hq_or

-- ============================================================================
-- Section 6. Reduced hypotheses and main reduction theorem
-- ============================================================================

/-- Deficient cores coprime to 3 containing a 2-mod-3 prime factor, at non-seed 1-mod-3 index primes. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    ¬ 3 ∣ c → (∃ t ∈ c.primeFactors, t % 3 = 2) →
    (∏ t ∈ c.primeFactors, (1 + t ^ c.factorization t)) < 2 * c →
    ∀ m : ℕ, 1 ≤ m → ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2 ^ a * c
    let u := ∏ t ∈ b.primeFactors, (1 + t ^ b.factorization t)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ b) →
    u * (∏ t ∈ S, (1 + t)) = (2 * b) * (∏ t ∈ S, t) →
    a % 2 = 1 → a.primeFactors.card = m → ¬ a.Prime →
    ∀ p r : ℕ, p ∈ S → r ∈ S → p * r ∣ 2 ^ a + 1 →
    let d := orderOf (-2 : ZMod p)
    1 < d → d < orderOf (-2 : ZMod r) →
    ∀ q ∈ d.primeFactors, q % 3 = 1 → ¬ q ∣ 2 ^ a + 1 → q ≤ L

/-- Deficient cores divisible by 3 of size at least 27, at non-seed 2-mod-3 index primes. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    3 ∣ c → 27 ≤ c →
    (∏ t ∈ c.primeFactors, (1 + t ^ c.factorization t)) < 2 * c →
    ∀ m : ℕ, 1 ≤ m → ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2 ^ a * c
    let u := ∏ t ∈ b.primeFactors, (1 + t ^ b.factorization t)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ b) →
    u * (∏ t ∈ S, (1 + t)) = (2 * b) * (∏ t ∈ S, t) →
    a % 2 = 1 → a.primeFactors.card = m → ¬ a.Prime →
    ∀ p r : ℕ, p ∈ S → r ∈ S → p * r ∣ 2 ^ a + 1 →
    let d := orderOf (-2 : ZMod p)
    1 < d → d < orderOf (-2 : ZMod r) →
    ∀ q ∈ d.primeFactors, q % 3 = 2 → ¬ q ∣ 2 ^ a + 1 → q ≤ L

/-- Deficient cores divisible by 3 of size at least 27, at non-seed 1-mod-3 index primes. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    3 ∣ c → 27 ≤ c →
    (∏ t ∈ c.primeFactors, (1 + t ^ c.factorization t)) < 2 * c →
    ∀ m : ℕ, 1 ≤ m → ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2 ^ a * c
    let u := ∏ t ∈ b.primeFactors, (1 + t ^ b.factorization t)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ b) →
    u * (∏ t ∈ S, (1 + t)) = (2 * b) * (∏ t ∈ S, t) →
    a % 2 = 1 → a.primeFactors.card = m → ¬ a.Prime →
    ∀ p r : ℕ, p ∈ S → r ∈ S → p * r ∣ 2 ^ a + 1 →
    let d := orderOf (-2 : ZMod p)
    1 < d → d < orderOf (-2 : ZMod r) →
    ∀ q ∈ d.primeFactors, q % 3 = 1 → ¬ q ∣ 2 ^ a + 1 → q ≤ L

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 c hc hpow m
  by_cases hm0 : m = 0
  · refine ⟨0, ?_⟩
    intro a S _ _ ha _ _ _ _ _ hcard
    obtain ⟨p₀, hp₀, hp₀a⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
    have hmem : p₀ ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀, hp₀a, by omega⟩
    have hpos : 0 < a.primeFactors.card := Finset.card_pos.mpr ⟨p₀, hmem⟩
    omega
  have hm1 : 1 ≤ m := by omega
  let σ := ∏ t ∈ c.primeFactors, (1 + t ^ c.factorization t)
  by_cases hdef : σ < 2 * c
  · by_cases h3c : 3 ∣ c
    · by_cases hc27 : 27 ≤ c
      · obtain ⟨L₂, hL₂⟩ := h2 c hc hpow h3c hc27 hdef m hm1
        obtain ⟨L₃, hL₃⟩ := h3 c hc hpow h3c hc27 hdef m hm1
        let L₀ := max 3 (max L₂ L₃)
        let M₀ := max (max 3 c) L₀
        let stepF := fun X : ℕ => max M₀ (2 ^ ((X ^ c) ^ m) + 1)
        refine ⟨stepF^[m] M₀, ?_⟩
        intro a S b u ha hScard hsub hS bal hamod hacard hacomp p r hp hr hpr d hd1 hdlt q hq
        have oa : Odd a := Nat.odd_iff.mpr hamod
        apply descent_bound ha oa hc hacard hsub hS bal _ hp hr hpr hd1 hdlt q hq
        intro p' hp' hp'r hd'1 hd'lt q' hq' hq'ns
        have hq'P : q'.Prime := Nat.prime_of_mem_primeFactors hq'
        have hmod : q' % 3 = 0 ∨ q' % 3 = 1 ∨ q' % 3 = 2 := by omega
        rcases hmod with h0 | h1m | h2m
        · have hq'3 : q' = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq'P).mp
            (Nat.dvd_of_mod_eq_zero h0)).symm
          exact hq'3 ▸ le_max_left 3 _
        · exact (hL₃ a S ha hScard hsub hS bal hamod hacard hacomp p' r hp' hr hp'r
            hd'1 hd'lt q' hq' h1m hq'ns).trans ((le_max_right L₂ L₃).trans (le_max_right 3 _))
        · exact (hL₂ a S ha hScard hsub hS bal hamod hacard hacomp p' r hp' hr hp'r
            hd'1 hd'lt q' hq' h2m hq'ns).trans ((le_max_left L₂ L₃).trans (le_max_right 3 _))
      · refine ⟨3, ?_⟩
        intro a S b u ha _ hsub hS bal hamod _ _ p r hp hr hpr d _ hdlt q hq
        have oa : Odd a := Nat.odd_iff.mpr hamod
        have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hsub hp)).1
        obtain ⟨_, od, _, _⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.odd_index
          oa (hS p hp).1 (by omega) ((dvd_mul_right p r).trans hpr)
        change Odd d at od
        have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
        have hq2 : q ≠ 2 := fun h => by subst h; exact od.not_two_dvd_nat hqd
        obtain ⟨jq, hjq⟩ := hqP.odd_of_ne_two hq2
        by_contra! hgt3
        have hq5 : 5 ≤ q := by omega
        exact hc27 (three_dvd_core_ge_27 ha oa hc h3c hsub hS bal hp hr hpr hdlt hq hq5)
    · by_cases hc2 : ∃ t ∈ c.primeFactors, t % 3 = 2
      · obtain ⟨L₁, hL₁⟩ := h1 c hc hpow h3c hc2 hdef m hm1
        let L₀ := max c L₁
        let M₀ := max (max 3 c) L₀
        let stepF := fun X : ℕ => max M₀ (2 ^ ((X ^ c) ^ m) + 1)
        refine ⟨stepF^[m] M₀, ?_⟩
        intro a S b u ha hScard hsub hS bal hamod hacard hacomp p r hp hr hpr d hd1 hdlt q hq
        have oa : Odd a := Nat.odd_iff.mpr hamod
        have ha0 : 0 < a := by omega
        have key := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha0 hc S bal
        have hP : ∀ t ∈ S, t.Prime := fun t ht => (hS t ht).1
        have h3S : 3 ∈ S := by
          have h3a : 3 ∣ 2 ^ a + 1 := by
            have := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree oa
            omega
          rcases Nat.prime_three.dvd_mul.mp (h3a.trans ((dvd_mul_right _ _).trans key)) with h | h
          · exact (h3c h).elim
          · exact mem_of_prime_dvd_prod hP Nat.prime_three h
        apply descent_bound ha oa hc hacard hsub hS bal _ hp hr hpr hd1 hdlt q hq
        intro p' hp' hp'r hd'1 hd'lt q' hq' hq'ns
        have hp'3 : 3 ≤ p' := (Finset.mem_Icc.mp (hsub hp')).1
        obtain ⟨hd'a, _, _, _⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.odd_index
          oa (hP p' hp') (by omega) ((dvd_mul_right p' r).trans hp'r)
        have hq'P : q'.Prime := Nat.prime_of_mem_primeFactors hq'
        have hq'a : q' ∣ a := (Nat.dvd_of_mem_primeFactors hq').trans hd'a
        have hmod : q' % 3 = 0 ∨ q' % 3 = 1 ∨ q' % 3 = 2 := by omega
        rcases hmod with h0 | h1m | h2m
        · exfalso
          have hq'3 : q' = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq'P).mp
            (Nat.dvd_of_mod_eq_zero h0)).symm
          exact (three_simple ha0 oa hc hS bal h3S).2 (hq'3 ▸ hq'a)
        · exact (hL₁ a S ha hScard hsub hS bal hamod hacard hacomp p' r hp' hr hp'r
            hd'1 hd'lt q' hq' h1m hq'ns).trans (le_max_right c L₁)
        · exact (two_mod_three_le_core ha0 oa hc hS bal h3S hq'P h2m hq'a).trans (le_max_left c L₁)
      · have hc1 : ∀ t ∈ c.primeFactors, t % 3 = 1 := by
          intro t ht
          have htP : t.Prime := Nat.prime_of_mem_primeFactors ht
          have htc : t ∣ c := Nat.dvd_of_mem_primeFactors ht
          have ht3 : t ≠ 3 := fun h => h3c (h ▸ htc)
          have ht0 : t % 3 ≠ 0 := fun h0 => ht3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three htP).mp
            (Nat.dvd_of_mod_eq_zero h0)).symm
          have ht2 : t % 3 ≠ 2 := fun h2 => hc2 ⟨t, ht, h2⟩
          omega
        refine ⟨c, ?_⟩
        intro a S b u ha _ hsub hS bal hamod _ _ p r hp _ hpr d _ _ q hq
        have oa : Odd a := Nat.odd_iff.mpr hamod
        have ha0 : 0 < a := by omega
        have key := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha0 hc S bal
        have hP : ∀ t ∈ S, t.Prime := fun t ht => (hS t ht).1
        have h3S : 3 ∈ S := by
          have h3a : 3 ∣ 2 ^ a + 1 := by
            have := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree oa
            omega
          rcases Nat.prime_three.dvd_mul.mp (h3a.trans ((dvd_mul_right _ _).trans key)) with h | h
          · exact (h3c h).elim
          · exact mem_of_prime_dvd_prod hP Nat.prime_three h
        have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hsub hp)).1
        obtain ⟨hda, _, _, _⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.odd_index
          oa (hP p hp) (by omega) ((dvd_mul_right p r).trans hpr)
        have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqa : q ∣ a := (Nat.dvd_of_mem_primeFactors hq).trans hda
        have hmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
        rcases hmod with h0 | h1m | h2m
        · exfalso
          have hq3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqP).mp
            (Nat.dvd_of_mod_eq_zero h0)).symm
          exact (three_simple ha0 oa hc hS bal h3S).2 (hq3 ▸ hqa)
        · exact one_mod_three_le_core ha0 oa hc hc1 hS bal h3S hqP h1m hqa
        · exact two_mod_three_le_core ha0 oa hc hS bal h3S hqP h2m hqa
  · refine ⟨0, ?_⟩
    intro a S b u ha _ _ hS bal
    have hu : u = (2 ^ a + 1) * σ := u_eq_seed_mul_sigma hc (by omega)
    have hbal' : ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q) := by
      simpa only [b, hu] using bal
    exact (hdef (core_deficient hc.pos (fun q hq => (hS q hq).1.pos) hbal')).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R2

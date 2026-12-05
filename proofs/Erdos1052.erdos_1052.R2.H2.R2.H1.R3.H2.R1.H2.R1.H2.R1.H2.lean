import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H2_R1
/- References:
Open Math Agents contributors, packet and Mersenne forest lemmas, 2026.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R1.H1.R2.lean
-/

/-! A bound on prime multiplicities in the half-exponent via seed packets. -/

namespace OMA.EvenSeedPackets

open Finset

private lemma numerator_factor {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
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

private lemma distribute_packets (I S : Finset ℕ) (B : ℕ → ℕ) (C : ℕ)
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

private lemma pure_packet {n a c : ℕ} {M : ℕ → ℕ} (odd : Odd c) (large : c < 2 ^ n)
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

/-- A chain of seed divisors gives packets, one with a power-of-two budget. -/
private lemma get_pure_level {r m n a c u : ℕ} {S : Finset ℕ}
    (oddStep : Odd r) (evenA : a = 2 * (a / 2)) (oddHalf : Odd (a / 2)) (oc : Odd c)
    (large : c < 2 ^ n) (tower : m * r ^ n ∣ a / 2) (seed : 2 ^ a + 1 ∣ u)
    (primes : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (bal : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    ∃ j < n, ∃ F k : ℕ, ∃ T : Finset ℕ, T ⊆ S ∧
      F * (2 ^ (2 * m * r ^ j) + 1) = (2 ^ (2 * m * r ^ j)) ^ r + 1 ∧
      F * (∏ p ∈ T, (1 + p)) = 2 ^ k * (∏ p ∈ T, p) := by
  classical
  let N : ℕ → ℕ := fun j => 2 ^ (2 * m * r ^ j) + 1
  let block : ℕ → ℕ := fun j => N (j + 1) / N j
  have next (j : ℕ) : N (j + 1) = (2 ^ (2 * m * r ^ j)) ^ r + 1 := by
    simp only [N, pow_succ (n := j), pow_mul]
  have step (j : ℕ) : N j ∣ N (j + 1) := by
    rw [next]
    simpa only [N, one_pow] using oddStep.nat_add_dvd_pow_add_pow (2 ^ (2 * m * r ^ j)) 1
  have identity (j : ℕ) : block j * N j = N (j + 1) := Nat.div_mul_cancel (step j)
  have telescope (t : ℕ) : (∏ j ∈ range t, block j) * N 0 = N t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [prod_range_succ]
      calc
        _ = block t * ((∏ j ∈ range t, block j) * N 0) := by ring
        _ = N (t + 1) := by rw [ih, identity]
  have top : N n ∣ 2 ^ a + 1 := by
    obtain ⟨l, hl⟩ := tower
    have ol : Odd l := (Nat.odd_mul.mp (hl ▸ oddHalf)).2
    have ha : a = (2 * m * r ^ n) * l := calc
      a = 2 * (a / 2) := evenA
      _ = _ := by rw [hl]; ring
    simpa only [N, ha, pow_mul, one_pow] using
      ol.nat_add_dvd_pow_add_pow (2 ^ (2 * m * r ^ n)) 1
  have ud : (∏ j ∈ range n, block j) ∣ u :=
    ((dvd_mul_right _ (N 0)).trans (show (∏ j ∈ range n, block j) * N 0 ∣ N n from
      (telescope n) ▸ dvd_refl _)).trans (top.trans seed)
  obtain ⟨z, hz⟩ := ud
  let B := fun i : ℕ => if i = n then z else block i
  have prodB : (∏ i ∈ range (n + 1), B i) = u := by
    rw [prod_range_succ, hz]
    apply congrArg₂ (· * ·)
    · exact prod_congr rfl (fun i hi => if_neg (Nat.ne_of_lt (mem_range.mp hi)))
    · simp [B]
  have eqB : (∏ i ∈ range (n + 1), B i) * (∏ p ∈ S, (1 + p)) =
      (2 ^ (a + 1) * c) * (∏ p ∈ S, p) := by
    rw [prodB, bal, pow_succ]; ring
  obtain ⟨M, T, prodM, hT⟩ := distribute_packets _ _ _ _ primes eqB
  obtain ⟨j, hj, k, hk⟩ := pure_packet oc large prodM
  have lt := mem_range.mp hj
  have jf : j ∈ range (n + 1) := mem_range.mpr (by omega)
  obtain ⟨sub, track⟩ := hT j jf
  refine ⟨j, lt, block j, k, T j, sub, (identity j).trans (next j), ?_⟩
  simpa [B, Nat.ne_of_lt lt, hk] using track

/-- The chosen levels skip the first possible Mersenne exponent. -/
private lemma packet_exponent {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (j : ℕ) :
    let x := 2 * q^(if q = 3 then 3 else 2) * (q^4)^j
    3 ≤ x ∧ Even x ∧ ¬ (x + 1).Prime := by
  dsimp only
  rw [← pow_mul, mul_assoc, ← pow_add]
  let e := if q = 3 then 3 else 2
  change 3 ≤ 2 * q^(e + 4*j) ∧ Even (2 * q^(e + 4*j)) ∧
    ¬ (2 * q^(e + 4*j) + 1).Prime
  have exponent : 1 ≤ e + 4*j := by dsimp [e]; split <;> omega
  have lower : q ≤ q^(e + 4*j) := by
    simpa using Nat.pow_le_pow_right hq.pos exponent
  have q3 : 3 ≤ q := by have := hq.two_le; omega
  refine ⟨by omega, ⟨q^(e + 4*j), by ring⟩, ?_⟩
  intro prime
  by_cases eq : q = 3
  · subst q
    have hz : (3 : ZMod 5) ^ (3 + 4*j) = 2 := by
      rw [pow_add, pow_mul, show (3 : ZMod 5)^4 = 1 by decide, one_pow, mul_one]
      decide
    have dvd : 5 ∣ 2 * 3^(3 + 4*j) + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hz]
      decide
    change (2 * 3^(3 + 4*j) + 1).Prime at prime
    have h := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) prime).mp dvd
    change 3 ≤ 3^(3 + 4*j) at lower
    omega
  · have hd : ¬ 3 ∣ q := fun h => eq
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp h).symm
    have hz : (q : ZMod 3) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have square : (q : ZMod 3)^2 = 1 := by
      have all : ∀ z : ZMod 3, z ≠ 0 → z^2 = 1 := by decide
      exact all _ hz
    have exp : e + 4*j = 2 * (1 + 2*j) := by simp [e, eq]; omega
    have dvd : 3 ∣ 2 * q^(e + 4*j) + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [exp, pow_mul, square, one_pow]
      decide
    have h := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp dvd
    omega

private lemma pure_leaf_estimate {F k : ℕ} {T : Finset ℕ}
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

private lemma ratio_budget {b u : ℕ} {S T : Finset ℕ} (bnz : 0 < b)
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

private lemma leaf_weights (L : Finset ℕ) (i : ℕ → ℕ) (X : ℝ) (hX : 8 ≤ X)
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

private lemma reciprocal_product (T : Finset ℕ) (hp : ∀ p ∈ T, 2 ≤ p) :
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

private lemma forest_impossible (T L : Finset ℕ) (X : ℝ) (q : ℕ)
    (hX : 8 ≤ X) (hq : 2 ≤ q) (hp : ∀ p ∈ T, 2 ≤ p)
    (weight : X * (∑ p ∈ L, 1 / ((p : ℝ) - 1)) ≤ 8 / 45)
    (tree : (∑ p ∈ T, 1 / ((p : ℝ) - 1)) ≤ 2 * ∑ p ∈ L, 1 / ((p : ℝ) - 1))
    (ratio : (∏ p ∈ T, (1 + 1 / (p : ℝ))⁻¹) = (1 + 1 / X ^ q) / (1 + 1 / X)) : False := by
  have a := reciprocal_product T hp
  rw [ratio] at a
  have xp : 0 < X := by linarith
  have havePow : X ^ 2 ≤ X ^ q := pow_le_pow_right₀ (by linarith) hq
  have hi : 1 / X ^ q ≤ 1 / X ^ 2 := one_div_le_one_div_of_le (by positivity) havePow
  have scaled := mul_le_mul_of_nonneg_left tree xp.le
  have cut : (1 - 16 / (45 * X)) ≤ (1 + 1 / X ^ 2) / (1 + 1 / X) := by
    apply le_trans _ (a.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    have : (∑ p ∈ T, 1 / ((p : ℝ) - 1)) ≤ 16 / (45 * X) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    linarith
  field_simp [ne_of_gt xp] at cut
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) xp.le]

private lemma packet_ratio (x q F k : ℕ) (T : Finset ℕ) (hx : 3 ≤ x) (hq : 2 ≤ q)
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

private lemma pure_packet_impossible (x r : ℕ) (T L : Finset ℕ)
    (evenX : Even x) (notNext : ¬ (x + 1).Prime) (hx : 3 ≤ x) (hr : 2 ≤ r)
    (sub : L ⊆ T) (ps : ∀ p ∈ T, p.Prime ∧ 2 ^ x < p)
    (leaves : ∀ p ∈ L, ∃ k : ℕ, p + 1 = 2 ^ k)
    (tree : (∑ p ∈ T, 1 / ((p : ℝ) - 1)) ≤ 2 * ∑ p ∈ L, 1 / ((p : ℝ) - 1))
    (ratio : (∏ p ∈ T, (1 + 1 / (p : ℝ))) =
        (1 + 1 / (2 : ℝ) ^ x) / (1 + 1 / ((2 : ℝ) ^ x) ^ r)) : False := by
  classical
  let X : ℝ := 2 ^ x
  have hX : 8 ≤ X := calc
    (8 : ℝ) = 2 ^ 3 := by norm_num
    _ ≤ X := pow_le_pow_right₀ (by norm_num) hx
  have lift (p : ℕ) (hp : p ∈ L) : ∃ i : ℕ, (p : ℝ) + 1 = 4 * (2 * X) * 4 ^ i := by
    obtain ⟨k, hk⟩ := leaves p hp
    obtain ⟨pp, g⟩ := ps p (sub hp)
    have xk : x < k := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have mm : mersenne k = p := by unfold mersenne; omega
    have pk := Nat.Prime.of_mersenne (mm ▸ pp)
    have gap : k ≠ x + 1 := fun h => notNext (h ▸ pk)
    obtain ⟨u, hu⟩ := pk.odd_of_ne_two (by omega)
    obtain ⟨v, hv⟩ := evenX
    let i := (k - x - 3) / 2
    have ki : k = x + 3 + 2 * i := by dsimp [i]; omega
    refine ⟨i, ?_⟩
    have realHK : (p : ℝ) + 1 = 2 ^ k := by exact_mod_cast hk
    rw [realHK, ki, pow_add, pow_add, pow_mul]
    norm_num [X]
    ring
  let i : ℕ → ℕ := fun p => if hp : p ∈ L then (lift p hp).choose else 0
  have shape (p : ℕ) (hp : p ∈ L) : (p : ℝ) + 1 = 4 * (2 * X) * 4 ^ i p := by
    simpa [i, hp] using (lift p hp).choose_spec
  have bound := leaf_weights L i (2 * X) (by linarith) shape
  have weight : X * (∑ p ∈ L, 1 / ((p : ℝ) - 1)) ≤ 8 / 45 := by
    linarith only [bound]
  apply forest_impossible T L X r hX hr (fun p h => (ps p h).1.two_le) weight tree
  rw [Finset.prod_inv_distrib, ratio, inv_div]

end OMA.EvenSeedPackets

open OMA.EvenSeedPackets in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro c hc _ q
  refine ⟨4*c + 3, ?_⟩
  intro a S
  dsimp only
  intro ha _ hsub hS bal phase _ hq _
  have hqp := Nat.prime_of_mem_primeFactors hq
  have evenA : a = 2 * (a/2) := by omega
  have oddHalf : Odd (a/2) := ⟨a/4, by omega⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact oddHalf.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  by_contra! large
  let e := if q = 3 then 3 else 2
  let r := q^4
  have tower : q^e * r^c ∣ a/2 := by
    dsimp only [r]
    rw [← pow_mul, ← pow_add]
    apply (hqp.pow_dvd_iff_le_factorization (by omega : a/2 ≠ 0)).mpr
    dsimp only [e]
    split <;> omega
  have primes (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 3 ≤ p :=
    ⟨(hS p hp).1, (Finset.mem_Icc.mp (hsub hp)).1⟩
  let b := 2^a * c
  let u := ∏ t ∈ b.primeFactors, (1 + t ^ b.factorization t)
  have seed : 2^a + 1 ∣ u := numerator_factor (by omega) hc
  have oddStep : Odd r := (hqp.odd_of_ne_two hq2).pow
  obtain ⟨j, _, F, k, T, sub, block, track⟩ :=
    get_pure_level oddStep evenA oddHalf hc c.lt_two_pow_self tower seed primes bal
  let x := 2 * q^e * r^j
  obtain ⟨hx, evenX, notNext⟩ : 3 ≤ x ∧ Even x ∧ ¬ (x + 1).Prime :=
    packet_exponent hqp hq2 j
  have hr : 2 ≤ r := hqp.two_le.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hqp.pos (by decide : 1 ≤ 4))
  have nz : b ≠ 0 := mul_ne_zero (by positivity) hc.pos.ne'
  have base : b ≤ u := calc
    b = ∏ t ∈ b.primeFactors, t ^ b.factorization t :=
      (Nat.prod_factorization_pow_eq_self nz).symm
    _ ≤ u := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => by omega)
  have budget := ratio_budget (Nat.pos_of_ne_zero nz) base (fun p hp => (primes p hp).1) sub bal
  have tp (p : ℕ) (hp : p ∈ T) := primes p (sub hp)
  obtain ⟨minimum, ratio⟩ := packet_ratio x r F k T hx hr (fun p hp => (tp p hp).1)
    block track budget
  obtain ⟨L, leafSub, leaves, tree⟩ := pure_leaf_estimate tp track
  exact pure_packet_impossible x r T L evenX notNext hx hr leafSub
    (fun p hp => ⟨(tp p hp).1, minimum p hp⟩) leaves tree ratio

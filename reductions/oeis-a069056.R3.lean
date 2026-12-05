
import OMAStatements.S_oeis_a069056

/-!
# A069056: a reduction that removes every `n` with at most two distinct prime factors

Credit: @hafidh561 (proof of the two-prime case and of the parity lemma); the product formula
`S c n = ∏_{p ∣ n} (1 - p^c)` and its divisibility bridge are due to @floleuerer (open reduction
`oeis-a069056.R2`, proof reproduced here).

The target is `∀ c n, 2 < c → 1 < n → ¬ S c n ∣ n^c`, where `S c n = ∑_{d ∣ n} d^c μ(d)`.

Proved in this file:
* `S_eq`: `S c n = ∏_{p ∈ n.primeFactors} (1 - p^c)` for `n ≠ 0`;
* `bridge`: if `S c n ∣ n^c` then every prime factor of `p^c - 1`, `p ∣ n`, also divides `n`;
* `no_small_closed`: no finite set of primes containing `2` with at most two elements is closed
  under `p ↦ prime factors of p^c - 1` (`c > 2`);
* hence every counterexample has a set `P` of prime divisors of `n` that contains `2`, has at
  least three elements, and is closed in that sense.

The remaining steps are the two hypotheses below: the case of even `c` and the case of odd `c`,
both for a closed `P` with at least three elements.
-/

namespace OMA.R_oeis_a069056_R3

open ArithmeticFunction

/-- Residual step: no finite set of primes containing `2` with at least three elements is closed
under `p ↦ prime factors of p^c - 1`, for even `c > 2`. -/
def H1 : Prop :=
  ∀ c : ℕ, 2 < c → Even c → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → 3 ≤ P.card →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P

/-- Residual step: the same for odd `c > 2`. -/
def H2 : Prop :=
  ∀ c : ℕ, 2 < c → Odd c → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → 3 ≤ P.card →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P

theorem S_eq (c n : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a069056.S c n = ∏ p ∈ n.primeFactors, (1 - (p : ℤ) ^ c) := by
  set g : ArithmeticFunction ℤ := pmul (moebius : ArithmeticFunction ℤ) (pow c : ArithmeticFunction ℤ)
  have hg : g.IsMultiplicative := isMultiplicative_moebius.intCast.pmul isMultiplicative_pow.natCast
  have hS : OMA.S_oeis_a069056.S c n = ((zeta : ArithmeticFunction ℤ) * g) n := by
    rw [coe_zeta_mul_apply]
    unfold OMA.S_oeis_a069056.S
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [g, pmul_apply, natCoe_apply, pow_apply, hd0, mul_comm]
  have hm : ((zeta : ArithmeticFunction ℤ) * g).IsMultiplicative := isMultiplicative_zeta.natCast.mul hg
  rw [hS, hm.multiplicative_factorization _ hn, Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp => ?_
  have pp := Nat.prime_of_mem_primeFactors hp
  have hk : 1 ≤ n.factorization p := (pp.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk'⟩ : ∃ k, n.factorization p = k + 1 := ⟨_, (Nat.sub_add_cancel hk).symm⟩
  rw [hk', coe_zeta_mul_apply, Nat.sum_divisors_prime_pow pp, Finset.sum_range_succ',
    Finset.sum_range_succ']
  have hz : ∀ i ∈ Finset.range k, g (p ^ (i + 1 + 1)) = 0 := by
    intro i _
    simp [g, pmul_apply, moebius_apply_prime_pow pp (by omega : i + 1 + 1 ≠ 0)]
  rw [Finset.sum_eq_zero hz]
  simp [g, pmul_apply, natCoe_apply, pow_apply, moebius_apply_prime pp, pp.ne_zero]
  ring

theorem bridge {c n p r : ℕ} (hn : n ≠ 0) (hdiv : OMA.S_oeis_a069056.S c n ∣ (n : ℤ) ^ c)
    (hp : p ∈ n.primeFactors) (hr : r.Prime) (hrp : r ∣ p ^ c - 1) : r ∣ n := by
  have h1 : (1 - (p : ℤ) ^ c) ∣ (n : ℤ) ^ c :=
    (Finset.dvd_prod_of_mem _ hp).trans ((S_eq c n hn) ▸ hdiv)
  have hp1 : 1 ≤ p ^ c := Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have h3 : ((p ^ c - 1 : ℕ) : ℤ) = (p : ℤ) ^ c - 1 := by push_cast [Nat.cast_sub hp1]; ring
  have h4 : (r : ℤ) ∣ 1 - (p : ℤ) ^ c := by
    rw [show 1 - (p : ℤ) ^ c = -((p : ℤ) ^ c - 1) by ring, dvd_neg, ← h3]
    exact_mod_cast hrp
  have h2 : (r : ℤ) ∣ (n : ℤ) ^ c := h4.trans h1
  exact Int.natCast_dvd_natCast.mp (Int.Prime.dvd_pow' hr h2)

/-- For an odd prime `q` and `c > 2`, `q^c - 1` is never a power of two. -/
lemma odd_prime_pow_sub_one_ne_two_pow {q c s : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hc : 2 < c) (h : q ^ c - 1 = 2 ^ s) : False := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  rcases Nat.even_or_odd c with hce | hco
  · obtain ⟨m, rfl⟩ := hce
    have hm2 : 2 ≤ m := by omega
    have hqm : 9 ≤ q ^ m := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ q ^ m := Nat.pow_le_pow_right (by omega : 1 ≤ q) hm2
    have hfac : q ^ (m + m) - 1 = (q ^ m - 1) * (q ^ m + 1) := by
      have h1 : (1 : ℕ) ≤ q ^ (m + m) := Nat.one_le_pow _ _ hq.pos
      have h2 : (1 : ℕ) ≤ q ^ m := Nat.one_le_pow _ _ hq.pos
      have hcast : ((q ^ (m + m) - 1 : ℕ) : ℤ) = (((q ^ m - 1) * (q ^ m + 1) : ℕ) : ℤ) := by
        rw [Nat.cast_sub h1]
        push_cast
        rw [Nat.cast_sub h2]
        push_cast
        ring
      exact Nat.cast_injective hcast
    have hAB : (q ^ m - 1) * (q ^ m + 1) = 2 ^ s := by rw [← hfac]; exact h
    have hAdvd : (q ^ m - 1) ∣ 2 ^ s := ⟨q ^ m + 1, hAB.symm⟩
    have hBdvd : (q ^ m + 1) ∣ 2 ^ s := ⟨q ^ m - 1, by rw [mul_comm, hAB]⟩
    obtain ⟨u, hu, hAu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hAdvd
    obtain ⟨v, hv, hBv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hBdvd
    have hu3 : 3 ≤ u := by
      by_contra hu'
      have hu2 : u ≤ 2 := by omega
      have hle : 2 ^ u ≤ 4 := by
        calc 2 ^ u ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hu2
          _ = 4 := by norm_num
      have h8 : 8 ≤ 2 ^ u := by omega
      omega
    have hlt : 2 ^ u < 2 ^ v := by
      rw [← hAu, ← hBv]
      have : 1 ≤ q ^ m := Nat.one_le_pow _ _ hq.pos
      omega
    have hvu : u < v := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
    have hlt2 : 2 ^ v < 2 ^ (u + 1) := by
      have h2 : 2 ^ v = 2 ^ u + 2 := by omega
      have hu2 : 2 < 2 ^ u := by
        calc 2 < 8 := by norm_num
          _ = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hu3
      calc 2 ^ v = 2 ^ u + 2 := h2
        _ < 2 ^ u + 2 ^ u := by omega
        _ = 2 ^ (u + 1) := by ring
    have : v < u + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
    omega
  · set T := ∑ i ∈ Finset.range c, q ^ i with hT
    have hTmul : T * (q - 1) = 2 ^ s := by
      rw [hT, geom_sum_mul_of_one_le (by omega : 1 ≤ q)]
      exact h
    have hTdvd : T ∣ 2 ^ s := ⟨q - 1, hTmul.symm⟩
    have hTodd : Odd T := by
      rw [hT, Finset.odd_sum_iff_odd_card_odd]
      have hfilter : {x ∈ Finset.range c | Odd (q ^ x)} = Finset.range c := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.1, fun h => ⟨h, hqodd.pow⟩⟩
      rw [hfilter, Finset.card_range]
      exact hco
    obtain ⟨k, hk, hTk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hTdvd
    have h4 : 3 ≤ T := by
      have hqmem : 1 ∈ Finset.range c := by
        simp only [Finset.mem_range]
        omega
      have hle := Finset.single_le_sum (f := fun i => q ^ i) (s := Finset.range c)
        (fun i _ => Nat.zero_le _) hqmem
      have hqle : q ≤ T := by simpa using hle
      omega
    rcases k with _ | k
    · rw [pow_zero] at hTk
      omega
    · have hev : Even T := by
        rw [hTk]
        exact ⟨2 ^ k, by rw [pow_succ]; ring⟩
      exact (Nat.not_even_iff_odd.mpr hTodd) hev

/-- If `q ≠ 2` is a prime and every prime divisor of `q^c - 1` is `2` or `q`, then `c ≤ 2`. -/
lemma card_two_closed (c : ℕ) (hc : 2 < c) (q : ℕ) (hqpr : q.Prime) (hq2 : q ≠ 2)
    (hqcl : ∀ r : ℕ, r.Prime → r ∣ q ^ c - 1 → r ∈ ({2, q} : Finset ℕ)) : False := by
  have hq3 : 3 ≤ q := by
    have := hqpr.two_le
    omega
  have hqpow : q ∣ q ^ c := dvd_pow_self q (by omega)
  have hnotdvd : ¬ q ∣ q ^ c - 1 := by
    intro hd
    have h1 : q ∣ 1 := by
      have hsub := Nat.dvd_sub hqpow hd
      have he : q ^ c - (q ^ c - 1) = 1 := by
        have : 1 ≤ q ^ c := Nat.one_le_pow _ _ hqpr.pos
        omega
      rwa [he] at hsub
    exact hqpr.not_dvd_one h1
  have hm0 : q ^ c - 1 ≠ 0 := by
    have h27 : 27 ≤ q ^ c := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ q ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ ≤ q ^ c := Nat.pow_le_pow_right (by omega : 1 ≤ q) (by omega)
    omega
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ q ^ c - 1 → d = 2 := by
    intro d hd hdd
    have hmem := hqcl d hd hdd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · omega
    · exfalso
      exact hnotdvd (h ▸ hdd)
  exact odd_prime_pow_sub_one_ne_two_pow hqpr hq2 hc
    (Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) hm0 huniq)

/-- No finite set `P` of primes with `2 ∈ P` and `P.card ≤ 2` is closed under
`p ↦ prime factors of p^c - 1` when `c > 2`. -/
lemma no_small_closed (c : ℕ) (hc : 2 < c) (P : Finset ℕ) (hpr : ∀ p ∈ P, p.Prime)
    (h2P : 2 ∈ P) (hcard : P.card ≤ 2) :
    ¬ (∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P) := by
  intro hcl
  have hpos : 0 < P.card := Finset.card_pos.mpr ⟨2, h2P⟩
  have hcases : P.card = 1 ∨ P.card = 2 := by omega
  rcases hcases with hc1 | hc2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
    have ha : a = 2 := by
      have := h2P
      simp only [Finset.mem_singleton] at this
      omega
    subst ha
    have hbig : 2 ^ c - 1 ≠ 1 := by
      have h8 : 8 ≤ 2 ^ c := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)
      omega
    obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hbig
    have hodd : Odd (2 ^ c - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
      refine ⟨2 ^ k - 1, ?_⟩
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]
      omega
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hrd)
    have hmem := hcl 2 (by simp) r hrp hrd
    simp only [Finset.mem_singleton] at hmem
    exact hr2 hmem
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
    have h2ab : a = 2 ∨ b = 2 := by
      have := h2P
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      omega
    rcases h2ab with ha | hb
    · subst ha
      exact card_two_closed c hc b (hpr b (by simp)) (by omega)
        (fun r hr hrd => hcl b (by simp) r hr hrd)
    · subst hb
      exact card_two_closed c hc a (hpr a (by simp)) (by omega)
        (fun r hr hrd => by
          have h := hcl a (by simp) r hr hrd
          simpa [Finset.pair_comm] using h)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069056.main := by
  intro h1 h2 c n hc hn hdiv
  have hn0 : n ≠ 0 := by omega
  set P := n.primeFactors
  have prime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have closed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P := fun p hp r hr hrp =>
    Nat.mem_primeFactors.mpr ⟨hr, bridge hn0 hdiv hp hr hrp, hn0⟩
  have two : 2 ∈ P := by
    obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr hn
    by_cases hq2 : q = 2
    · exact hq2 ▸ hq
    have qodd : Odd q := (prime q hq).odd_of_ne_two hq2
    apply closed q hq 2 Nat.prime_two
    obtain ⟨k, hk⟩ := qodd.pow (n := c)
    have h1' : 1 ≤ q ^ c := Nat.one_le_pow _ _ (prime q hq).pos
    exact ⟨k, by omega⟩
  have hcard : 3 ≤ P.card := by
    by_contra hlt
    exact no_small_closed c hc P prime two (by omega) closed
  rcases Nat.even_or_odd c with he | ho
  · exact h1 c hc he P prime two hcard closed
  · exact h2 c hc ho P prime two hcard closed

end OMA.R_oeis_a069056_R3

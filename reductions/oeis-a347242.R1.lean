import OMAStatements.S_oeis_a347242

-- Reduction oeis-a347242.R1 of A347242: Numbers k such that when iterating the map x -> A000593(x), at some point before 1 is reached (after starting from x=k), a term is
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a347242_R1

open OMA.S_oeis_a347242

private theorem firstOddPrime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : f p = p + 1 := by
  have hd : ¬ 2 ∣ p := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  rw [f, Nat.factorization_eq_zero_of_not_dvd hd, pow_zero, Nat.div_one,
    ArithmeticFunction.sigma_one_apply, hp.divisors]
  rw [Finset.sum_pair hp.ne_one.symm]
  exact Nat.add_comm 1 p

private theorem largestFactorSucc {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : gpf (p + 1) < p := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpodd := hp.eq_two_or_odd.resolve_left hp2
  have hsplit : p + 1 = 2 * ((p + 1) / 2) := by omega
  apply (Finset.sup_lt_iff hp.pos).2
  intro q hq
  obtain ⟨hqPrime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  rw [hsplit] at hqd
  rcases hqPrime.dvd_or_dvd hqd with hd | hd
  · have hq2 := (Nat.prime_dvd_prime_iff_eq hqPrime Nat.prime_two).mp hd
    change q < p
    omega
  · have hqHalf := Nat.le_of_dvd (by omega : 0 < (p + 1) / 2) hd
    change q < p
    omega

private theorem firstPrime (p : ℕ) (hp : p.Prime) : gpf (f p) < p := by
  by_cases hp2 : p = 2
  · subst p
    simp [f, gpf, Nat.prime_two.factorization]
  · rw [firstOddPrime hp hp2]
    exact largestFactorSucc hp hp2

private theorem orbitTwo (j : ℕ) (hj : 1 ≤ j) : f^[j] 2 = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i.succ := ⟨j - 1, by omega⟩
  have hf2 : f 2 = 1 := by simp [f, Nat.prime_two.factorization]
  have hf1 : f 1 = 1 := by simp [f]
  rw [Function.iterate_succ_apply, hf2]
  exact Function.iterate_fixed hf1 i

private theorem threeHalvesGeom {r : ℕ} (hr : 3 ≤ r) (e : ℕ) :
    2 * (∑ i ∈ Finset.range (e + 1), r ^ i) + 1 ≤ 3 * r ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hpow : 3 * r ^ e ≤ r ^ (e + 1) := by
      rw [pow_succ]
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left (r^e) hr
    rw [Finset.sum_range_succ]
    omega

private theorem primeDvdSigma {m r : ℕ} (hm : m ≠ 0) (hr : r.Prime)
    (hd : r ∣ ArithmeticFunction.sigma 1 m) :
    ∃ q ∈ m.primeFactors, r ∣ ArithmeticFunction.sigma 1 (q ^ m.factorization q) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm] at hd
  simp only [mul_one] at hd
  obtain ⟨q, hq, hqd⟩ := ((Nat.prime_iff.mp hr).dvd_finsetProd_iff _).mp hd
  refine ⟨q, hq, ?_⟩
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)]
  exact hqd

private theorem sigmaPrimePowBound {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (e : ℕ) :
    2 * ArithmeticFunction.sigma 1 (q ^ e) + 1 ≤ 3 * q ^ e := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
  exact threeHalvesGeom hq3 e

private theorem gpfSigmaLt {m p : ℕ} (hp : 0 < p) (hm : m ≠ 0)
    (h : ∀ q ∈ m.primeFactors, ArithmeticFunction.sigma 1 (q ^ m.factorization q) < p) :
    gpf (ArithmeticFunction.sigma 1 m) < p := by
  apply (Finset.sup_lt_iff hp).2
  intro r hr
  obtain ⟨hrPrime, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨q, hq, hrq⟩ := primeDvdSigma hm hrPrime hrd
  have hqPrime := Nat.prime_of_mem_primeFactors hq
  have hσpos := ArithmeticFunction.sigma_pos 1 (q ^ m.factorization q) (Nat.pow_pos hqPrime.pos).ne'
  exact (Nat.le_of_dvd hσpos hrq).trans_lt (h q hq)

private theorem secondOddPrime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : gpf (f (f p)) < p := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [firstOddPrime hp hp2, f]
  let n := p + 1
  let m := n / 2 ^ (Nat.factorization n 2)
  change gpf (ArithmeticFunction.sigma 1 m) < p
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hn2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by change (p + 1) % 2 = 0; omega)
  have hfac : 0 < n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn hn2
  have hdiv : 2 ≤ 2 ^ n.factorization 2 := by
    calc
      2 = 2^1 := (pow_one 2).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hfac
  have hmpos : 0 < m := Nat.ordCompl_pos 2 hn
  have hmhalf : m ≤ n / 2 := Nat.div_le_div_left hdiv (by decide)
  have hmodd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn
  apply gpfSigmaLt hp.pos hmpos.ne'
  intro q hq
  obtain ⟨hqPrime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hq2 : q ≠ 2 := fun h => hmodd (h ▸ hqd)
  have hq3 : 3 ≤ q := by have := hqPrime.two_le; omega
  have hqPow : q ^ m.factorization q ≤ m := Nat.ordProj_le q hmpos.ne'
  have hbound := sigmaPrimePowBound hqPrime hq3 (m.factorization q)
  change m ≤ (p + 1) / 2 at hmhalf
  omega

private theorem orbitPos {p : ℕ} (hp : 0 < p) (i : ℕ) : 0 < f^[i] p := by
  induction i with
  | zero => simpa using hp
  | succ i ih =>
    rw [Function.iterate_succ_apply', f]
    exact ArithmeticFunction.sigma_pos 1 _ (Nat.ordCompl_pos 2 ih.ne').ne'

private theorem f_oddPart {x : ℕ} (hx : x ≠ 0) : f (ordCompl[2] x) = f x := by
  nth_rw 1 [f]
  have hfac : (ordCompl[2] x).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_ordCompl Nat.prime_two hx)
  rw [hfac, pow_zero, Nat.div_one]
  rfl

private theorem orbitTail {p : ℕ} (hp : 0 < p) (i k : ℕ) (hk : 1 ≤ k) :
    f^[k + i] p = f^[k] (ordCompl[2] (f^[i] p)) := by
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = l.succ := ⟨k - 1, by omega⟩
  rw [Function.iterate_add_apply]
  simp only [Function.iterate_succ_apply, f_oddPart (orbitPos hp i).ne']

private theorem evenSigmaPrimePow {q : ℕ} (hq : q.Prime) (hodd : Odd q) (e : ℕ) :
    Even (ArithmeticFunction.sigma 1 (q ^ e)) ↔ Odd e := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.even_add', (hodd.pow : Odd (q ^ (e + 1))), iff_true]
    calc
      Odd (∑ i ∈ Finset.range (e + 1), q ^ i) ↔
          ¬ Even (∑ i ∈ Finset.range (e + 1), q ^ i) := Nat.not_even_iff_odd.symm
      _ ↔ ¬ Odd e := not_congr ih
      _ ↔ Odd e.succ := Nat.odd_add_one.symm

/-- Exclude large prime factors from geometric sums of even exponent once the
    prime power exceeds the threshold where its size alone suffices. -/
def H1 : Prop :=
  ∀ p i, p.Prime → p ≠ 2 → 2 ≤ i → (∀ k, 1 ≤ k → k ≤ i →
      let x := f^[k] p
      gpf x < p ∧ 1 < ordCompl[2] x ∧ ¬ (ordCompl[2] x).Prime) →
    let m := ordCompl[2] (f^[i] p)
    ∀ q ∈ m.primeFactors, let e := m.factorization q
      Even e → 2 * p < 3 * q ^ e →
      ∀ r, r.Prime → r ∣ ArithmeticFunction.sigma 1 (q ^ e) → r < p

/-- With odd exponent the geometric sum is even, so only larger prime powers
    can contribute an odd prime factor at least as large as the seed. -/
def H2 : Prop :=
  ∀ p i, p.Prime → p ≠ 2 → 2 ≤ i → (∀ k, 1 ≤ k → k ≤ i →
      let x := f^[k] p
      gpf x < p ∧ 1 < ordCompl[2] x ∧ ¬ (ordCompl[2] x).Prime) →
    let m := ordCompl[2] (f^[i] p)
    ∀ q ∈ m.primeFactors, let e := m.factorization q
      Odd e → 3 ≤ e → 4 * p < 3 * q ^ e →
      ∀ r, r.Prime → r ≠ 2 → r ∣ ArithmeticFunction.sigma 1 (q ^ e) → r < p

theorem compositeStep (h1 : H1) (h2 : H2) {p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hi : 2 ≤ i) (hprefix : (∀ k, 1 ≤ k → k ≤ i →
      let x := f^[k] p
      gpf x < p ∧ 1 < ordCompl[2] x ∧ ¬ (ordCompl[2] x).Prime)) : gpf (f (f^[i] p)) < p := by
  let x := f^[i] p
  let m := ordCompl[2] x
  have hx : x ≠ 0 := (orbitPos hp.pos i).ne'
  have hm : m ≠ 0 := (Nat.ordCompl_pos 2 hx).ne'
  have hmodd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hx
  change gpf (ArithmeticFunction.sigma 1 m) < p
  apply (Finset.sup_lt_iff hp.pos).2
  intro r hr
  obtain ⟨hrPrime, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  change r < p
  by_cases hr2 : r = 2
  · have := hp.two_le
    omega
  obtain ⟨q, hq, hqr⟩ := primeDvdSigma hm hrPrime hrd
  obtain ⟨hqPrime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hq2 : q ≠ 2 := fun h => hmodd (h ▸ hqd)
  have hq3 : 3 ≤ q := by have := hqPrime.two_le; omega
  let e := m.factorization q
  have hbound := sigmaPrimePowBound hqPrime hq3 e
  have hs : 0 < ArithmeticFunction.sigma 1 (q ^ e) :=
    ArithmeticFunction.sigma_pos 1 _ (Nat.pow_pos hqPrime.pos).ne'
  rcases Nat.even_or_odd e with he | he
  · by_cases hlarge : 2 * p < 3 * q ^ e
    · exact h1 p i hp hp2 hi hprefix q hq he hlarge r hrPrime hqr
    · have := Nat.le_of_dvd hs hqr
      omega
  · by_cases hlarge : 4 * p < 3 * q ^ e
    · have hqx : q ∈ x.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hqPrime, hqd.trans (Nat.ordCompl_dvd x 2), hx⟩
      have hqle : q ≤ gpf x := Finset.le_sup (f := id) hqx
      have hqp := hqle.trans_lt (hprefix i (by omega) le_rfl).1
      have he3 : 3 ≤ e := by
        by_contra! h
        have he1 : e = 1 := by
          have := Nat.odd_iff.mp he
          omega
        rw [he1, pow_one] at hlarge
        omega
      exact h2 p i hp hp2 hi hprefix q hq he he3 hlarge r hrPrime hr2 hqr
    · have hd2 : 2 ∣ ArithmeticFunction.sigma 1 (q ^ e) := even_iff_two_dvd.mp
        ((evenSigmaPrimePow hqPrime (Nat.odd_iff.mpr (hqPrime.eq_two_or_odd.resolve_left hq2)) e).mpr he)
      have hcop := (Nat.coprime_primes Nat.prime_two hrPrime).mpr (Ne.symm hr2)
      have := Nat.le_of_dvd hs (hcop.mul_dvd_of_dvd_of_dvd hd2 hqr)
      omega

private theorem allPrimeIterates (h1 : H1) (h2 : H2) :
    ∀ p : ℕ, p.Prime → ∀ j : ℕ, 1 ≤ j → gpf (f^[j] p) < p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ihp =>
    intro hp j
    by_cases hp2 : p = 2
    · subst p
      intro hj
      rw [orbitTwo j hj]
      simp [gpf]
    induction j using Nat.strong_induction_on with
    | h j ihj =>
      intro hj
      by_cases hj1 : j = 1
      · subst j
        simpa using firstPrime p hp
      by_cases hj2 : j = 2
      · subst j
        simpa [Function.iterate_succ_apply] using secondOddPrime hp hp2
      by_cases hstop : ∃ i, 1 ≤ i ∧ i < j ∧
          (ordCompl[2] (f^[i] p) = 1 ∨ (ordCompl[2] (f^[i] p)).Prime)
      · obtain ⟨i, hi, hij, hstop⟩ := hstop
        have htail := orbitTail hp.pos i (j - i) (by omega)
        rw [Nat.sub_add_cancel hij.le] at htail
        rw [htail]
        rcases hstop with he | hq
        · have hf1 : f 1 = 1 := by simp [f]
          rw [he, Function.iterate_fixed hf1]
          simpa [gpf] using hp.pos
        · have hd : ordCompl[2] (f^[i] p) ∣ f^[i] p := Nat.ordCompl_dvd _ 2
          have hmem := Nat.mem_primeFactors.mpr ⟨hq, hd, (orbitPos hp.pos i).ne'⟩
          have hqle : ordCompl[2] (f^[i] p) ≤ gpf (f^[i] p) := Finset.le_sup (f := id) hmem
          have hqp := hqle.trans_lt (ihj i hij hi)
          exact lt_trans (ihp _ hqp hq (j - i) (by omega)) hqp
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i.succ := ⟨j - 1, by omega⟩
        rw [Function.iterate_succ_apply']
        apply compositeStep h1 h2 hp hp2 (by omega)
        intro k hk hki
        have hkj : k < i.succ := by omega
        have hmpos : 0 < ordCompl[2] (f^[k] p) := Nat.ordCompl_pos 2 (orbitPos hp.pos k).ne'
        have hmne : ordCompl[2] (f^[k] p) ≠ 1 :=
          fun he => hstop ⟨k, hk, hkj, Or.inl he⟩
        exact ⟨ihj k hkj hk, by omega, fun hq => hstop ⟨k, hk, hkj, Or.inr hq⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347242.main := by
  intro h1 h2 p hp j hj _
  exact allPrimeIterates h1 h2 p hp j hj

end OMA.R_oeis_a347242_R1

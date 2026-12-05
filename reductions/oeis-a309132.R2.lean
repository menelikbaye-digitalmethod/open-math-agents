import OMAStatements.S_oeis_a309132
-- Reduction oeis-a309132.R2 of A309132: a(n) is the denominator of F(n) = A027641(n-1)/n + A027642(n-1)/n^2.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R2 of A309132 (the denominator of `num(B_{n-1})/n + den(B_{n-1})/n^2`)

The conjecture `a(n) = 1 ↔ n prime` (`n > 1`) is reduced to Giuga's conjecture in its
Carmichael-Giuga form.

* `main` proves the prime direction (`prime_dir`, taken from reduction R1 of this problem by
  @loopstudioapp) and, for composite `n` with `a(n) = 1`: `n ∣ den B_{n-1}` (`dvd_den_of_a`),
  and by von Staudt-Clausen `den B_{2k}` divides the product of the primes `q` with
  `q - 1 ∣ 2k` (`den_dvd_prod`; for even `n` the Bernoulli number is `0`). Hence `n` is a
  Carmichael number: squarefree with `p - 1 ∣ n - 1` for every prime `p ∣ n`.
* `H1` (a known argument): a Carmichael number with `a(n) = 1` is a Giuga number,
  `p ∣ n / p - 1` for every prime `p ∣ n`. Writing `den B_{n-1} = n E`, `a(n) = 1` means
  `n ∣ num B_{n-1} + E`, and modulo `p ∣ n` von Staudt-Clausen gives
  `num B_{n-1} ≡ -(n/p) E` with `p ∤ E`.
* `H2` (Giuga's conjecture, open since 1950): no composite number is both a Carmichael number
  and a Giuga number.
-/

namespace OMA.R_oeis_a309132_R2

open OMA.S_oeis_a309132 Finset

/-- A Carmichael number `n` with `a(n) = 1` is a Giuga number. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Squarefree n → (∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1)) →
    a n = 1 → ∀ p : ℕ, p.Prime → p ∣ n → p ∣ (n / p - 1)

/-- Giuga's conjecture: no composite `n` is both a Carmichael number and a Giuga number. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Squarefree n →
    ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

/-- Taken from reduction R1 of this problem (`reductions/oeis-a309132.R1.lean`, @loopstudioapp). -/
theorem prime_dir (k : ℕ) (hk : 1 ≤ k) (hp : (2 * k + 1).Prime) : a (2 * k + 1) = 1 := by
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  set s := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hs
  have hps : 2 * k + 1 ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hp, ?_⟩
    simp
  rw [← Finset.add_sum_erase s _ hps] at hI
  set t := s.erase (2 * k + 1) with ht
  have htp : ∀ q ∈ t, q.Prime ∧ q ≠ 2 * k + 1 := by
    intro q hq
    rw [ht, Finset.mem_erase] at hq
    exact ⟨(Finset.mem_filter.mp hq.2).2.1, hq.1⟩
  have hD : (∏ q ∈ t, (q : ℚ)) * ∑ q ∈ t, (1 : ℚ) / q =
      ((∑ q ∈ t, ∏ r ∈ t.erase q, r : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (htp q hq).1.ne_zero
    rw [← Finset.mul_prod_erase t (fun r => (r : ℚ)) hq]
    field_simp
  set x : ℚ := bernoulli (2 * k) with hx
  set M : ℕ := ∑ q ∈ t, ∏ r ∈ t.erase q, r
  set Q : ℕ := ∏ q ∈ t, q with hQdef
  set P : ℕ := 2 * k + 1 with hPdef
  have hpQ : ¬ P ∣ Q := by
    intro h
    rw [hQdef] at h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    exact (htp q hq).2 ((Nat.prime_dvd_prime_iff_eq hp (htp q hq).1).mp hpq).symm
  have hpQZ : ¬ (P : ℤ) ∣ (Q : ℤ) := fun h => hpQ (Int.natCast_dvd_natCast.mp h)
  set U : ℤ := P * Q * I - Q - P * M with hU
  have hxU : x * ((P : ℚ) * Q) = (U : ℚ) := by
    have hB : x = I - 1 / (P : ℚ) - ∑ q ∈ t, (1 : ℚ) / q := by rw [hx, hI]; ring
    have hQc : (Q : ℚ) = ∏ q ∈ t, (q : ℚ) := by rw [hQdef]; push_cast; rfl
    have hP0 : (P : ℚ) ≠ 0 := by positivity
    rw [hB, hU]
    push_cast
    rw [← hD, ← hQc]
    field_simp
  set m : ℤ := x.num
  set d : ℤ := (x.den : ℤ) with hd
  have heq : m * ((P : ℤ) * Q) = U * d := by
    have h1 : (m : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have : (m : ℚ) * ((P : ℚ) * Q) = (U : ℚ) * x.den := by
      rw [h1, ← hxU]; ring
    exact_mod_cast this
  have hpPZ : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpU : ¬ (P : ℤ) ∣ U := by
    intro h
    apply hpQZ
    have : (Q : ℤ) = P * (Q * I - M) - U := by rw [hU]; ring
    rw [this]
    exact dvd_sub (dvd_mul_right _ _) h
  have hpd : (P : ℤ) ∣ d := by
    have : (P : ℤ) ∣ U * d := heq ▸ (Dvd.dvd.mul_left (dvd_mul_right _ _) m)
    rcases hpPZ.dvd_or_dvd this with h | h
    · exact absurd h hpU
    · exact h
  have hcop : IsCoprime d m := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    simpa [hd, Int.gcd] using x.reduced
  have hdPQ : d ∣ (P : ℤ) * Q := by
    have : d ∣ ((P : ℤ) * Q) * m := ⟨U, by rw [mul_comm _ m, heq]; ring⟩
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨d', hd'⟩ := hpd
  have hP0Z : (P : ℤ) ≠ 0 := by positivity
  have hpd' : ¬ (P : ℤ) ∣ d' := by
    rintro ⟨e, he⟩
    apply hpQZ
    rw [hd', he] at hdPQ
    have : (P : ℤ) * (P * e) ∣ P * Q := hdPQ
    have h2 := (mul_dvd_mul_iff_left hP0Z).mp this
    exact (dvd_mul_right _ _).trans h2
  have heq2 : m * Q = U * d' := by
    have : (P : ℤ) * (m * Q) = P * (U * d') := by
      rw [hd'] at heq; linear_combination heq
    exact mul_left_cancel₀ hP0Z this
  have hdiv : (P : ℤ) ∣ m + d' := by
    have : (Q : ℤ) * (m + d') = P * ((Q * I - M) * d') := by
      rw [hU] at heq2; linear_combination heq2
    have h3 : (P : ℤ) ∣ (Q : ℤ) * (m + d') := ⟨_, this⟩
    rcases hpPZ.dvd_or_dvd h3 with h | h
    · exact absurd h hpQZ
    · exact h
  obtain ⟨c, hc⟩ := hdiv
  have hF : F (2 * k + 1) = (c : ℚ) := by
    unfold F
    rw [show 2 * k + 1 - 1 = 2 * k by omega]
    rw [← hx]
    have hdQ : ((x.den : ℕ) : ℚ) = (P : ℚ) * d' := by
      have : ((x.den : ℤ) : ℚ) = ((P * d' : ℤ) : ℚ) := by rw [← hd, hd']
      push_cast at this; exact this
    have hcQ : ((m : ℤ) : ℚ) + (d' : ℚ) = (P : ℚ) * c := by exact_mod_cast hc
    have hP0 : (P : ℚ) ≠ 0 := by positivity
    have hPc : ((2 * k + 1 : ℕ) : ℚ) = (P : ℚ) := rfl
    rw [hPc, hdQ]
    field_simp
    linear_combination hcQ
  unfold a
  rw [hF]
  exact Rat.den_intCast c

/-- `a(n) = 1` forces `n ∣ den B_{n-1}`. -/
lemma dvd_den_of_a (n : ℕ) (hn : 1 < n) (ha : a n = 1) : n ∣ (bernoulli (n - 1)).den := by
  unfold a at ha
  have hz := Rat.coe_int_num_of_den_eq_one ha
  set z := (F n).num
  unfold F at hz
  set B := bernoulli (n - 1)
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have h1 : ((B.num * n + B.den : ℤ) : ℚ) = ((z * n ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hz]
    field_simp
  have h2 : (B.num * n + B.den : ℤ) = z * n ^ 2 := by exact_mod_cast h1
  have h3 : (n : ℤ) ∣ (B.den : ℤ) := ⟨z * n - B.num, by linear_combination h2⟩
  exact_mod_cast h3

/-- von Staudt-Clausen: `den B_{2k}` divides the product of the primes `q` with `q - 1 ∣ 2k`. -/
lemma den_dvd_prod (k : ℕ) :
    (bernoulli (2 * k)).den ∣ ∏ q ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k), q := by
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  set s := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hs
  have hsp : ∀ q ∈ s, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
  have hD : (∏ q ∈ s, (q : ℚ)) * ∑ q ∈ s, (1 : ℚ) / q =
      ((∑ q ∈ s, ∏ r ∈ s.erase q, r : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hsp q hq).ne_zero
    rw [← Finset.mul_prod_erase s (fun r => (r : ℚ)) hq]
    field_simp
  set M : ℕ := ∑ q ∈ s, ∏ r ∈ s.erase q, r
  set Q : ℕ := ∏ q ∈ s, q with hQdef
  have hQc : (Q : ℚ) = ∏ q ∈ s, (q : ℚ) := by rw [hQdef]; push_cast; rfl
  have hQ0 : (Q : ℚ) ≠ 0 := by
    rw [hQc, Finset.prod_ne_zero_iff]
    intro q hq
    exact_mod_cast (hsp q hq).ne_zero
  have hB : bernoulli (2 * k) = ((I * Q - M : ℤ) : ℚ) / ((Q : ℤ) : ℚ) := by
    have e : bernoulli (2 * k) = I - ∑ q ∈ s, (1 : ℚ) / q := by rw [hI]; ring
    rw [e, eq_div_iff (by exact_mod_cast hQ0)]
    push_cast
    rw [sub_mul, mul_comm (∑ q ∈ s, (1 : ℚ) / q), hQc, hD]
  have h := Rat.den_dvd (I * Q - M) Q
  rw [Rat.divInt_eq_div, ← hB] at h
  exact_mod_cast h

/-- A divisor of a product of distinct primes is squarefree. -/
lemma sqf_of_dvd_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (n : ℕ) (h : n ∣ ∏ q ∈ S, q) :
    Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hxx
  have hxp : x.Prime := hx
  have hxS : x ∣ ∏ q ∈ S, q := (Dvd.intro x rfl).trans (hxx.trans h)
  obtain ⟨q, hq, hxq⟩ := (Prime.dvd_finsetProd_iff hx.prime _).mp hxS
  have hxq' : x = q := (Nat.prime_dvd_prime_iff_eq hxp (hS q hq)).mp hxq
  subst hxq'
  rw [← Finset.mul_prod_erase S (fun q => q) hq] at h
  have h2 : x * x ∣ x * ∏ r ∈ S.erase x, r := hxx.trans h
  have h3 : x ∣ ∏ r ∈ S.erase x, r := (Nat.mul_dvd_mul_iff_left hxp.pos).mp h2
  obtain ⟨r, hr, hxr⟩ := (Prime.dvd_finsetProd_iff hx.prime _).mp h3
  have := (Nat.prime_dvd_prime_iff_eq hxp (hS r (Finset.mem_of_mem_erase hr))).mp hxr
  exact (Finset.ne_of_mem_erase hr) this.symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309132.main := by
  intro h1 h2 n hn
  constructor
  · intro ha
    by_contra hnp
    have hdvd := dvd_den_of_a n hn ha
    rcases Nat.even_or_odd n with he | ho
    · have h4 : 4 ≤ n := by
        obtain ⟨j, hj⟩ := he
        by_contra h
        have : n = 2 := by omega
        exact hnp (this ▸ Nat.prime_two)
      have hodd1 : Odd (n - 1) := by obtain ⟨j, hj⟩ := he; exact ⟨j - 1, by omega⟩
      rw [bernoulli_eq_zero_of_odd hodd1 (by omega)] at hdvd
      have : n ∣ 1 := by simpa using hdvd
      have := Nat.le_of_dvd one_pos this
      omega
    · obtain ⟨k, rfl⟩ := ho
      have hk : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hk] at hdvd
      have hQ := hdvd.trans (den_dvd_prod k)
      have hsp : ∀ q ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k), q.Prime :=
        fun q hq => (Finset.mem_filter.mp hq).2.1
      have hsq : Squarefree (2 * k + 1) := sqf_of_dvd_prod _ hsp _ hQ
      have hkor : ∀ p : ℕ, p.Prime → p ∣ 2 * k + 1 → (p - 1) ∣ (2 * k + 1 - 1) := by
        intro p hp hpn
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp (hpn.trans hQ)
        have := (Nat.prime_dvd_prime_iff_eq hp (hsp q hq)).mp hpq
        subst this
        rw [hk]
        exact (Finset.mem_filter.mp hq).2.2
      exact h2 _ hn hnp hsq fun p hp hpn => ⟨hkor p hp hpn, h1 _ hn hnp hsq hkor ha p hp hpn⟩
  · intro hp
    by_cases h2n : n = 2
    · subst h2n
      unfold a F
      norm_num [bernoulli_one]
    · obtain ⟨k, rfl⟩ := hp.odd_of_ne_two h2n
      exact prime_dir k (by omega) hp

end OMA.R_oeis_a309132_R2

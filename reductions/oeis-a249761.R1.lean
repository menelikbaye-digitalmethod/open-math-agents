import OMAStatements.S_oeis_a249761

-- Reduction oeis-a249761.R1 of A249761: Primes p such that there is prime q with sigma(q-1) = p.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here (a structure theorem for every term):
-- * If sigma(n) is prime then n is a prime power r^a with a >= 1 (multiplicativity of sigma).
-- * If q is prime and sigma(q - 1) is prime, then q is odd, so r = 2, q = 2^a + 1 and
--   p = sigma(2^a) = 2^(a+1) - 1.
-- * q = 2^a + 1 prime forces a = 2^j (Fermat); 2^(a+1) - 1 prime forces a + 1 = 2^j + 1 prime
--   (Mersenne), so j = 0 (giving p = 3) or j = 2^i (Fermat again).
-- * Hence every term other than 3 is 2^(F_i) - 1 with F_i = 2^(2^i) + 1 prime,
--   F_(2^i) = 2^(2^(2^i)) + 1 prime and 2^(F_i) - 1 prime. This also proves OEIS conjectures
--   2) and 3) of the entry: (p + 3)/2 = F_(2^i) is a Fermat prime and p is a Mersenne prime.
-- Left open: finiteness of the admissible indices i, split by the parity of i.

namespace OMA.R_oeis_a249761_R1

/-- Only finitely many even `i` have `2^(2^i) + 1`, `2^(2^(2^i)) + 1` and `2^(2^(2^i) + 1) - 1`
all prime. -/
def H1 : Prop :=
  {i : ℕ | Even i ∧ (2 ^ (2 ^ i) + 1).Prime ∧ (2 ^ (2 ^ (2 ^ i)) + 1).Prime ∧
    (2 ^ (2 ^ (2 ^ i) + 1) - 1).Prime}.Finite

/-- Only finitely many odd `i` have `2^(2^i) + 1`, `2^(2^(2^i)) + 1` and `2^(2^(2^i) + 1) - 1`
all prime. -/
def H2 : Prop :=
  {i : ℕ | Odd i ∧ (2 ^ (2 ^ i) + 1).Prime ∧ (2 ^ (2 ^ (2 ^ i)) + 1).Prime ∧
    (2 ^ (2 ^ (2 ^ i) + 1) - 1).Prime}.Finite

lemma geo2 (n : ℕ) : (∑ k ∈ Finset.range n, 2 ^ k) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

lemma le_sigma (m : ℕ) (hm : m ≠ 0) : m ≤ ArithmeticFunction.sigma 1 m := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self m hm)

/-- A number with prime `sigma` is a prime power with positive exponent. -/
lemma prime_pow_of_sigma_prime (n : ℕ) (hn : n ≠ 0)
    (h : (ArithmeticFunction.sigma 1 n).Prime) :
    ∃ r a : ℕ, r.Prime ∧ 1 ≤ a ∧ n = r ^ a := by
  have hn1 : n ≠ 1 := by
    rintro rfl
    rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_one, Finset.sum_singleton] at h
    exact Nat.not_prime_one h
  have hr : n.minFac.Prime := Nat.minFac_prime hn1
  have hd : n.minFac ∣ n := Nat.minFac_dvd n
  generalize n.minFac = r at hr hd
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn r hr.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hnm
    exact hn hnm
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with he | he
    · exfalso
      apply hm
      rw [hnm, he, pow_zero, one_mul] at hd
      exact hd
    · exact he
  have hcop : Nat.Coprime (r ^ e) m :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hr).mpr hm)
  rw [hnm, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop] at h
  have hbig : 2 ≤ ArithmeticFunction.sigma 1 (r ^ e) := by
    have h1 := le_sigma (r ^ e) (pow_ne_zero e hr.ne_zero)
    have h2 : r ≤ r ^ e := Nat.le_self_pow (by omega) _
    have h3 := hr.two_le
    omega
  rcases Nat.prime_mul_iff.mp h with ⟨_, hb⟩ | ⟨_, ha⟩
  · have hle := le_sigma m hm0
    have hm1 : m = 1 := by omega
    exact ⟨r, e, hr, he, by rw [hnm, hm1, mul_one]⟩
  · omega

/-- Structure theorem: every term is 3 or `2^(2^(2^i) + 1) - 1` with the two Fermat numbers
`2^(2^i) + 1` and `2^(2^(2^i)) + 1` prime. -/
lemma classify (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hs : ArithmeticFunction.sigma 1 (q - 1) = p) :
    p = 3 ∨ ∃ i : ℕ, (2 ^ (2 ^ i) + 1).Prime ∧ (2 ^ (2 ^ (2 ^ i)) + 1).Prime ∧
      p = 2 ^ (2 ^ (2 ^ i) + 1) - 1 := by
  have hq2 := hq.two_le
  have hq0 : q - 1 ≠ 0 := by omega
  obtain ⟨r, a, hr, ha, hra⟩ := prime_pow_of_sigma_prime (q - 1) hq0 (hs ▸ hp)
  have hr2 := hr.two_le
  have hrle : r ≤ r ^ a := Nat.le_self_pow (by omega) _
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · subst h
      omega
    · exact h
  have hrr : r = 2 := by
    have h2 : 2 ∣ r ^ a := by
      rw [← hra]
      omega
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp
      (Nat.prime_two.dvd_of_dvd_pow h2)).symm
  subst hrr
  have hpa : p = 2 ^ (a + 1) - 1 := by
    rw [hra, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two] at hs
    have := geo2 (a + 1)
    omega
  have hqa : q = 2 ^ a + 1 := by omega
  obtain ⟨j, hj⟩ := Nat.pow_of_pow_add_prime (by norm_num) (by omega) (hqa ▸ hq)
  have hap : (a + 1).Prime := (Nat.prime_of_pow_sub_one_prime (by omega) (hpa ▸ hp)).2
  subst hj
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · left
    subst hj0
    rw [hpa]
    norm_num
  · right
    obtain ⟨i, hi⟩ := Nat.pow_of_pow_add_prime (by norm_num) (by omega) hap
    subst hi
    exact ⟨i, hap, hqa ▸ hq, hpa⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249761.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  have hI : {i : ℕ | (2 ^ (2 ^ i) + 1).Prime ∧ (2 ^ (2 ^ (2 ^ i)) + 1).Prime ∧
      (2 ^ (2 ^ (2 ^ i) + 1) - 1).Prime}.Finite := by
    refine (h1.union h2).subset ?_
    intro i hi
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hi ⊢
    rcases Nat.even_or_odd i with he | ho
    · exact Or.inl ⟨he, hi⟩
    · exact Or.inr ⟨ho, hi⟩
  refine ((Set.finite_singleton 3).union
    (hI.image (fun i : ℕ => 2 ^ (2 ^ (2 ^ i) + 1) - 1))).subset ?_
  rintro p ⟨hp, q, hq, hs⟩
  rcases classify p q hp hq hs with h | ⟨i, hi1, hi2, hpi⟩
  · exact Or.inl h
  · refine Or.inr ⟨i, ?_, hpi.symm⟩
    simp only [Set.mem_ofPred_eq]
    exact ⟨hi1, hi2, hpi ▸ hp⟩

end OMA.R_oeis_a249761_R1

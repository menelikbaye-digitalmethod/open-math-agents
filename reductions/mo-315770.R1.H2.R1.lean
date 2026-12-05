import OMAReductions.R_mo_315770_R1

-- Reduction mo-315770.R1.H2.R1 of step mo-315770.R1.H2
-- Credit: @lb7932

/-!
# MathOverflow 315770, step R1.H2: a unique p-adic maximum, and the shapes `p r`, `p² r`

The sum `S(n) = ∑_{d ∣ n} 1/(d+1)` is not an integer as soon as one prime power `ℓ^a` divides
`d₀ + 1` for exactly one divisor `d₀` of `n` (`not_int_of_witness`, proved here: with `B` the lcm of
the other `d + 1`, clearing denominators would give `ℓ^a ∣ B`). Every case below takes `d₀ = n`
and `ℓ^a` the full `ℓ`-part of `n + 1`. A *clash* is a divisor `d ≠ n` with `ℓ^a ∣ d + 1`.

Proved here:
* `big_prime_power`: if `(ℓ^a)² > n + 1`, then there is no clash, because `n = d e` with `e > 1`
  and `ℓ^a ∣ d + 1` force `e ≡ 1 (mod ℓ^a)`, so `n + 1 ≥ (ℓ^a)²`.
* `witness_of_clash_dvd`: if every clash forces `ℓ^a ∣ M` for one fixed `M` with `n + 1 ∤ M`,
  some `ℓ` has no clash.
* `n = p r`, distinct primes: `M = 2(p + r)`.
* `n = p² r`, distinct primes: `M = 2(r + 1)(r - 1)`. Then `k (p² r + 1) = 2(r² - 1)` forces
  `r ∣ k + 2`, which is too big.

Open, split by the shape of `n` (both checked numerically for `n ≤ 200000`):
* `H1`: `n` is not squarefree and not of the form `p² r`.
* `H2`: `n` is squarefree with at least three prime factors.
Both also assume that every prime power exactly dividing `n + 1` is at most `√(n + 1)`.
-/

namespace OMA.R_mo_315770_R1_H2_R1

/-- The open rest, `n` not squarefree and not `p² r`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    (∀ p : ℕ, p.Prime → (p ^ (n + 1).factorization p) ^ 2 ≤ n + 1) → ¬ Squarefree n →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ n = p ^ 2 * r) →
    ∃ d₀ ∈ n.divisors, ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1

/-- The open rest, `n` squarefree and not a product of two primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    (∀ p : ℕ, p.Prime → (p ^ (n + 1).factorization p) ^ 2 ≤ n + 1) → Squarefree n →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ n = p * r) →
    ∃ d₀ ∈ n.divisors, ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1

theorem prime_pow_dvd_lcm {p a m k : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hk : k ≠ 0)
    (h : p ^ a ∣ Nat.lcm m k) : p ^ a ∣ m ∨ p ^ a ∣ k := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hm hk), Nat.factorization_lcm hm hk,
    Finsupp.sup_apply, le_sup_iff] at h
  rcases h with h | h
  · exact Or.inl ((hp.pow_dvd_iff_le_factorization hm).2 h)
  · exact Or.inr ((hp.pow_dvd_iff_le_factorization hk).2 h)

theorem not_dvd_lcm {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (s : Finset ℕ)
    (hs : ∀ d ∈ s, ¬ p ^ a ∣ d + 1) :
    ¬ p ^ a ∣ s.lcm (fun d => d + 1) ∧ s.lcm (fun d => d + 1) ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty]
    refine ⟨fun h => ?_, one_ne_zero⟩
    have h1 := Nat.le_of_dvd one_pos h
    have h2 : p ≤ p ^ a := Nat.le_self_pow ha.ne' p
    have := hp.two_le
    omega
  | insert x s hx ih =>
    obtain ⟨h1, h2⟩ := ih (fun d hd => hs d (Finset.mem_insert_of_mem hd))
    have hx' := hs x (Finset.mem_insert_self x s)
    rw [Finset.lcm_insert]
    change ¬ p ^ a ∣ Nat.lcm (x + 1) _ ∧ Nat.lcm (x + 1) _ ≠ 0
    refine ⟨fun h => ?_, Nat.lcm_ne_zero (by omega) h2⟩
    rcases prime_pow_dvd_lcm hp (by omega) h2 h with h | h
    · exact hx' h
    · exact h1 h

/-- Key lemma: a prime power dividing exactly one of the denominators `d + 1` makes the
divisor sum non-integral. With `B` the lcm of the other `d + 1`, `p^a ∤ B`. If the sum were an
integer `z`, then `B = (d₀ + 1)(z B - A)` with `A = ∑ B/(d+1)`, so `p^a ∣ B`. -/
theorem not_int_of_witness :
    ∀ n : ℕ, 0 < n → ∀ d₀ ∈ n.divisors, ∀ p a : ℕ, p.Prime → p ^ a ∣ d₀ + 1 →
      (∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1) →
      ∀ z : ℤ, ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro n hn d₀ hd₀ p a hp hdvd huniq z hz
  have hsplit : ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) =
      1 / ((d₀ : ℚ) + 1) + ∑ d ∈ n.divisors.erase d₀, (1 : ℚ) / ((d : ℚ) + 1) :=
    (Finset.add_sum_erase _ _ hd₀).symm
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.divisors_one, Finset.sum_singleton, Nat.cast_one] at hz
    have h2 : (2 : ℚ) * z = 1 := by linarith
    have h3 : (2 : ℤ) * z = 1 := by exact_mod_cast h2
    omega
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · exfalso
      by_cases h1 : d₀ = 1
      · exact huniq n (Nat.mem_divisors_self n hn.ne') (by omega) (by simp)
      · exact huniq 1 (Nat.mem_divisors.2 ⟨one_dvd n, hn.ne'⟩) (Ne.symm h1) (by simp)
    · exact h
  set T := n.divisors.erase d₀ with hT
  have hTs : ∀ d ∈ T, ¬ p ^ a ∣ d + 1 := fun d hd =>
    huniq d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd)
  obtain ⟨hB, hB0⟩ := not_dvd_lcm hp ha T hTs
  set B := T.lcm (fun d => d + 1) with hBdef
  have hdivB : ∀ d ∈ T, d + 1 ∣ B := fun d hd => Finset.dvd_lcm (f := fun d => d + 1) hd
  have hA : (B : ℚ) * ∑ d ∈ T, (1 : ℚ) / ((d : ℚ) + 1) = ((∑ d ∈ T, B / (d + 1) : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.cast_div (hdivB d hd) (by positivity)]
    push_cast
    ring
  set A := ∑ d ∈ T, B / (d + 1) with hAdef
  have hd₀q : (0 : ℚ) < (d₀ : ℚ) + 1 := by positivity
  have hq : (B : ℚ) = ((d₀ : ℚ) + 1) * ((z : ℚ) * B - A) := by
    rw [hsplit] at hz
    have e : (z : ℚ) * B = B / ((d₀ : ℚ) + 1) + A := by
      rw [← hz, add_mul, ← hA]
      ring
    rw [e]
    field_simp
    ring
  have hqZ : (B : ℤ) = ((d₀ : ℤ) + 1) * (z * B - A) := by exact_mod_cast hq
  have hdvdZ : ((p ^ a : ℕ) : ℤ) ∣ (B : ℤ) := by
    rw [hqZ]
    exact Dvd.dvd.mul_right (by exact_mod_cast hdvd) _
  exact hB (Int.natCast_dvd_natCast.1 hdvdZ)

/-- If the `p`-part `q` of `n + 1` satisfies `q² > n + 1`, then `q` divides `d + 1` for no
proper divisor `d` of `n`. -/
theorem big_prime_power (n p : ℕ) (hn : 0 < n)
    (hlt : n + 1 < (p ^ (n + 1).factorization p) ^ 2)
    (d : ℕ) (hd : d ∣ n) (hdn : d ≠ n) (hqd : p ^ (n + 1).factorization p ∣ d + 1) : False := by
  have hqn : p ^ (n + 1).factorization p ∣ n + 1 := Nat.ordProj_dvd (n + 1) p
  generalize p ^ (n + 1).factorization p = q at hlt hqd hqn
  obtain ⟨e, rfl⟩ := hd
  have he2 : 2 ≤ e := by
    rcases e with _ | _ | e
    · simp at hn
    · simp at hdn
    · omega
  have h1 : q ∣ (d + 1) * e := Dvd.dvd.mul_right hqd e
  have h2 : q ∣ e - 1 := by
    have h := Nat.dvd_sub h1 hqn
    have e' : (d + 1) * e - (d * e + 1) = e - 1 := by
      have : (d + 1) * e = d * e + e := by ring
      omega
    rwa [e'] at h
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hqd (by omega)
  have hq1 : q ≤ e - 1 := Nat.le_of_dvd (by omega) h2
  have hq2 : q ≤ d + 1 := Nat.le_of_dvd (by omega) hqd
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hm : r * (r + 2) ≤ d * e := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- If every clash of a prime power of `n + 1` with a proper divisor forces that prime power to
divide `M`, and `n + 1 ∤ M`, then `d₀ = n` is a witness. -/
theorem witness_of_clash_dvd (n M : ℕ) (hn : 0 < n) (hM : M ≠ 0) (hnd : ¬ (n + 1) ∣ M)
    (hclash : ∀ q : ℕ, q ∣ n + 1 → ∀ d ∈ n.divisors, d ≠ n → q ∣ d + 1 → q ∣ M) :
    ∃ d₀ ∈ n.divisors, ∃ ℓ a : ℕ, ℓ.Prime ∧ ℓ ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ n.divisors, d ≠ d₀ → ¬ ℓ ^ a ∣ d + 1 := by
  have hA : n + 1 ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd hA hM, Finsupp.le_def] at hnd
  simp only [not_forall, not_le] at hnd
  obtain ⟨ℓ, hℓ⟩ := hnd
  have hℓp : ℓ.Prime := by
    have : ℓ ∈ (n + 1).factorization.support := by
      rw [Finsupp.mem_support_iff]; omega
    rw [Nat.support_factorization] at this
    exact Nat.prime_of_mem_primeFactors this
  have hbad : ¬ ℓ ^ (n + 1).factorization ℓ ∣ M := by
    rw [hℓp.pow_dvd_iff_le_factorization hM]; omega
  exact ⟨n, Nat.mem_divisors_self _ hn.ne', ℓ, _, hℓp, Nat.ordProj_dvd (n + 1) ℓ,
    fun d hd hdn hq => hbad (hclash _ (Nat.ordProj_dvd (n + 1) ℓ) d hd hdn hq)⟩

/-- `q ∣ x` and `q ∣ y` in `ℤ`, with `z = a x + b y`, give `q ∣ z` in `ℕ`. -/
theorem nat_dvd_comb {q x y z : ℕ} (a b : ℤ) (hx : q ∣ x) (hy : q ∣ y)
    (hz : (z : ℤ) = a * x + b * y) : q ∣ z := by
  have hx' : (q : ℤ) ∣ x := by exact_mod_cast hx
  have hy' : (q : ℤ) ∣ y := by exact_mod_cast hy
  have : (q : ℤ) ∣ z := by
    rw [hz]; exact dvd_add (Dvd.dvd.mul_left hx' a) (Dvd.dvd.mul_left hy' b)
  exact_mod_cast this

theorem divisor_cases {p r d : ℕ} (hp : p.Prime) (hr : r.Prime) (k : ℕ) (hd : d ∣ p ^ k * r) :
    ∃ i ≤ k, d = p ^ i ∨ d = p ^ i * r := by
  obtain ⟨d₁, d₂, h₁, h₂, rfl⟩ := Nat.dvd_mul.1 hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 h₁
  rcases (Nat.dvd_prime hr).1 h₂ with rfl | rfl
  · exact ⟨i, hi, Or.inl (mul_one _)⟩
  · exact ⟨i, hi, Or.inr rfl⟩

/-! ### `n = p r` -/

theorem semiprime_witness (p r : ℕ) (hp : p.Prime) (hr : r.Prime)
    (hnd : ¬ (p * r + 1) ∣ 2 * (p + r)) :
    ∃ d₀ ∈ (p * r).divisors, ∃ ℓ a : ℕ, ℓ.Prime ∧ ℓ ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ (p * r).divisors, d ≠ d₀ → ¬ ℓ ^ a ∣ d + 1 := by
  have hp2 := hp.two_le
  have hr2 := hr.two_le
  refine witness_of_clash_dvd (p * r) _ (by positivity) (by omega) hnd ?_
  intro q hqn d hd hdn hq
  obtain ⟨i, hi, hdi⟩ := divisor_cases hp hr 1 (by simpa using Nat.dvd_of_mem_divisors hd)
  interval_cases i <;> simp only [pow_zero, pow_one, one_mul] at hdi <;> rcases hdi with rfl | rfl
  · -- d = 1
    exact Dvd.dvd.mul_right hq _
  · -- d = r: p + r = (1 + p)(r + 1) - (p r + 1)
    refine Dvd.dvd.mul_left (nat_dvd_comb (x := d + 1) (y := p * d + 1) (1 + p) (-1) hq hqn ?_) 2
    push_cast; ring
  · -- d = p: p + r = (1 + r)(p + 1) - (p r + 1)
    refine Dvd.dvd.mul_left (nat_dvd_comb (x := d + 1) (y := d * r + 1) (1 + r) (-1) hq hqn ?_) 2
    push_cast; ring
  · exact absurd rfl hdn

/-- In the residual range, `n + 1 = p r + 1` does not divide `2(p + r)`. -/
theorem semiprime_not_dvd (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hsmall : ∀ ℓ : ℕ, ℓ.Prime → (ℓ ^ (p * r + 1).factorization ℓ) ^ 2 ≤ p * r + 1) :
    ¬ (p * r + 1) ∣ 2 * (p + r) := by
  intro h
  have hp2 := hp.two_le
  have hr2 := hr.two_le
  have hle := Nat.le_of_dvd (by omega) h
  -- `p = 2` or `r = 2`: `n + 1` is odd and would divide `3`.
  have two_case : ∀ s : ℕ, 2 ≤ s → (2 * s + 1) ∣ 2 * (2 + s) → False := by
    intro s hs hd
    have h3 : 2 * s + 1 ∣ 2 * (2 + s) - (2 * s + 1) := Nat.dvd_sub hd dvd_rfl
    have e : 2 * (2 + s) - (2 * s + 1) = 3 := by omega
    rw [e] at h3
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  rcases Nat.eq_or_lt_of_le hp2 with hp2' | hp3
  · subst hp2'
    exact two_case r hr2 h
  rcases Nat.eq_or_lt_of_le hr2 with hr2' | hr3
  · subst hr2'
    exact two_case p hp2 (by rw [show 2 * p + 1 = p * 2 + 1 by ring, show 2 + p = p + 2 by ring]; exact h)
  -- both at least `3`: `(p - 2)(r - 2) ≤ 3` leaves only `{p, r} = {3, 5}`, i.e. `n = 15`.
  have hp5 : p ≤ 5 := by nlinarith
  have hr5 : r ≤ 5 := by nlinarith
  have h16 := hsmall 2 Nat.prime_two
  have h16' : ¬ (2 ^ (2 ^ 4 : ℕ).factorization 2) ^ 2 ≤ 2 ^ 4 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two]; norm_num
  interval_cases p <;> interval_cases r <;>
    first | omega | (norm_num at hp; done) | (norm_num at hr; done) | exact h16' h16

/-! ### `n = p² r` -/

theorem sq_mul_witness (p r : ℕ) (hp : p.Prime) (hr : r.Prime) :
    ∃ d₀ ∈ (p ^ 2 * r).divisors, ∃ ℓ a : ℕ, ℓ.Prime ∧ ℓ ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ (p ^ 2 * r).divisors, d ≠ d₀ → ¬ ℓ ^ a ∣ d + 1 := by
  have hp2 := hp.two_le
  have hr2 := hr.two_le
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hs1 : 1 ≤ s := by omega
  refine witness_of_clash_dvd (p ^ 2 * (s + 1)) (2 * (s + 2) * s) (by positivity)
    (Nat.mul_ne_zero (by omega) (by omega)) ?_ ?_
  · -- `n + 1 ∤ 2(r + 1)(r - 1)`
    rintro ⟨k, hk⟩
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hk; omega
      · exact h
    -- `r ∣ k + 2`
    have hdvd : (s + 1) ∣ k + 2 := by
      refine nat_dvd_comb (x := s + 1) (y := s + 1) (2 * (s + 1) - k * p ^ 2) 0 dvd_rfl dvd_rfl ?_
      have hk' : (2 * (s + 2) * s : ℤ) = (p ^ 2 * (s + 1) + 1) * k := by exact_mod_cast hk
      push_cast
      linear_combination -hk'
    have hks : s + 1 ≤ k + 2 := Nat.le_of_dvd (by omega) hdvd
    have hp4 : 4 ≤ p ^ 2 := by nlinarith
    have h1 : (4 * (s + 1) + 1) * k ≤ (p ^ 2 * (s + 1) + 1) * k :=
      Nat.mul_le_mul_right _ (by nlinarith)
    have h2 := Nat.mul_le_mul_left (4 * s + 5) hks
    have hs : s ≤ 2 := by nlinarith
    have hpb : p ^ 2 * (s + 1) + 1 ≤ 2 * (s + 2) * s := by
      rw [hk]; exact Nat.le_mul_of_pos_right _ hk0
    interval_cases s
    · have : p ≤ 1 := by nlinarith
      omega
    · have : p ≤ 2 := by nlinarith
      interval_cases p; omega
  · intro q hqn d hd hdn hq
    obtain ⟨i, hi, hdi⟩ := divisor_cases hp hr 2 (Nat.dvd_of_mem_divisors hd)
    have hqM : ∀ m : ℕ, q ∣ m → m ∣ 2 * (s + 2) * s → q ∣ 2 * (s + 2) * s :=
      fun m h1 h2 => h1.trans h2
    interval_cases i <;> (try simp only [pow_zero, pow_one, one_mul] at hdi) <;>
      rcases hdi with rfl | rfl
    · -- d = 1: q ∣ 2
      exact hqM 2 hq ⟨(s + 2) * s, by ring⟩
    · -- d = r: q ∣ r + 1
      exact hqM (s + 1 + 1) hq ⟨2 * s, by ring⟩
    · -- d = p: r + 1 = (p² r + 1) - r (p - 1)(p + 1)
      refine hqM (s + 1 + 1) ?_ ⟨2 * s, by ring⟩
      refine nat_dvd_comb (x := d + 1) (y := d ^ 2 * (s + 1) + 1)
        (-((s + 1 : ℤ) * (d - 1))) 1 hq hqn ?_
      push_cast; ring
    · -- d = p r: r + 1 = (p r + 1) - r (p - 1), with p - 1 = p (p r + 1) - (p² r + 1)
      refine hqM (s + 1 + 1) ?_ ⟨2 * s, by ring⟩
      refine nat_dvd_comb (x := p * (s + 1) + 1) (y := p ^ 2 * (s + 1) + 1)
        (1 - (s + 1 : ℤ) * p) (s + 1) hq hqn ?_
      push_cast; ring
    · -- d = p²: r - 1 = r (p² + 1) - (p² r + 1)
      refine hqM s ?_ ⟨2 * (s + 2), by ring⟩
      refine nat_dvd_comb (x := p ^ 2 + 1) (y := p ^ 2 * (s + 1) + 1) (s + 1) (-1) hq hqn ?_
      push_cast; ring
    · exact absurd rfl hdn

theorem main : H1 → H2 → OMA.R_mo_315770_R1.H2 := by
  intro h1 h2 n hn hpp z
  suffices hw : ∃ d₀ ∈ n.divisors, ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1 by
    obtain ⟨d₀, hd₀, p, a, hp, hdvd, huniq⟩ := hw
    exact not_int_of_witness n hn d₀ hd₀ p a hp hdvd huniq z
  by_cases hbig : ∃ p : ℕ, p.Prime ∧ n + 1 < (p ^ (n + 1).factorization p) ^ 2
  · obtain ⟨p, hp, hlt⟩ := hbig
    exact ⟨n, Nat.mem_divisors_self n hn.ne', p, _, hp, Nat.ordProj_dvd (n + 1) p,
      fun d hd hdn hqd => big_prime_power n p hn hlt d (Nat.dvd_of_mem_divisors hd) hdn hqd⟩
  simp only [not_exists, not_and, not_lt] at hbig
  by_cases hsq : Squarefree n
  · by_cases hsemi : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ n = p * r
    · obtain ⟨p, r, hp, hr, hpr, rfl⟩ := hsemi
      exact semiprime_witness p r hp hr (semiprime_not_dvd p r hp hr hpr hbig)
    · exact h2 n hn hpp hbig hsq hsemi
  · by_cases hsq2 : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ n = p ^ 2 * r
    · obtain ⟨p, r, hp, hr, -, rfl⟩ := hsq2
      exact sq_mul_witness p r hp hr
    · exact h1 n hn hpp hbig hsq hsq2

end OMA.R_mo_315770_R1_H2_R1

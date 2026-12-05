import OMAStatements.S_oeis_a336687

/-!
Songjia Ren, Proof of a Conjecture in A336687 (2026), Theorem 1.
https://oeis.org/A336687/a336687.pdf

The proof bounds the fixed points before checking a finite range, as in Ren.
The bounds here follow from prime powers and multiplicativity. The finite
check enumerates pairs of divisor counts and verifies them by trial division.
-/

namespace OMA.A336687

open scoped BigOperators

private theorem cube_growth (k a b p : ℕ) (ha : 0 < a)
    (hab : a * (k + 2) ≤ b * (k + 1)) (hbp : b ^ 3 ≤ p * a ^ 3) :
    (k + 2) ^ 3 ≤ p * (k + 1) ^ 3 := by
  have h := Nat.pow_le_pow_left hab 3
  simp only [Nat.mul_pow] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a ^ 3 from Nat.pow_pos ha)
  calc
    a ^ 3 * (k + 2) ^ 3 ≤ b ^ 3 * (k + 1) ^ 3 := h
    _ ≤ (p * a ^ 3) * (k + 1) ^ 3 := Nat.mul_le_mul_right _ hbp
    _ = a ^ 3 * (p * (k + 1) ^ 3) := by ac_rfl

private theorem cube_bound_of_growth (p c d cutoff : ℕ)
    (hbase : ∀ k ≤ cutoff, d * (k + 1) ^ 3 ≤ c * p ^ k)
    (hstep : ∀ k ≥ cutoff, (k + 2) ^ 3 ≤ p * (k + 1) ^ 3) :
    ∀ k, d * (k + 1) ^ 3 ≤ c * p ^ k := by
  intro k
  induction k with
  | zero => exact hbase 0 (Nat.zero_le _)
  | succ k ih =>
    by_cases hk : k + 1 ≤ cutoff
    · exact hbase (k + 1) hk
    · calc
        d * (k + 1 + 1) ^ 3 ≤ d * (p * (k + 1) ^ 3) :=
          Nat.mul_le_mul_left d (hstep k (by omega))
        _ = p * (d * (k + 1) ^ 3) := by ac_rfl
        _ ≤ p * (c * p ^ k) := Nat.mul_le_mul_left p ih
        _ = c * p ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- The four exceptional prime-power factors in the cubed divisor bound. -/
private def divisorCubeWeight (p : ℕ) : ℚ :=
  if p = 2 then 8 else if p = 3 then 3 else if p = 5 then 8 / 5
  else if p = 7 then 8 / 7 else 1

private theorem divisorCubeWeight_ge_one (p : ℕ) : 1 ≤ divisorCubeWeight p := by
  unfold divisorCubeWeight
  split
  · norm_num
  split
  · norm_num
  split
  · norm_num
  split <;> norm_num

private theorem prime_power_divisor_cube (p e : ℕ) (hp : p.Prime) :
    ((e + 1 : ℕ) : ℚ) ^ 3 ≤ divisorCubeWeight p * (p : ℚ) ^ e := by
  by_cases h2 : p = 2
  · subst p
    change ((e + 1 : ℕ) : ℚ) ^ 3 ≤ 8 * (2 : ℚ) ^ e
    have h := cube_bound_of_growth 2 8 1 3
      (by
        intro k hk
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> decide)
      (fun k hk => cube_growth k 4 5 2 (by decide) (by omega) (by decide)) e
    exact_mod_cast (by simpa only [one_mul] using h : (e + 1) ^ 3 ≤ 8 * 2 ^ e)
  by_cases h3 : p = 3
  · subst p
    change ((e + 1 : ℕ) : ℚ) ^ 3 ≤ 3 * (3 : ℚ) ^ e
    have h := cube_bound_of_growth 3 3 1 2
      (by
        intro k hk
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;> decide)
      (fun k hk => cube_growth k 3 4 3 (by decide) (by omega) (by decide)) e
    exact_mod_cast (by simpa only [one_mul] using h : (e + 1) ^ 3 ≤ 3 * 3 ^ e)
  by_cases h5 : p = 5
  · subst p
    change ((e + 1 : ℕ) : ℚ) ^ 3 ≤ (8 / 5 : ℚ) * (5 : ℚ) ^ e
    rw [div_mul_eq_mul_div₀, le_div_iff₀ (by decide : (0 : ℚ) < 5), mul_comm _ (5 : ℚ)]
    exact_mod_cast (cube_bound_of_growth 5 8 5 1
      (by
        intro k hk
        have hcases : k = 0 ∨ k = 1 := by omega
        rcases hcases with rfl | rfl <;> decide)
      (fun k hk => cube_growth k 2 3 5 (by decide) (by omega) (by decide)) e)
  by_cases h7 : p = 7
  · subst p
    change ((e + 1 : ℕ) : ℚ) ^ 3 ≤ (8 / 7 : ℚ) * (7 : ℚ) ^ e
    rw [div_mul_eq_mul_div₀, le_div_iff₀ (by decide : (0 : ℚ) < 7), mul_comm _ (7 : ℚ)]
    exact_mod_cast (cube_bound_of_growth 7 8 7 1
      (by
        intro k hk
        have hcases : k = 0 ∨ k = 1 := by omega
        rcases hcases with rfl | rfl <;> decide)
      (fun k hk => cube_growth k 2 3 7 (by decide) (by omega) (by decide)) e)
  have hp8 : 8 ≤ p := by
    by_contra h
    have hp2 := hp.two_le
    have hor : p = 4 ∨ p = 6 := by omega
    rcases hor with rfl | rfl
    · exact (by decide : ¬ Nat.Prime 4) hp
    · exact (by decide : ¬ Nat.Prime 6) hp
  have h := cube_bound_of_growth p 1 1 0
    (by
      intro k hk
      have hk0 : k = 0 := by omega
      subst k
      simp)
    (fun k _ => cube_growth k 1 2 p (by decide) (by omega) (by simpa using hp8)) e
  simp only [divisorCubeWeight, h2, h3, h5, h7, if_false, one_mul]
  exact_mod_cast (by simpa only [one_mul] using h : (e + 1) ^ 3 ≤ p ^ e)

private theorem prod_divisorCubeWeight_le (s : Finset ℕ) :
    (∏ p ∈ s, divisorCubeWeight p) ≤ 44 := by
  let small : Finset ℕ := {2, 3, 5, 7}
  calc
    (∏ p ∈ s, divisorCubeWeight p) =
        ∏ p ∈ s.filter (· ∈ small), divisorCubeWeight p := by
      symm
      apply Finset.prod_filter_of_ne
      intro p _ hp
      by_contra hmem
      have h2 : p ≠ 2 := fun h => hmem (by simp [small, h])
      have h3 : p ≠ 3 := fun h => hmem (by simp [small, h])
      have h5 : p ≠ 5 := fun h => hmem (by simp [small, h])
      have h7 : p ≠ 7 := fun h => hmem (by simp [small, h])
      exact hp (by simp [divisorCubeWeight, h2, h3, h5, h7])
    _ ≤ ∏ p ∈ small, divisorCubeWeight p :=
      Finset.prod_le_prod_of_subset_of_one_le
        (fun _ hp => (Finset.mem_filter.mp hp).2)
        (fun p _ => zero_le_one.trans (divisorCubeWeight_ge_one p))
        (fun p _ _ => divisorCubeWeight_ge_one p)
    _ ≤ 44 := by norm_num [small, divisorCubeWeight, Finset.prod_insert]

/-- The divisor-count bound follows by multiplying the prime-power bounds. -/
theorem divisor_count_cube_le (n : ℕ) (hn : 0 < n) :
    n.divisors.card ^ 3 ≤ 44 * n := by
  have hpow := Nat.prod_primeFactors_pow_factorization hn.ne'
  have hbound : (n.divisors.card : ℚ) ^ 3 ≤ 44 * (n : ℚ) := calc
    (n.divisors.card : ℚ) ^ 3 =
        ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℚ) ^ 3 := by
      rw [Nat.card_divisors hn.ne', Nat.cast_prod, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, divisorCubeWeight p * (p : ℚ) ^ n.factorization p :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp =>
        prime_power_divisor_cube p (n.factorization p) (Nat.prime_of_mem_primeFactors hp))
    _ = (∏ p ∈ n.primeFactors, divisorCubeWeight p) * (n : ℚ) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      simp only [← Nat.cast_pow, ← Nat.cast_prod, ← hpow]
    _ ≤ 44 * (n : ℚ) :=
      mul_le_mul_of_nonneg_right (prod_divisorCubeWeight_le _) (by positivity)
  exact_mod_cast hbound

end OMA.A336687

namespace OMA.FixedPoints336687

open ArithmeticFunction
open scoped BigOperators

-- The geometric series is bounded by B/A times its last term.
private theorem sigma_prime_pow_linear {p A B : ℕ} (hp : p.Prime)
    (hfirst : A ≤ B) (hstep : B + A * p ≤ B * p) (a : ℕ) :
    A * sigma 1 (p ^ a) ≤ B * p ^ a := by
  rw [sigma_one_apply_prime_pow hp]
  induction a with
  | zero => simpa using hfirst
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    calc
      A * (∑ j ∈ Finset.range (a + 1), p ^ j) + A * p ^ (a + 1)
          ≤ B * p ^ a + A * p ^ (a + 1) := Nat.add_le_add_right ih _
      _ = (B + A * p) * p ^ a := by rw [Nat.add_mul, pow_succ]; ac_rfl
      _ ≤ (B * p) * p ^ a := Nat.mul_le_mul_right _ hstep
      _ = B * p ^ (a + 1) := by rw [pow_succ]; ac_rfl

private theorem raise_sigma_bound {A B s x C : ℕ} (hA : 0 < A)
    (hs : A * s ≤ B * x) (hC : B ^ 6 ≤ A ^ 6 * C * x) :
    s ^ 6 ≤ C * x ^ 7 := by
  have hpower := Nat.pow_le_pow_left hs 6
  simp only [Nat.mul_pow] at hpower
  refine Nat.le_of_mul_le_mul_left (c := A ^ 6) ?_ (Nat.pow_pos hA)
  calc
    A ^ 6 * s ^ 6 ≤ B ^ 6 * x ^ 6 := hpower
    _ ≤ (A ^ 6 * C * x) * x ^ 6 := Nat.mul_le_mul_right _ hC
    _ = A ^ 6 * (C * x ^ 7) := by rw [show x ^ 7 = x * x ^ 6 from pow_succ' x 6]; ac_rfl

private theorem sigma_prime_pow_six_le {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (sigma 1 (p ^ a)) ^ 6 ≤
      ((if p = 2 then 8 else 1) * (if p = 3 then 2 else 1)) * (p ^ a) ^ 7 := by
  by_cases htwo : p = 2
  · subst p
    change (sigma 1 (2 ^ a)) ^ 6 ≤ 8 * (2 ^ a) ^ 7
    by_cases ha : a < 3
    · have hsmall : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases hsmall with rfl | rfl | rfl <;>
        decide
    · have hx : 8 ≤ 2 ^ a := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 3 ≤ a)
      exact raise_sigma_bound (C := 8) (by decide : 0 < 1)
        (sigma_prime_pow_linear hp (A := 1) (B := 2) (by decide) (by decide) a)
        (by omega)
  by_cases hthree : p = 3
  · subst p
    change (sigma 1 (3 ^ a)) ^ 6 ≤ 2 * (3 ^ a) ^ 7
    by_cases ha : a < 2
    · have hsmall : a = 0 ∨ a = 1 := by omega
      rcases hsmall with rfl | rfl <;>
        decide
    · have hx : 9 ≤ 3 ^ a := Nat.pow_le_pow_right (n := 3) (by decide) (by omega : 2 ≤ a)
      exact raise_sigma_bound (C := 2) (by decide : 0 < 2)
        (sigma_prime_pow_linear hp (A := 2) (B := 3) (by decide) (by decide) a)
        (by omega)
  simp only [if_neg htwo, if_neg hthree, one_mul]
  cases a with
  | zero => simp
  | succ a =>
    have hp5 : 5 ≤ p := by
      have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
      have hp2 := hp.two_le
      omega
    have hx : 5 ≤ p ^ (a + 1) := hp5.trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ a + 1 by omega))
    simpa only [one_mul] using
      raise_sigma_bound (C := 1) (by decide : 0 < 4)
        (sigma_prime_pow_linear hp (A := 4) (B := 5) (by decide) (by omega) (a + 1))
        (by omega)

/-- Prime-power bounds for the sum of divisors, with the denominator cleared. -/
theorem sigma_six_le (n : ℕ) (hn : 0 < n) : (sigma 1 n) ^ 6 ≤ 16 * n ^ 7 := by
  let c2 (p : ℕ) : ℕ := if p = 2 then 8 else 1
  let c3 (p : ℕ) : ℕ := if p = 3 then 2 else 1
  have hc2 : (∏ p ∈ n.primeFactors, c2 p) ≤ 8 := by
    unfold c2
    rw [Finset.prod_ite_eq']
    split <;> decide
  have hc3 : (∏ p ∈ n.primeFactors, c3 p) ≤ 2 := by
    unfold c3
    rw [Finset.prod_ite_eq']
    split <;> decide
  have hσ : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn.ne'
  calc
    (sigma 1 n) ^ 6 = ∏ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p)) ^ 6 := by
      rw [Finset.prod_pow, hσ]
    _ ≤ ∏ p ∈ n.primeFactors, (c2 p * c3 p) * (p ^ n.factorization p) ^ 7 :=
      Finset.prod_le_prod' fun p hp => sigma_prime_pow_six_le (Nat.prime_of_mem_primeFactors hp) _
    _ = ((∏ p ∈ n.primeFactors, c2 p) * (∏ p ∈ n.primeFactors, c3 p)) * n ^ 7 := by
      simp only [Finset.prod_mul_distrib, Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization hn.ne']
    _ ≤ 16 * n ^ 7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hc2 hc3)

end OMA.FixedPoints336687

namespace A336687

open Finset

/-- Trial division written with structural fuel for kernel reduction. The tests
follow Mathlib's `Nat.minFacAux` (Apache-2.0). -/
def scanOdd (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel + 1, k =>
    if n < k * k then n
    else if k ∣ n then k
    else scanOdd n fuel (k + 2)

theorem scanOdd_eq (n fuel k : ℕ) (h : n < (k + 2 * fuel) * (k + 2 * fuel)) :
    scanOdd n fuel k = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero =>
    have hk : n < k * k := by simpa using h
    rw [scanOdd, Nat.minFacAux, if_pos hk]
  | succ fuel ih =>
    rw [scanOdd, Nat.minFacAux]
    by_cases hk : n < k * k
    · simp only [if_pos hk]
    · simp only [if_neg hk]
      by_cases hd : k ∣ n
      · simp only [if_pos hd]
      · simp only [if_neg hd]
        apply ih
        simpa only [show k + 2 + 2 * fuel = k + 2 * (fuel + 1) by omega] using h

def factorStep (n : ℕ) : ℕ := if 2 ∣ n then 2 else scanOdd n n 3

theorem factorStep_eq (n : ℕ) : factorStep n = n.minFac := by
  unfold factorStep Nat.minFac
  split
  · rfl
  · apply scanOdd_eq
    exact (show n < 3 + 2 * n by omega).trans_le (Nat.le_mul_self _)

/-- The prime factor list computed by iterated trial division. -/
def factorListFuel : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n =>
    if n ≤ 1 then []
    else
      let p := factorStep n
      p :: factorListFuel fuel (n / p)

theorem factorListFuel_eq (fuel n : ℕ) (hn : n ≤ fuel + 1) :
    factorListFuel fuel n = n.primeFactorsList := by
  induction fuel generalizing n with
  | zero =>
    rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp [factorListFuel]
  | succ fuel ih =>
    cases n with
    | zero => simp [factorListFuel]
    | succ n =>
      cases n with
      | zero => simp [factorListFuel]
      | succ k =>
        have hlt : k + 2 > 1 := by omega
        rw [factorListFuel, if_neg (Nat.not_le_of_gt hlt), factorStep_eq,
          Nat.primeFactorsList]
        have hquot : (k + 2) / (k + 2).minFac ≤ fuel + 1 := by
          have hsmall := Nat.factors_lemma (k := k)
          omega
        exact congrArg _ (ih _ hquot)

def factorList (n : ℕ) : List ℕ := factorListFuel n n

theorem factorList_eq (n : ℕ) : factorList n = n.primeFactorsList :=
  factorListFuel_eq n n (Nat.le_succ n)

/-- Count divisors from the multiplicities of the primes in the factor list. -/
def fastTau (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    let ps := factorList n
    ∏ p ∈ ps.toFinset, (ps.count p + 1)

/-- Sum divisors by multiplying the short geometric sums at the prime factors. -/
def fastSigma (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    let ps := factorList n
    ∏ p ∈ ps.toFinset, ∑ i ∈ range (ps.count p + 1), p ^ i

theorem fastTau_eq (n : ℕ) : fastTau n = n.divisors.card := by
  by_cases hn : n = 0
  · simp [fastTau, hn]
  · simp only [fastTau, if_neg hn, factorList_eq, Nat.primeFactorsList_count_eq,
      Nat.primeFactors, Nat.card_divisors hn]

theorem fastSigma_eq (n : ℕ) : fastSigma n = ArithmeticFunction.sigma 1 n := by
  by_cases hn : n = 0
  · simp [fastSigma, hn]
  · simp only [fastSigma, if_neg hn, factorList_eq, Nat.primeFactorsList_count_eq, Nat.primeFactors,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, mul_one]

/-- Count divisors of a product using the factor lists of the two inputs. -/
def fastTauMul (u v : ℕ) : ℕ :=
  if u = 0 ∨ v = 0 then 0 else
    let ps := factorList u ++ factorList v
    ∏ p ∈ ps.toFinset, (ps.count p + 1)

theorem fastTauMul_eq (u v : ℕ) : fastTauMul u v = (u * v).divisors.card := by
  by_cases h : u = 0 ∨ v = 0
  · rcases h with h | h <;> simp [fastTauMul, h]
  · have hu : u ≠ 0 := fun he => h (Or.inl he)
    have hv : v ≠ 0 := fun he => h (Or.inr he)
    have hp := Nat.perm_primeFactorsList_mul hu hv
    have hs := List.toFinset_eq_of_perm _ _ hp
    rw [← fastTau_eq, fastTauMul, if_neg h, fastTau, if_neg (Nat.mul_ne_zero hu hv)]
    simp only [factorList_eq]
    refine Finset.prod_congr hs.symm ?_
    intro p _
    rw [List.perm_iff_count.mp hp p]

end A336687

namespace A336687

open ArithmeticFunction

/-- The two prime-power estimates bound the divisor count of every fixed point.
They also relate the two divisor counts through the sum of divisors of the first. -/
theorem fixedRestrictions {m : ℕ} (hm : 0 < m)
    (hfixed : m = (sigma 1 m).divisors.card * sigma 1 m.divisors.card) :
    let t := m.divisors.card
    let u := (sigma 1 m).divisors.card
    let z := sigma 1 t
    0 < t ∧ t ≤ 536 ∧ 0 < u ∧ t ^ 3 ≤ 44 * (u * z) ∧
      u ^ 11 ≤ 44 ^ 6 * 16 * z ^ 7 := by
  let s := sigma 1 m
  let t := m.divisors.card
  let u := s.divisors.card
  let z := sigma 1 t
  change m = u * z at hfixed
  change 0 < t ∧ t ≤ 536 ∧ 0 < u ∧ t ^ 3 ≤ 44 * (u * z) ∧
    u ^ 11 ≤ 44 ^ 6 * 16 * z ^ 7
  have hs : 0 < s := sigma_pos_iff.mpr hm
  have ht : 0 < t := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
  have hu : 0 < u := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hs.ne'⟩
  have ht3 : t ^ 3 ≤ 44 * m := OMA.A336687.divisor_count_cube_le m hm
  have hu3 : u ^ 3 ≤ 44 * s := OMA.A336687.divisor_count_cube_le s hs
  have hs6 : s ^ 6 ≤ 16 * m ^ 7 := OMA.FixedPoints336687.sigma_six_le m hm
  have hz6 : z ^ 6 ≤ 16 * t ^ 7 := OMA.FixedPoints336687.sigma_six_le t ht
  have hu18 : u ^ 18 ≤ (44 ^ 6 * 16) * m ^ 7 := calc
    u ^ 18 = (u ^ 3) ^ 6 := by rw [← pow_mul]
    _ ≤ (44 * s) ^ 6 := Nat.pow_le_pow_left hu3 6
    _ ≤ (44 ^ 6 * 16) * m ^ 7 := by
      rw [mul_pow, mul_assoc]
      exact Nat.mul_le_mul_left _ hs6
  have hz18 : z ^ 18 ≤ (16 ^ 3 * 44 ^ 7) * m ^ 7 := calc
    z ^ 18 = (z ^ 6) ^ 3 := by rw [← pow_mul]
    _ ≤ (16 * t ^ 7) ^ 3 := Nat.pow_le_pow_left hz6 3
    _ = 16 ^ 3 * (t ^ 3) ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 16 ^ 3 * (44 * m) ^ 7 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht3 7)
    _ = (16 ^ 3 * 44 ^ 7) * m ^ 7 := by rw [mul_pow, mul_assoc]
  have hm18 : m ^ 18 ≤ m ^ 14 * (44 ^ 13 * 16 ^ 4) := calc
    m ^ 18 = u ^ 18 * z ^ 18 := by rw [hfixed, mul_pow]
    _ ≤ ((44 ^ 6 * 16) * m ^ 7) * ((16 ^ 3 * 44 ^ 7) * m ^ 7) :=
      Nat.mul_le_mul hu18 hz18
    _ = m ^ 14 * (44 ^ 13 * 16 ^ 4) := by ring
  have hm4 : m ^ 4 ≤ 44 ^ 13 * 16 ^ 4 := by
    refine Nat.le_of_mul_le_mul_left (c := m ^ 14) ?_ (Nat.pow_pos hm)
    simpa only [← pow_add] using hm18
  have hmcap : m ≤ 3510275 := by
    by_cases h : m ≤ 3510275
    · exact h
    · have hpow := Nat.pow_le_pow_left (show 3510276 ≤ m by omega) 4
      exact False.elim ((by decide : ¬ (3510276 : ℕ) ^ 4 ≤ 44 ^ 13 * 16 ^ 4)
        (hpow.trans hm4))
  have htcap : t ≤ 536 := by
    by_cases h : t ≤ 536
    · exact h
    · have hpow := Nat.pow_le_pow_left (show 537 ≤ t by omega) 3
      exact False.elim ((by decide : ¬ (537 : ℕ) ^ 3 ≤ 44 * 3510275)
        (hpow.trans (ht3.trans (Nat.mul_le_mul_left 44 hmcap))))
  refine ⟨ht, htcap, hu, hfixed ▸ ht3, ?_⟩
  refine Nat.le_of_mul_le_mul_left (c := u ^ 7) ?_ (Nat.pow_pos hu)
  calc
    u ^ 7 * u ^ 11 = u ^ 18 := by rw [← pow_add]
    _ ≤ (44 ^ 6 * 16) * m ^ 7 := hu18
    _ = u ^ 7 * (44 ^ 6 * 16 * z ^ 7) := by rw [hfixed, mul_pow]; ring

end A336687

namespace A336687

-- Take twelve bisection steps on [0, 4096]. The row check certifies that
-- the resulting lower endpoint is an upper bound for the candidate u.
private def eleventhRootAux (target : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid ^ 11 ≤ target then eleventhRootAux target fuel mid hi
    else eleventhRootAux target fuel lo mid

private def rowBound (z : ℕ) : ℕ := 44 ^ 6 * 16 * z ^ 7

private def upperCandidate (z : ℕ) : ℕ := eleventhRootAux (rowBound z) 12 0 4096

private def lowerCandidate (t z : ℕ) : ℕ := max 1 (t ^ 3 / (44 * z))

-- Check the divisor count before evaluating the more expensive sum of divisors.
private def verifyCandidate (t z u : ℕ) : Bool :=
  if fastTauMul u z = t then
    let n := u * z
    if fastTau (fastSigma n) = u then decide (n = 1 ∨ n = 468 ∨ n = 3240)
    else true
  else true

private def verifyRow (t : ℕ) : Bool :=
  let z := fastSigma t
  let lo := lowerCandidate t z
  let hi := upperCandidate z
  decide (rowBound z < (hi + 1) ^ 11) &&
    (List.range' lo (hi + 1 - lo)).all (verifyCandidate t z)

-- Partition the candidate rows so each kernel calculation has a small working set.
private theorem certificateRows1 :
    (List.range' 1 16).all verifyRow = true := by
  decide +kernel

private theorem certificateRows17 :
    (List.range' 17 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows25 :
    (List.range' 25 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows33 :
    (List.range' 33 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows41 :
    (List.range' 41 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows49 :
    (List.range' 49 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows57 :
    (List.range' 57 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows65 :
    (List.range' 65 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows73 :
    (List.range' 73 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows81 :
    (List.range' 81 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows89 :
    (List.range' 89 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows97 :
    (List.range' 97 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows105 :
    (List.range' 105 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows113 :
    (List.range' 113 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows121 :
    (List.range' 121 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows129 :
    (List.range' 129 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows137 :
    (List.range' 137 8).all verifyRow = true := by
  decide +kernel

private theorem certificateRows145 :
    (List.range' 145 16).all verifyRow = true := by
  decide +kernel

private theorem certificateRows161 :
    (List.range' 161 16).all verifyRow = true := by
  decide +kernel

private theorem certificateRows177 :
    (List.range' 177 16).all verifyRow = true := by
  decide +kernel

private theorem certificateRows193 :
    (List.range' 193 24).all verifyRow = true := by
  decide +kernel

private theorem certificateRows217 :
    (List.range' 217 40).all verifyRow = true := by
  decide +kernel

private theorem certificateRows257 :
    (List.range' 257 280).all verifyRow = true := by
  decide +kernel

private theorem appendCertificate {start count count' : ℕ}
    (first : (List.range' start count).all verifyRow = true)
    (next : (List.range' (start + count) count').all verifyRow = true) :
    (List.range' start (count + count')).all verifyRow = true := by
  rw [← List.range'_append, List.all_append, Nat.one_mul, first, next]
  rfl

private theorem fixedPointCertificate : (List.range' 1 536).all verifyRow = true := by
  have upTo16 := certificateRows1
  have upTo24 := appendCertificate upTo16 certificateRows17
  have upTo32 := appendCertificate upTo24 certificateRows25
  have upTo40 := appendCertificate upTo32 certificateRows33
  have upTo48 := appendCertificate upTo40 certificateRows41
  have upTo56 := appendCertificate upTo48 certificateRows49
  have upTo64 := appendCertificate upTo56 certificateRows57
  have upTo72 := appendCertificate upTo64 certificateRows65
  have upTo80 := appendCertificate upTo72 certificateRows73
  have upTo88 := appendCertificate upTo80 certificateRows81
  have upTo96 := appendCertificate upTo88 certificateRows89
  have upTo104 := appendCertificate upTo96 certificateRows97
  have upTo112 := appendCertificate upTo104 certificateRows105
  have upTo120 := appendCertificate upTo112 certificateRows113
  have upTo128 := appendCertificate upTo120 certificateRows121
  have upTo136 := appendCertificate upTo128 certificateRows129
  have upTo144 := appendCertificate upTo136 certificateRows137
  have upTo160 := appendCertificate upTo144 certificateRows145
  have upTo176 := appendCertificate upTo160 certificateRows161
  have upTo192 := appendCertificate upTo176 certificateRows177
  have upTo216 := appendCertificate upTo192 certificateRows193
  have upTo256 := appendCertificate upTo216 certificateRows217
  have upTo536 := appendCertificate upTo256 certificateRows257
  exact upTo536

theorem fixedPointOfCertificate {t u : ℕ}
    (ht : 1 ≤ t) (ht' : t ≤ 536) (hu : 1 ≤ u)
    (hlow : t ^ 3 ≤ 44 * (u * fastSigma t))
    (hhigh : u ^ 11 ≤ 44 ^ 6 * 16 * (fastSigma t) ^ 7)
    (hcount : fastTauMul u (fastSigma t) = t)
    (hvalue : fastTau (fastSigma (u * fastSigma t)) = u) :
    u * fastSigma t = 1 ∨ u * fastSigma t = 468 ∨ u * fastSigma t = 3240 := by
  let z := fastSigma t
  let lo := lowerCandidate t z
  let hi := upperCandidate z
  have hrowmem : t ∈ List.range' 1 536 := by
    apply List.mem_range'.2
    refine ⟨t - 1, by omega, ?_⟩
    simp only [Nat.one_mul]
    omega
  have hrow : verifyRow t = true := List.all_eq_true.mp fixedPointCertificate t hrowmem
  unfold verifyRow at hrow
  dsimp only at hrow
  obtain ⟨hbound, hcandidates⟩ := Bool.and_eq_true_iff.mp hrow
  have hpow : rowBound z < (hi + 1) ^ 11 := of_decide_eq_true hbound
  have hlu : lo ≤ u := by
    refine Nat.max_le.mpr ⟨hu, Nat.div_le_of_le_mul ?_⟩
    simpa [z, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hlow
  have huh : u ≤ hi := by
    apply Nat.le_of_not_lt
    intro h
    have hle : (hi + 1) ^ 11 ≤ u ^ 11 := Nat.pow_le_pow_left (by omega) 11
    have hhigh' : u ^ 11 ≤ rowBound z := hhigh
    exact (Nat.not_le_of_gt hpow) (Nat.le_trans hle hhigh')
  have humem : u ∈ List.range' lo (hi + 1 - lo) := by
    apply List.mem_range'.2
    refine ⟨u - lo, by omega, ?_⟩
    simp only [Nat.one_mul]
    omega
  have hc : verifyCandidate t z u = true :=
    List.all_eq_true.mp hcandidates u humem
  change fastTauMul u z = t at hcount
  change fastTau (fastSigma (u * z)) = u at hvalue
  simpa [verifyCandidate, hcount, hvalue] using hc

end A336687

open ArithmeticFunction A336687 in
theorem OMA.solution : type_of% @OMA.S_oeis_a336687.main := by
  intro m hm
  constructor
  · intro hfixed
    let t := m.divisors.card
    let u := (sigma 1 m).divisors.card
    have hmul : m = u * fastSigma t := by
      simpa only [fastSigma_eq] using hfixed
    obtain ⟨ht, htcap, hu, hlow, hhigh⟩ := fixedRestrictions (by omega : 0 < m) hfixed
    have hcount : fastTauMul u (fastSigma t) = t := by
      rw [fastTauMul_eq, ← hmul]
    have hvalue : fastTau (fastSigma (u * fastSigma t)) = u := by
      rw [← hmul, fastTau_eq, fastSigma_eq]
    have hlow' : t ^ 3 ≤ 44 * (u * fastSigma t) := by
      simpa only [fastSigma_eq] using hlow
    have hhigh' : u ^ 11 ≤ 44 ^ 6 * 16 * (fastSigma t) ^ 7 := by
      simpa only [fastSigma_eq] using hhigh
    rw [hmul]
    exact fixedPointOfCertificate ht htcap hu hlow' hhigh' hcount hvalue
  · rintro (rfl | rfl | rfl)
    all_goals simp only [← fastTau_eq, ← fastSigma_eq]
    all_goals decide +kernel

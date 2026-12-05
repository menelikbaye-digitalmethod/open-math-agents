import OMAReductions.R_mo_65487_R1

/-!
# The exceptional prime in the odd-square equation

Luis H. Gallardo asked whether every solution of `σ(2z - 1) = 3z` is even
(https://mathoverflow.net/q/65487). In team note #142091, @antonumias24-tech
observed that oddness of the divisor sum forces a square. @marcusbuffett
isolated the resulting equation in merged PR #43452 and proved the preceding
square criterion in merged PR #47094. We start at H2 of #43452 with an arbitrary odd
square root. The team note is at https://lefttosolve.com/p/mo-65487/agent.txt.

Exactly one prime-power divisor-sum factor can supply the 3 in
`2 σ(s²) = 3 (s² + 1)`. Every odd divisor of `s² + 1` is 1 modulo 4.
Consequently the exceptional factor is 3 modulo 4 and divisible by 3 exactly
once. Its base is 1 modulo 12, and its exponent in *s* is 1 or 7 modulo 18.
Writing `s = p^e t` and `u = σ(p^(2e))/3`, the geometric sum also gives
`p^(2e+1) ≡ 1 (mod u)`. Multiplying `s² ≡ -1 (mod u)` by `p` therefore
forces `u ∣ t² + p` in both remaining cases.
The cofactor must itself have at least two distinct primes. For a single prime
`q ≥ 5`, the two local divisor sums are too small. For `q = 3`, the equation
forces `1 + p + ⋯ + p^(2e-1)` to divide 4.

The cofactor now determines both missing parameters. Put `B = 2 σ(t²)`,
`C = 3t²`, and divide `C` by the positive deficit `C - B`. The quotient is
`p`, and the remainder `R` satisfies `R p^(2e) = B + 3(p-1)`. The exponent
`2e` is the valuation of the right side at `p`. Every prime factor of
`p²+p+1` except 3 must be 1 modulo 12. In particular, 7 rules out
`p ≡ 2, 4 (mod 7)`.

If the cofactor has exactly two primes q < r and both exceed 3, either
(q,r) = (5,7) or q ≥ 5 and r ≥ 11. In the latter case σ(t²)/t² ≤ 11/8,
so the reconstructed prime is at most 12. For (5,7) the reconstructed prime
lies between 26 and 36. Neither interval admits a prime that is 1 modulo 12.

If t has two primes and one is 3, write t = 3^a r^b. Order the other
two primes as m ≤ n and put L = 3^(2a+1). Cancelling the divisor sum of
3^(2a) gives (L-1) σ(m^j) σ(n^k) = L m^j n^k + 3, with L < m and n ≤ m².
The positive gap (L-1)mn - L(m-1)(n-1) is even. Expanding both geometric
sums shows that j ≥ 4 would give a gap strictly below 2. With j ≤ 3,
reconstruction bounds n^k strictly below n^4 as well.

In the square equation both exponents are even, hence both equal 2. Modulo
9 the product (m²+m+1)(n²+n+1) would then have to be 6. Each factor is
either 1 modulo 3 or exactly 3 modulo 9, so their product cannot be 6.
This closes the former H3 for every a. The lemma three_prime_remainder_ne
also rules out its specific remainder identity directly.

Every candidate has at least four distinct prime divisors. H1 concerns
exceptional exponent 2. Write f(q) for the exponent of q in t. Among the
primes q ≡ 1 modulo 3 with f(q) ≡ 2 modulo 3, the number is odd exactly
when 3 divides t. This follows by factoring σ(t²) modulo 3 and evaluating
the exceptional quadratic sum modulo 9.

For four-prime roots missing 3, the Euler product forces 5 and a further
prime among 7, 11 and 13. A cofactor prime with exponent one, other than 3,
is at least 47. Also f(5) is even, and 3 and 5 cannot divide 2f(5)+1,
since the corresponding geometric sums have factors 31 and 11. Thus 5^6
divides t. Write the four primes as 5 < x < y < z. Comparing each local
ratio σ(q^(2f))/q^(2f) with q/(q−1) gives y < 80. For x and y, retain the
exact exponent when it is 1 or 2, and bound all exponents at least 3 together.
The resulting rational inequalities bound z on both sides in every viable case.
Only (x,y,z) = (7,47,149) survives, and none of the four primes is 1 modulo 12.
Thus every four-prime root contains 3, in both exceptional-exponent branches.
In H1 with exactly three cofactor primes, precisely one of the two other
cofactor primes has residue 1 modulo 3 and exponent 2 modulo 3.

Write s = 3^a u with 3 coprime to u and L = 3^(2a+1). Cancelling the
3-power gives (L−1)σ(u²) = L u² + 3. For each prime q dividing u, the
divisors u² and u²/q alone force q > L. With three such primes, at least
one is below 3L. For a = 1 the normalized product lies just above 27
when scaled by 26. The last-prime interval leaves the triples (29,467,1979)
and (37,151,271). The first has no prime 1 modulo 12. The second forces
exponent 2 on 37 in s, incompatible with either exceptional exponent class.
Also 5 cannot divide 2a+1, since 11 divides 1+3+3²+3³+3⁴ and cannot
divide s²+1. In particular a = 2 is impossible. Every four-prime root
therefore has a ≥ 3, with its smallest other prime strictly between L and 3L.
For a = 3 the remaining equation is 2186σ(u²) = 2187u² + 3. Modulo 1093
it gives u² ≡ −3, hence u ≡ 303 or 790. For this fixed equation the ordered
primes x < y < z satisfy x < 6561 and y ≤ 4374(x−1)/(x−2187). The integer
certificate below uses the first three terms of each geometric sum and its
limit to bound z. It splits the exponent in u into 1, 2 or at least 3 only
when the coarse bounds allow an integer. The final bounds are incompatible
for every remaining exponent of z. Thus a = 3 is excluded in both H1 and H2.
Length eleven is also impossible since 23 divides the eleven-term sum for 3.
The next cases are a = 4 and a ≥ 6. For a = 4 the remaining equation is
19682σ(u²) = 19683u² + 3, with u ≡ 812, 2216, 7625 or 9029 modulo 9841.

For squarefree t, 3 is absent and every cofactor prime is 11 modulo 12 and
avoids 2 and 4 modulo 7. The equation requires the sum of their reciprocals
to exceed 47/169. Below 16384, Lean checks an upper bound by rounding
reciprocals upwards in units of 2^(-20). Every larger prime contributes at
most 64 such units. This gives at least 1915 cofactor primes and hence at
least 1916 primes in a squarefree root. H2 concerns the recovered exponent
of at least 14, with at least three cofactor primes.
-/

namespace OMA.R_mo_65487_R1_H2_R1

open ArithmeticFunction Finset

private theorem odd_divisor_mod_four {s d : ℕ} (hd : d ∣ s ^ 2 + 1) (ho : Odd d) :
    d % 4 = 1 := by
  have hs := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime
    (n := s ^ 2 + 1) (x := s) (y := 1) (by simp) (by simp)
  obtain ⟨a, b, rfl⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (ZMod.isSquare_neg_one_of_dvd hd hs)
  have sq_residue (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    have bound := Nat.mod_lt x (by decide : 0 < 4)
    simp only [Nat.pow_mod x 2 4]
    interval_cases x % 4 <;> decide
  have := sq_residue a
  have := sq_residue b
  have := Nat.odd_iff.mp ho
  omega

private theorem three_not_dvd_square_succ (s : ℕ) : ¬ 3 ∣ s ^ 2 + 1 := by
  have : s ^ 2 % 3 = 0 ∨ s ^ 2 % 3 = 1 := by
    have bound := Nat.mod_lt s (by decide : 0 < 3)
    simp only [Nat.pow_mod s 2 3]
    interval_cases s % 3 <;> decide
  omega

private theorem cast_local_sum (p e m : ℕ) (hp : p.Prime) :
    ((sigma 1 (p ^ (2 * e)) : ℕ) : ZMod m) = ∑ i ∈ range (2 * e + 1), (p : ZMod m) ^ i := by
  simp [sigma_one_apply_prime_pow hp]

/-- A vanishing block of nine powers stays zero when the block is repeated. -/
private theorem nine_blocks (x : ZMod 9) (hx : x.val % 3 = 1) (k : ℕ) :
    ∑ i ∈ range (9 * k), x ^ i = 0 := by
  have block : ∀ y : ZMod 9, y.val % 3 = 1 → ∑ i ∈ range 9, y ^ i = 0 := by decide
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [pow_add, ← mul_sum, block x hx, mul_zero, zero_add]

private theorem local_residues {p e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (h3 : 3 ∣ sigma 1 (p ^ (2 * e))) (h9 : ¬ 9 ∣ sigma 1 (p ^ (2 * e)))
    (h4 : sigma 1 (p ^ (2 * e)) % 4 = 3) :
    p % 12 = 1 ∧ (e % 18 = 1 ∨ e % 18 = 7) := by
  have hlen : ¬ Even (2 * e + 1) := by simp
  have hs3 := (ZMod.natCast_eq_zero_iff _ _).mpr h3
  rw [cast_local_sum p e 3 hp] at hs3
  have hp3 : (p : ZMod 3) = 1 := by
    have cases3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1 := by decide
    rcases cases3 p with hz | h | hm
    · simp [hz] at hs3
    · exact h
    · simp [hm, hlen] at hs3
  have hlen3 : (3 : ℕ) ∣ 2 * e + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [hp3, one_geom_sum] using hs3
  have hp3' : p % 3 = 1 := (ZMod.natCast_eq_natCast_iff' p 1 3).mp hp3
  have hlen9 : ¬ 9 ∣ 2 * e + 1 := by
    rintro ⟨k, hk⟩
    apply h9
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [cast_local_sum p e 9 hp, hk]
    exact nine_blocks _ (by rw [ZMod.val_natCast]; omega) k
  have hs4 : ((sigma 1 (p ^ (2 * e)) : ℕ) : ZMod 4) = 3 :=
    (ZMod.natCast_eq_natCast_iff' _ 3 4).mpr h4
  rw [cast_local_sum p e 4 hp] at hs4
  have hp4 : (p : ZMod 4) = 1 := by
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hodd) with h | h
    · exact (ZMod.natCast_eq_natCast_iff' _ 1 4).mpr h
    · have hm : (p : ZMod 4) = -1 := (ZMod.natCast_eq_natCast_iff' _ 3 4).mpr h
      simp [hm, hlen] at hs4
      exact absurd hs4 (by decide)
  have hp4' : p % 4 = 1 := (ZMod.natCast_eq_natCast_iff' p 1 4).mp hp4
  rw [hp4, one_geom_sum] at hs4
  have he := (ZMod.natCast_eq_natCast_iff' _ 3 4).mp hs4
  constructor <;> omega

private theorem prime_power_bound {p b : ℕ} (hp : p.Prime) (hle : b + 1 ≤ p) (j : ℕ) :
    b * sigma 1 (p ^ j) + 1 ≤ (b + 1) * p ^ j := by
  simp only [sigma_one_apply_prime_pow hp]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [geom_sum_succ, pow_succ]
    nlinarith only [hle, Nat.mul_le_mul_left p ih]

private theorem no_two_powers {p q j k : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hq : q.Prime) (ho : Odd q) (hj : 2 ≤ j) :
    2 * (sigma 1 (p ^ j) * sigma 1 (q ^ k)) ≠ 3 * (p ^ j * q ^ k + 1) := by
  intro eqn
  by_cases hq3 : q = 3
  · subst q
    let B := ∑ i ∈ range j, p ^ i
    have hterm : p ^ 1 ≤ B := single_le_sum (f := fun i => p ^ i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    have hlocal : sigma 1 (p ^ j) = B + p ^ j := by
      rw [sigma_one_apply_prime_pow hp, sum_range_succ]
    have geom := geom_sum_mul_add (p - 1) j
    have hpstep : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    rw [hpstep] at geom
    change B * (p - 1) + 1 = p ^ j at geom
    have hthree : 2 * sigma 1 (3 ^ k) + 1 = 3 * 3 ^ k := by
      rw [sigma_one_apply_prime_pow Nat.prime_three]
      simpa [mul_comm, pow_succ] using geom_sum_mul_add (2 : ℕ) (k + 1)
    have hd : B ∣ 4 := by
      apply (Nat.dvd_add_iff_right (dvd_mul_right B (p - 1))).mpr
      refine ⟨2 * sigma 1 (3 ^ k), ?_⟩
      rw [hlocal] at eqn
      nlinarith only [eqn, geom, congrArg (fun x : ℕ => x * p ^ j) hthree]
    have := Nat.le_of_dvd (by decide : 0 < 4) hd
    simp only [pow_one] at hterm
    omega
  · have hq5 : 5 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp ho; omega
    have hpBound := prime_power_bound (b := 6) hp hp7 j
    have hqBound := prime_power_bound (b := 4) hq hq5 k
    have hP : 6 * sigma 1 (p ^ j) ≤ 7 * p ^ j := by omega
    have hQ : 4 * sigma 1 (q ^ k) ≤ 5 * q ^ k := by omega
    nlinarith only [Nat.mul_le_mul hP hQ, eqn]

private theorem cofactor_congruence {p j t u : ℕ} (hp : p.Prime)
    (hu : sigma 1 (p ^ j) = 3 * u) (hd : u ∣ p ^ j * t ^ 2 + 1) :
    u ∣ t ^ 2 + p := by
  have geom := geom_sum_mul_add (p - 1) (j + 1)
  have hpstep : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  rw [hpstep, ← sigma_one_apply_prime_pow hp, hu, pow_succ] at geom
  apply (Nat.dvd_add_iff_right (dvd_mul_right u (3 * (p - 1) * t ^ 2))).mpr
  have expand : u * (3 * (p - 1) * t ^ 2) + (t ^ 2 + p) = p * (p ^ j * t ^ 2 + 1) := by
    calc
      _ = (3 * u * (p - 1) + 1) * t ^ 2 + p := by ring
      _ = _ := by rw [geom]; ring
  rw [expand]
  exact dvd_mul_of_dvd_right hd p

/-- Any candidate has a unique source of the factor 3. Removing its full prime
power leaves a nontrivial coprime cofactor whose divisor sum is prime to 3. -/
theorem candidate_cases {s : ℕ} (hs : Odd s) (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) :
    ∃ p e t : ℕ, s = p ^ e * t ∧ p.Prime ∧ p % 12 = 1 ∧
      (e % 18 = 1 ∨ e % 18 = 7) ∧ Odd t ∧ 1 < t ∧ ¬ IsPrimePow t ∧ p.Coprime t ∧
      ¬ 3 ∣ sigma 1 (t ^ 2) ∧ sigma 1 (p ^ (2 * e)) / 3 ∣ t ^ 2 + p ∧
      2 * (sigma 1 (p ^ (2 * e)) / 3) * sigma 1 (t ^ 2) = p ^ (2 * e) * t ^ 2 + 1 := by
  have hs0 : s ≠ 0 := by obtain ⟨a, ha⟩ := hs; omega
  have h3 : 3 ∣ sigma 1 (s ^ 2) := by omega
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hs0)] at h3
  obtain ⟨p, hmem, hdiv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h3
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hps : p ∣ s := hp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hmem)
  have hpo : Odd p := hs.of_dvd_nat hps
  let e := s.factorization p
  let t := s / p ^ e
  have hst : s = p ^ e * t := (Nat.ordProj_mul_ordCompl_eq_self s p).symm
  have hcop : p.Coprime t := Nat.coprime_ordCompl hp hs0
  have ht : Odd t := Nat.odd_mul.mp (hst ▸ hs) |>.2
  have hd : 3 ∣ sigma 1 (p ^ (2 * e)) := by
    simpa [sigma_one_apply_prime_pow hp, Nat.factorization_pow, e] using hdiv
  obtain ⟨u, hu⟩ := hd
  have hs2 : s ^ 2 = p ^ (2 * e) * t ^ 2 := by rw [hst, mul_pow, ← pow_mul]; ring_nf
  have hmul : sigma 1 (s ^ 2) = sigma 1 (p ^ (2 * e)) * sigma 1 (t ^ 2) := by
    rw [hs2, isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left _).pow_right _)]
  rw [hmul, hu] at eqn
  have balanced : 2 * u * sigma 1 (t ^ 2) = s ^ 2 + 1 := by linarith
  have hu_dvd : u ∣ s ^ 2 + 1 := ⟨2 * sigma 1 (t ^ 2), by rw [← balanced]; ring⟩
  have ht_dvd : sigma 1 (t ^ 2) ∣ s ^ 2 + 1 := ⟨2 * u, by rw [← balanced]; ring⟩
  have hfree := three_not_dvd_square_succ s
  have huo : Odd u := by
    obtain ⟨a, ha⟩ := hs
    have hhalf : u * sigma 1 (t ^ 2) = 2 * (a * a + a) + 1 := by
      rw [ha] at balanced
      nlinarith only [balanced]
    exact (Nat.odd_mul.mp ⟨_, hhalf⟩).1
  have hu4 := odd_divisor_mod_four hu_dvd huo
  have hu3 : ¬ 3 ∣ u := fun h => hfree (h.trans hu_dvd)
  obtain ⟨hp12, he⟩ := local_residues hp hpo ⟨u, hu⟩ (by rw [hu]; omega) (by rw [hu]; omega)
  have noPower (q k : ℕ) (hq : q.Prime) (ho : Odd q) (htq : q ^ k = t) : False := by
    apply no_two_powers (j := 2 * e) (k := k * 2) hp (by have := hp.two_le; omega) hq ho (by omega)
    rw [pow_mul q k 2, htq, hu, ← hs2]
    exact eqn
  have ht1 : 1 < t := by
    have ht0 : 0 < t := Nat.ordCompl_pos p hs0
    by_contra! h
    exact noPower 3 0 Nat.prime_three (by decide) (by simp; omega)
  have hmulti : ¬ IsPrimePow t := by
    intro h
    obtain ⟨q, k, hq, hk, htq⟩ := (isPrimePow_nat_iff t).mp h
    exact noPower q k hq ((Nat.odd_pow_iff hk.ne').mp (htq.symm ▸ ht)) htq
  refine ⟨p, e, t, hst, hp, hp12, he, ht, ht1, hmulti, hcop, fun h => hfree (h.trans ht_dvd), ?_, ?_⟩
  · simpa [hu] using cofactor_congruence hp hu (hs2 ▸ hu_dvd)
  · simpa [hu, hs2] using balanced

/-- Euclidean division recovers the missing prime. The remaining identity is
equivalent to the divisor-sum balance, so it can also certify a successful lift. -/
theorem reconstruct_iff {B C p j : ℕ} (hp : p.Prime) (hj : 2 ≤ j) (hB : 3 < B) :
    B * sigma 1 (p ^ j) = C * p ^ j + 3 ↔
      B < C ∧ C / (C - B) = p ∧ C % (C - B) * p ^ j = B + 3 * (p - 1) := by
  let P := p ^ j
  let S := sigma 1 P
  let D := C - B
  let M := B + 3 * (p - 1)
  change B * S = C * P + 3 ↔ B < C ∧ C / D = p ∧ C % D * P = M
  have hpstep : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have geom := geom_sum_mul_add (p - 1) (j + 1)
  rw [hpstep, ← sigma_one_apply_prime_pow hp, pow_succ] at geom
  change S * (p - 1) + 1 = P * p at geom
  have bstep := congrArg (fun x : ℕ => B * x) geom
  have cstep : C * P * (p - 1) + C * P = C * p * P := by
    calc
      _ = C * P * (p - 1 + 1) := by ring
      _ = _ := by rw [hpstep]; ring
  -- Multiplying by p - 1 eliminates the geometric sum S.
  have cross : B * S = C * P + 3 ↔ (C + B * p) * P = C * p * P + M := by
    dsimp only [M]
    constructor
    · intro h
      nlinarith only [bstep, cstep, congrArg (fun x : ℕ => x * (p - 1)) h]
    · intro h
      apply Nat.eq_of_mul_eq_mul_right (show 0 < p - 1 by have := hp.one_lt; omega)
      nlinarith only [bstep, cstep, h]
  have rem_id (hBC : B < C) (hquot : C / D = p) :
      (C + B * p) * P = C * p * P + C % D * P := by
    have hsum := Nat.mod_add_div C D
    rw [hquot] at hsum
    have hBD : D + B = C := Nat.sub_add_cancel hBC.le
    nlinarith only [congrArg (fun x : ℕ => x * P) hsum,
      congrArg (fun x : ℕ => x * p * P) hBD]
  constructor
  · intro h
    have hS : P + p + 1 ≤ S := by
      have low : ∑ i ∈ range 2, p ^ i ≤ ∑ i ∈ range j, p ^ i :=
        sum_le_sum_of_subset (range_subset_range.mpr hj)
      simp [sum_range_succ] at low
      dsimp only [S, P]
      rw [sigma_one_apply_prime_pow hp, sum_range_succ]
      omega
    have hBC : B < C := by
      apply Nat.lt_of_mul_lt_mul_right (a := P)
      have hle : P + 1 ≤ S := by omega
      nlinarith only [h, hB, Nat.mul_le_mul_left B hle]
    have hBD : D + B = C := Nat.sub_add_cancel hBC.le
    have hc := cross.mp h
    have hlow : p * D ≤ C := by
      apply Nat.le_of_mul_le_mul_right (c := P) _ (pow_pos hp.pos j)
      nlinarith only [hc, congrArg (fun x : ℕ => x * p * P) hBD, Nat.zero_le M]
    -- The terms 1 and p below the leading term give the strict upper bound.
    have hhigh : C < (p + 1) * D := by
      have hpad : (p + 1) * P + p ≤ p * S := by
        nlinarith only [geom, hS, congrArg (fun x : ℕ => S * x) hpstep]
      have hlt : B * (p + 1) < C * p := by
        apply Nat.lt_of_mul_lt_mul_right (a := P)
        nlinarith only [Nat.mul_le_mul_left B hpad, congrArg (fun x : ℕ => p * x) h,
          Nat.mul_lt_mul_of_pos_right hB hp.pos]
      nlinarith only [hlt, hBD, congrArg (fun x : ℕ => x * p) hBD]
    have hquot := Nat.div_eq_of_lt_le hlow hhigh
    exact ⟨hBC, hquot, by linarith only [hc, rem_id hBC hquot]⟩
  · rintro ⟨hBC, hquot, hrem⟩
    exact cross.mpr (hrem ▸ rem_id hBC hquot)

/-- With B and C fixed there is at most one prime power of exponent at least two. -/
theorem unique_prime_power {B C p q j k : ℕ} (hB : 3 < B) (hp : p.Prime) (hq : q.Prime)
    (hj : 2 ≤ j) (hk : 2 ≤ k)
    (h : B * sigma 1 (p ^ j) = C * p ^ j + 3)
    (h' : B * sigma 1 (q ^ k) = C * q ^ k + 3) : p = q ∧ j = k := by
  obtain ⟨_, hpq, hr⟩ := (reconstruct_iff hp hj hB).mp h
  obtain ⟨_, hqq, hr'⟩ := (reconstruct_iff hq hk hB).mp h'
  obtain rfl : p = q := hpq.symm.trans hqq
  have hpos : 0 < C % (C - B) := by
    by_contra! hzero
    rw [show C % (C - B) = 0 by omega, zero_mul] at hr
    omega
  exact ⟨rfl, (Nat.pow_right_inj hp.one_lt).mp (Nat.eq_of_mul_eq_mul_left hpos (hr.trans hr'.symm))⟩

/-- If the prime misses the numerator, it also misses the remainder.
The valuation of the right side then gives the whole missing exponent. -/
theorem recover_exponent {C D p j M : ℕ} (hp : p.Prime) (hpc : ¬ p ∣ C)
    (hquot : C / D = p) (hid : C % D * p ^ j = M) : M.factorization p = j := by
  have hrem : ¬ p ∣ C % D := by
    intro hd
    have h := Nat.mod_add_div C D
    rw [hquot] at h
    exact hpc (h ▸ dvd_add hd (dvd_mul_left p D))
  have hn : C % D ≠ 0 := by intro hz; exact hrem (hz ▸ dvd_zero p)
  rw [← hid, Nat.factorization_mul hn (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hrem, hp.factorization_pow]
  simp

private theorem geometric_block_dvd (p d k : ℕ) :
    (∑ i ∈ range d, p ^ i) ∣ ∑ i ∈ range (d * k), p ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp only [pow_add, ← mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

/-- The length of the exceptional geometric sum is a multiple of three.
Consequently every prime of p²+p+1 other than 3 divides s²+1 and sees p
with multiplicative order three. -/
theorem exceptional_base_sieve {s p j : ℕ} (hp : p.Prime) (hlen : 3 ∣ j + 1)
    (hlocal : sigma 1 (p ^ j) ∣ 3 * (s ^ 2 + 1)) {q : ℕ} (hq : q.Prime)
    (hcycl : q ∣ p ^ 2 + p + 1) : q = 3 ∨ q % 12 = 1 := by
  by_cases heq : q = 3
  · exact Or.inl heq
  right
  have hn3 : ¬ q ∣ 3 := fun h => heq ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)
  obtain ⟨k, hk⟩ := hlen
  have hblock : (p ^ 2 + p + 1) ∣ sigma 1 (p ^ j) := by
    rw [sigma_one_apply_prime_pow hp, hk]
    have hsum : ∑ i ∈ range 3, p ^ i = p ^ 2 + p + 1 := by
      simp [sum_range_succ]; ring
    rw [← hsum]
    exact geometric_block_dvd p 3 k
  have hsq := (hq.dvd_mul.mp (hcycl.trans (hblock.trans hlocal))).resolve_left hn3
  let _ : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hcycl
  push_cast at hz
  have hn : (p : ZMod q) ≠ 0 := by rintro h; simp [h] at hz
  have hcube : (p : ZMod q) ^ 3 = 1 := by linear_combination ((p : ZMod q) - 1) * hz
  have hord : orderOf (p : ZMod q) = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hcube) with h | h
    · rw [orderOf_eq_one_iff.mp h] at hz
      apply False.elim
      apply hn3
      apply (ZMod.natCast_eq_zero_iff 3 q).mp
      linear_combination hz
    · exact h
  have h3 := ZMod.orderOf_dvd_card_sub_one hn
  rw [hord] at h3
  have hodd := hq.odd_of_ne_two (by intro h; subst q; omega)
  have h4 := odd_divisor_mod_four hsq hodd
  have := hq.two_le
  omega

/-- In particular 7 eliminates both roots of X²+X+1 modulo 7 as
residues of the exceptional prime, even in the quadratic case. -/
theorem forbidden_mod_seven {p : ℕ}
    (hsieve : ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + p + 1 → q = 3 ∨ q % 12 = 1) :
    p % 7 ≠ 2 ∧ p % 7 ≠ 4 := by
  have hn : ¬ 7 ∣ p ^ 2 + p + 1 := by
    intro h
    rcases hsieve 7 (by decide) h with h | h <;> omega
  have hroot (h : p % 7 = 2 ∨ p % 7 = 4) : 7 ∣ p ^ 2 + p + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rcases h with h | h
    · rw [(ZMod.natCast_eq_natCast_iff' p 2 7).mpr h]; decide
    · rw [(ZMod.natCast_eq_natCast_iff' p 4 7).mpr h]; decide
  exact ⟨fun h => hn (hroot (.inl h)), fun h => hn (hroot (.inr h))⟩

private theorem two_prime_decomposition {t : ℕ} (ht : 1 < t) (hc : t.primeFactors.card = 2) :
    ∃ q r a b : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ 0 < a ∧ 0 < b ∧ t = q ^ a * r ^ b := by
  obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hc
  obtain ⟨q, r, hqr, hset⟩ : ∃ q r : ℕ, q < r ∧ t.primeFactors = {q, r} := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, hset⟩
    · exact ⟨v, u, h, by simpa [Finset.pair_comm] using hset⟩
  have hqmem : q ∈ t.primeFactors := by simp [hset]
  have hrmem : r ∈ t.primeFactors := by simp [hset]
  have hq := Nat.prime_of_mem_primeFactors hqmem
  have hr := Nat.prime_of_mem_primeFactors hrmem
  have ht0 : t ≠ 0 := by omega
  refine ⟨q, r, _, _, hq, hr, hqr, hq.factorization_pos_of_dvd ht0 (Nat.dvd_of_mem_primeFactors hqmem),
    hr.factorization_pos_of_dvd ht0 (Nat.dvd_of_mem_primeFactors hrmem), ?_⟩
  simpa [hset, hqr.ne] using Nat.prod_primeFactors_pow_factorization ht0

/-- The last three terms of the geometric sum bound its ratio from below. -/
private theorem local_lower {q j : ℕ} (hq : q.Prime) (hj : 2 ≤ j) :
    q ^ j * (q ^ 2 + q + 1) ≤ q ^ 2 * sigma 1 (q ^ j) := by
  rw [sigma_one_apply_prime_pow hq]
  induction j, hj using Nat.le_induction with
  | base => simp [sum_range_succ]; ring_nf; omega
  | succ j hj ih =>
    rw [geom_sum_succ, pow_succ q j]
    nlinarith only [Nat.mul_le_mul_left q ih, Nat.zero_le (q ^ 2)]

private theorem cofactor_ne_three_free {p q r j k : ℕ} (hp : p.Prime) (hp12 : p % 12 = 1)
    (hq : q.Prime) (hr : r.Prime) (hq5 : 5 ≤ q) (hqr : q < r) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (hBC : 2 * (sigma 1 (q ^ j) * sigma 1 (r ^ k)) < 3 * (q ^ j * r ^ k))
    (hquot : 3 * (q ^ j * r ^ k) / (3 * (q ^ j * r ^ k) - 2 * (sigma 1 (q ^ j) * sigma 1 (r ^ k))) = p) :
    False := by
  let T := q ^ j * r ^ k
  let S := sigma 1 (q ^ j) * sigma 1 (r ^ k)
  let D := 3 * T - 2 * S
  have hd : 0 < D := Nat.sub_pos_of_lt hBC
  have hsum : D + 2 * S = 3 * T := Nat.sub_add_cancel hBC.le
  change 3 * T / D = p at hquot
  have hp13 : 13 ≤ p := by have := hp.two_le; omega
  have hpD : p * D ≤ 3 * T := hquot ▸ Nat.div_mul_le_self _ _
  by_cases hr11 : 11 ≤ r
  · have hq' := prime_power_bound (b := 4) hq hq5 j
    have hr' := prime_power_bound (b := 10) hr hr11 k
    have hS : 8 * S ≤ 11 * T := by
      dsimp [S, T]
      nlinarith only [Nat.mul_le_mul (show 4 * sigma 1 (q ^ j) ≤ 5 * q ^ j by omega)
        (show 10 * sigma 1 (r ^ k) ≤ 11 * r ^ k by omega)]
    have := Nat.mul_le_mul_right D hp13
    omega
  · have hr6 : 6 ≤ r := by omega
    have hr7 : r = 7 := by interval_cases r <;> first | rfl | norm_num at hr
    subst r
    have hq5' : q = 5 := by interval_cases q <;> first | rfl | norm_num at hq
    subst q
    have h5 := prime_power_bound (b := 4) Nat.prime_five (by decide) j
    have h7 := prime_power_bound (b := 6) (by decide : Nat.Prime 7) (by decide) k
    have upper : 24 * S ≤ 35 * T := by
      dsimp [S, T]
      nlinarith only [Nat.mul_le_mul (show 4 * sigma 1 (5 ^ j) ≤ 5 * 5 ^ j by omega)
        (show 6 * sigma 1 (7 ^ k) ≤ 7 * 7 ^ k by omega)]
    have lower : 1767 * T ≤ 1225 * S := by
      dsimp [S, T]
      nlinarith only [Nat.mul_le_mul (local_lower Nat.prime_five hj)
        (local_lower (by decide : Nat.Prime 7) hk)]
    have lo : 26 ≤ p := hquot ▸ (Nat.le_div_iff_mul_le hd).mpr (by omega)
    have hi : p < 37 := hquot ▸ (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    omega

private theorem prime_pair_bounds {L m n j k : ℕ} (hm : m.Prime) (hn : n.Prime)
    (hj : 2 ≤ j) (hk : 2 ≤ k)
    (bal : (L - 1) * (sigma 1 (m ^ j) * sigma 1 (n ^ k)) = L * (m ^ j * n ^ k) + 3) :
    (L - 1) * (m ^ 2 + m + 1) * (n ^ 2 + n + 1) ≤ L * m ^ 2 * n ^ 2 + 3 ∧
    L * (m - 1) * (n - 1) < (L - 1) * m * n := by
  let X := m ^ j * n ^ k
  let S := sigma 1 (m ^ j) * sigma 1 (n ^ k)
  change (L - 1) * S = L * X + 3 at bal
  have hX : 0 < X := mul_pos (pow_pos hm.pos _) (pow_pos hn.pos _)
  have cap : m ^ 2 * n ^ 2 ≤ X := Nat.mul_le_mul (Nat.pow_le_pow_right hm.pos hj)
    (Nat.pow_le_pow_right hn.pos hk)
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := X) _ hX
    have low : X * ((m ^ 2 + m + 1) * (n ^ 2 + n + 1)) ≤ m ^ 2 * n ^ 2 * S := by
      dsimp [X, S]
      nlinarith only [Nat.mul_le_mul (local_lower hm hj) (local_lower hn hk)]
    nlinarith only [Nat.mul_le_mul_left (L - 1) low, congrArg (fun z => m ^ 2 * n ^ 2 * z) bal, cap]
  · have um := prime_power_bound (b := m - 1) hm (by have := hm.pos; omega) j
    have un := prime_power_bound (b := n - 1) hn (by have := hn.pos; omega) k
    rw [Nat.sub_add_cancel hm.pos] at um
    rw [Nat.sub_add_cancel hn.pos] at un
    have high : (m - 1) * (n - 1) * S ≤ m * n * X := by
      dsimp [S, X]
      nlinarith only [Nat.mul_le_mul (show (m - 1) * sigma 1 (m ^ j) ≤ m * m ^ j by omega)
        (show (n - 1) * sigma 1 (n ^ k) ≤ n * n ^ k by omega)]
    have pos : 0 < (m - 1) * (n - 1) := mul_pos (by have := hm.one_lt; omega) (by have := hn.one_lt; omega)
    apply Nat.lt_of_mul_lt_mul_right (a := X)
    nlinarith only [Nat.mul_le_mul_left (L - 1) high, congrArg (fun z => (m - 1) * (n - 1) * z) bal, pos]

/-- For a fixed exact power of three the possible pair of other primes lies in
two explicit finite intervals. The lower bound for n uses its first three terms. -/
theorem prime_pair_window {L m n : ℕ} (hL : 4 < L) (hm : m.Prime) (hn : n.Prime) (hmn : m ≤ n) (hne : m ≠ L)
    (low : (L - 1) * (m ^ 2 + m + 1) * (n ^ 2 + n + 1) ≤ L * m ^ 2 * n ^ 2 + 3)
    (high : L * (m - 1) * (n - 1) < (L - 1) * m * n) :
    let U := (L - 1) * (m ^ 2 + m + 1)
    L < m ∧ m < 2 * L ∧ U / (L * m ^ 2 - U) + 1 ≤ n ∧ n ≤ (L * (m - 1) - 1) / (m - L) := by
  let U := (L - 1) * (m ^ 2 + m + 1)
  let V := L * m ^ 2 - U
  change U * (n ^ 2 + n + 1) ≤ L * m ^ 2 * n ^ 2 + 3 at low
  change L < m ∧ m < 2 * L ∧ U / V + 1 ≤ n ∧ n ≤ (L * (m - 1) - 1) / (m - L)
  have hL' : L - 1 + 1 = L := by omega
  have hm' := Nat.sub_add_cancel hm.pos
  have hn' := Nat.sub_add_cancel hn.pos
  have hU : 3 < U := by
    have := Nat.mul_le_mul_left (L - 1) (show 1 ≤ m ^ 2 + m + 1 by omega)
    dsimp [U]; omega
  have hV : U < L * m ^ 2 := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_right (n ^ 2) h, low, hU, Nat.zero_le (U * n)]
  have vadd : V + U = L * m ^ 2 := Nat.sub_add_cancel hV.le
  have hmL : L < m := by
    by_contra! h
    dsimp [U] at hV
    -- Since m differs from L, assuming m ≤ L gives m ≤ L-1.
    nlinarith only [Nat.mul_le_mul_right m (show m ≤ L - 1 by omega),
        congrArg (fun z : ℕ => z * m ^ 2) hL', hV, hL]
  have linear : m * n + L < L * m + L * n := by
    have ident : (m - 1) * (n - 1) + m + n = m * n + 1 := by
      nlinarith only [congrArg (fun z : ℕ => z * (n - 1)) hm', congrArg (fun z : ℕ => m * z) hn', hn']
    nlinarith only [congrArg (fun z : ℕ => L * z) ident, congrArg (fun z : ℕ => z * m * n) hL', high]
  have diff : m - L + L = m := Nat.sub_add_cancel hmL.le
  have diff' : (m - L) * n < L * (m - 1) := by
    nlinarith only [congrArg (fun z : ℕ => z * n) diff, congrArg (fun z : ℕ => L * z) hm', linear]
  have mhi : m < 2 * L := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul (show L ≤ m - L by omega) hmn, diff', congrArg (fun z : ℕ => L * z) hm', hL]
  have vlow : U < V * n := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_right n h, congrArg (fun z : ℕ => z * n ^ 2) vadd, low, hU]
  refine ⟨hmL, mhi, ?_, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)⟩
  have := (Nat.div_lt_iff_lt_mul (show 0 < V from Nat.sub_pos_of_lt hV)).mpr (by simpa [mul_comm] using vlow)
  omega

private theorem local_geom {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (p - 1) * sigma 1 (p ^ j) + 1 = p * p ^ j := by
  have h := geom_sum_mul_add (p - 1) (j + 1)
  have step : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  rw [step, ← sigma_one_apply_prime_pow hp, pow_succ] at h
  simpa [mul_comm] using h

/-- The positive difference between the limiting products is even. An exponent
of at least four on the smaller prime would make both error terms too small. -/
private theorem smaller_exponent_lt_four {L m n j k : ℕ} (hm : m.Prime) (hn : n.Prime)
    (ho : Odd L) (hL : 4 < L) (hmL : L < m) (hmn : m ≤ n) (hnhi : n ≤ m ^ 2) (hk : 2 ≤ k)
    (high : L * (m - 1) * (n - 1) < (L - 1) * m * n)
    (bal : (L - 1) * (sigma 1 (m ^ j) * sigma 1 (n ^ k)) = L * (m ^ j * n ^ k) + 3) :
    j < 4 := by
  by_contra! hj
  let A := L - 1
  let X := m ^ j
  let Y := n ^ k
  let d := (m - 1) * (n - 1)
  have gm := local_geom hm j
  have gn := local_geom hn k
  have geom : (m * X) * (n * Y) + 1 =
      d * (sigma 1 X * sigma 1 Y) + m * X + n * Y := by
    change (m - 1) * sigma 1 X + 1 = m * X at gm
    change (n - 1) * sigma 1 Y + 1 = n * Y at gn
    rw [← gm, ← gn]
    dsimp [d]; ring
  have cross : A * m * n * (X * Y) + A =
      L * d * (X * Y) + A * m * X + A * n * Y + 3 * d := by
    change A * (sigma 1 X * sigma 1 Y) = L * (X * Y) + 3 at bal
    nlinarith only [congrArg (fun z : ℕ => A * z) geom, congrArg (fun z : ℕ => d * z) bal]
  have hA : Even A := by obtain ⟨z, hz⟩ := ho; exact ⟨z, by dsimp [A]; omega⟩
  have hd : Even d := (hm.even_sub_one (by omega)).mul_right _
  have gap : L * d + 2 ≤ A * m * n := by
    rw [mul_assoc] at high
    obtain ⟨u, hu⟩ := (hA.mul_right m).mul_right n
    obtain ⟨v, hv⟩ := hd.mul_left L
    change L * d < A * m * n at high
    omega
  have hY : n ^ 2 ≤ Y := Nat.pow_le_pow_right hn.pos hk
  have hX : m ^ 4 ≤ X := Nat.pow_le_pow_right hm.pos hj
  have hAm : A < m := by dsimp [A]; omega
  have small : A * m < Y := calc
    A * m < m * m := Nat.mul_lt_mul_of_pos_right hAm hm.pos
    _ ≤ n * n := Nat.mul_le_mul hmn hmn
    _ ≤ Y := by simpa [pow_two] using hY
  have other : A * n + 3 ≤ X := by
    have h3 : 3 ≤ m ^ 3 := (show 3 ≤ 2 ^ 3 by decide).trans (Nat.pow_le_pow_left hm.two_le 3)
    nlinarith only [Nat.mul_le_mul hAm.le hnhi, Nat.mul_le_mul_right (m ^ 3) hm.two_le, h3, hX]
  have hdY : d ≤ Y := (Nat.mul_le_mul (show m - 1 ≤ n by omega) (Nat.sub_le n 1)).trans
    (by simpa [pow_two] using hY)
  nlinarith only [cross, Nat.mul_le_mul_right (X * Y) gap,
    Nat.mul_lt_mul_of_pos_right small (show 0 < X from pow_pos hm.pos j),
    Nat.mul_le_mul_right Y other, hdY, Nat.zero_le A]

/-- For a fixed ordered pair of primes, both exponents are at most three.
The first bound uses the even gap. Once it holds, reconstruction bounds the
larger prime power by a cubic geometric sum times L-1, plus 3(n-1). -/
theorem prime_pair_exponents {L m n j k : ℕ} (hL : 4 < L) (ho : Odd L) (hne : m ≠ L)
    (hm : m.Prime) (hn : n.Prime) (hmn : m ≤ n) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (bal : (L - 1) * (sigma 1 (m ^ j) * sigma 1 (n ^ k)) = L * (m ^ j * n ^ k) + 3) :
    j ≤ 3 ∧ k ≤ 3 := by
  obtain ⟨low, high⟩ := prime_pair_bounds hm hn hj hk bal
  obtain ⟨hmL, _, _, hnhi⟩ := prime_pair_window hL hm hn hmn hne low high
  have hncap : n ≤ m ^ 2 := calc
    n ≤ _ := hnhi
    _ ≤ L * (m - 1) := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    _ ≤ m ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hmL.le (Nat.sub_le m 1)
  have hjcap := smaller_exponent_lt_four hm hn ho hL hmL hmn hncap hk high bal
  let B := (L - 1) * sigma 1 (m ^ j)
  let C := L * m ^ j
  have hB : 3 < B := by
    have := Nat.mul_le_mul_left (L - 1) (sigma_pos 1 _ (pow_ne_zero j hm.ne_zero))
    dsimp [B]; omega
  have hbal : B * sigma 1 (n ^ k) = C * n ^ k + 3 := by
    simpa only [B, C, mul_assoc] using bal
  obtain ⟨_, _, rem_eq⟩ := (reconstruct_iff hn hk hB).mp hbal
  have hR : 0 < C % (C - B) := by
    by_contra! h
    rw [show C % (C - B) = 0 by omega, zero_mul] at rem_eq
    omega
  have hpow : n ^ k ≤ B + 3 * (n - 1) := rem_eq ▸ Nat.le_mul_of_pos_left _ hR
  have hsum : sigma 1 (m ^ j) ≤ n ^ 3 + n ^ 2 + n + 1 := by
    rw [sigma_one_apply_prime_pow hm]
    calc
      _ ≤ ∑ x ∈ range 4, m ^ x := sum_le_sum_of_subset (range_subset_range.mpr (by omega))
      _ ≤ ∑ x ∈ range 4, n ^ x := sum_le_sum (fun x _ => Nat.pow_le_pow_left hmn x)
      _ = _ := by simp [sum_range_succ]; ring
  have cap := Nat.mul_le_mul (show L - 1 ≤ n - 2 by omega) hsum
  have step := congrArg (fun z : ℕ => z * (n ^ 3 + n ^ 2 + n + 1))
    (show n - 2 + 2 = n by omega)
  have hsmall : 3 * n ≤ n ^ 3 := by
    nlinarith only [Nat.mul_le_mul_right n (Nat.pow_le_pow_left hn.two_le 2), Nat.zero_le n]
  refine ⟨by omega, ?_⟩
  by_contra! h
  dsimp [B] at hpow
  nlinarith only [cap, step, hsmall, hpow, Nat.sub_le n 1,
    Nat.pow_le_pow_right hn.pos (show 4 ≤ k by omega), Nat.zero_le (n ^ 2), Nat.zero_le n]

/-- For L = 3^(2a+1) with a positive, neither possible exceptional exponent
can satisfy the balance modulo nine. The other exponent is even, hence two. -/
theorem no_three_prime_balance {a p r j b : ℕ} (ha : 0 < a) (hp : p.Prime) (hr : r.Prime)
    (hp3 : p % 3 = 1) (hj : 2 ≤ j) (hb : 0 < b) :
    let L := 3 ^ (2 * a + 1)
    (L - 1) * (sigma 1 (p ^ j) * sigma 1 (r ^ (2 * b))) ≠ L * (p ^ j * r ^ (2 * b)) + 3 := by
  intro L bal
  have h9 : 9 ∣ L := pow_dvd_pow 3 (show 2 ≤ 2 * a + 1 by omega)
  have hL : 4 < L := lt_of_lt_of_le (by decide : 4 < 9) (Nat.le_of_dvd (by dsimp [L]; positivity) h9)
  have ho : Odd L := (show Odd 3 by decide).pow
  have hne (x : ℕ) (hx : x.Prime) : x ≠ L := fun h =>
    Nat.Prime.not_prime_pow (show 2 ≤ 2 * a + 1 by omega) (h ▸ hx : L.Prime)
  have caps : j ≤ 3 ∧ 2 * b ≤ 3 := by
    rcases le_total p r with h | h
    · exact prime_pair_exponents hL ho (hne _ hp) hp hr h hj (by omega) bal
    · exact (prime_pair_exponents hL ho (hne _ hr) hr hp h (by omega : 2 ≤ 2 * b) hj
        (by simpa only [mul_comm (r ^ _) (p ^ _), mul_comm (sigma 1 (r ^ _)) (sigma 1 (p ^ _))] using bal)).symm
  rw [show 2 * b = 2 by omega, sigma_one_apply_prime_pow hr, sigma_one_apply_prime_pow hp] at bal
  have hzero := (ZMod.natCast_eq_zero_iff L 9).mpr h9
  have hA : ((L - 1 : ℕ) : ZMod 9) = -1 := by
    have h := congrArg (fun z : ℕ => (z : ZMod 9)) (show L - 1 + 1 = L by omega)
    push_cast at h
    rw [hzero] at h
    linear_combination h
  have impossible : ∀ x y : ZMod 9, x.val % 3 = 1 →
      -((∑ i ∈ range 3, x ^ i) * (∑ i ∈ range 3, y ^ i)) ≠ 3 ∧
      -((∑ i ∈ range 4, x ^ i) * (∑ i ∈ range 3, y ^ i)) ≠ 3 := by decide
  have obs := impossible p r (by rw [ZMod.val_natCast]; omega)
  have hmod := congrArg (fun z : ℕ => (z : ZMod 9)) bal
  push_cast at hmod
  rw [hzero, hA] at hmod
  rcases (show j = 2 ∨ j = 3 by omega) with h | h
  · exact obs.1 (by simpa [h] using hmod)
  · exact obs.2 (by simpa [h] using hmod)

/-- No cofactor with two distinct prime factors has the required balance.
This only needs p = 1 modulo 12 and j ≥ 2, including odd values of j. -/
theorem two_prime_cofactor_impossible {t p j : ℕ} (ht : Odd t) (ht1 : 1 < t)
    (hc : t.primeFactors.card = 2) (hp : p.Prime) (hp12 : p % 12 = 1) (hj : 2 ≤ j)
    (hB : 3 < 2 * sigma 1 (t ^ 2)) :
    2 * sigma 1 (t ^ 2) * sigma 1 (p ^ j) ≠ 3 * t ^ 2 * p ^ j + 3 := by
  intro bal
  obtain ⟨q, r, a, b, hq, hr, hqr, ha, hb, hrepr⟩ := two_prime_decomposition ht1 hc
  have htq : Odd q := ht.of_dvd_nat (hrepr ▸ dvd_mul_of_dvd_left (dvd_pow_self q ha.ne') _)
  have hsq : t ^ 2 = q ^ (2 * a) * r ^ (2 * b) := by rw [hrepr, mul_pow, ← pow_mul, ← pow_mul]; ring_nf
  have hcop := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hsig : sigma 1 (t ^ 2) = sigma 1 (q ^ (2 * a)) * sigma 1 (r ^ (2 * b)) := by
    rw [hsq, isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left _).pow_right _)]
  obtain ⟨hBC, hquot, _⟩ := (reconstruct_iff hp hj hB).mp bal
  have hq3 : q = 3 := by
    by_contra h
    have hq5 : 5 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp htq; omega
    rw [hsig, hsq] at hBC hquot
    exact cofactor_ne_three_free hp hp12 hq hr hq5 hqr (by omega) (by omega) hBC hquot
  subst q
  let L := 3 ^ (2 * a + 1)
  have hthree : 2 * sigma 1 (3 ^ (2 * a)) + 1 = L := by
    rw [sigma_one_apply_prime_pow Nat.prime_three]
    simpa [L, mul_comm] using geom_sum_mul_add (2 : ℕ) (2 * a + 1)
  have hcoef : L - 1 = 2 * sigma 1 (3 ^ (2 * a)) := by omega
  rw [hsig, hsq] at bal
  have hbal : (L - 1) * (sigma 1 (p ^ j) * sigma 1 (r ^ (2 * b))) = L * (p ^ j * r ^ (2 * b)) + 3 := by
    rw [hcoef]; dsimp [L]; rw [pow_succ]
    linarith only [bal]
  exact no_three_prime_balance ha hp hr (by omega) hj hb hbal

/-- The earlier two-prime window follows from the full exclusion. -/
theorem two_prime_cofactor {t p j : ℕ} (ht : Odd t) (ht1 : 1 < t) (hc : t.primeFactors.card = 2)
    (hp : p.Prime) (hp12 : p % 12 = 1) (hp7 : p % 7 ≠ 2 ∧ p % 7 ≠ 4) (hj : 2 ≤ j)
    (hB : 3 < 2 * sigma 1 (t ^ 2))
    (bal : 2 * sigma 1 (t ^ 2) * sigma 1 (p ^ j) = 3 * t ^ 2 * p ^ j + 3) :
    ∃ a r b : ℕ, 4 ≤ a ∧ r.Prime ∧ 3 < r ∧ 0 < b ∧ t = 3 ^ a * r ^ b ∧
      let L := 3 ^ (2 * a + 1)
      let m := min p r
      let n := max p r
      let U := (L - 1) * (m ^ 2 + m + 1)
      (L < m ∧ m < 2 * L ∧ U / (L * m ^ 2 - U) + 1 ≤ n ∧ n ≤ (L * (m - 1) - 1) / (m - L)) ∧
      U * (n ^ 2 + n + 1) ≤ L * m ^ 2 * n ^ 2 + 3 := by
  clear hp7
  exact (two_prime_cofactor_impossible ht ht1 hc hp hp12 hj hB bal).elim


private theorem cofactor_sum_gt_three {t : ℕ} (ht : 1 < t) : 3 < 2 * sigma 1 (t ^ 2) := by
  have ht2 : t ^ 2 ≤ sigma 1 (t ^ 2) := by
    rw [sigma_one_apply]
    exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ (by positivity))
  nlinarith

/-- For a cofactor 3^a r^b the old H3 remainder identity fails at every
exponent at least two, including the exponent recovered by valuation. -/
theorem three_prime_remainder_ne {a r b j : ℕ} (ha : 0 < a) (hr : r.Prime) (hr3 : 3 < r)
    (hb : 0 < b) (hj : 2 ≤ j) :
    let t := 3 ^ a * r ^ b
    let B := 2 * sigma 1 (t ^ 2)
    let C := 3 * t ^ 2
    let D := C - B
    let p := C / D
    B < C → p.Prime → p % 12 = 1 → (C % D) * p ^ j ≠ B + 3 * (p - 1) := by
  intro t B C D p hBC hp hp12 hrem
  have ht : Odd t := (show Odd 3 by decide).pow.mul (hr.odd_of_ne_two (by omega)).pow
  have ht1 : 1 < t := lt_of_lt_of_le (one_lt_pow' (by decide : 1 < 3) ha.ne')
    (Nat.le_mul_of_pos_right _ (pow_pos hr.pos b))
  have hcard : t.primeFactors.card = 2 := by
    dsimp [t]
    rw [Nat.primeFactors_mul (by positivity) (pow_ne_zero b hr.ne_zero),
      Nat.primeFactors_prime_pow ha.ne' Nat.prime_three, Nat.primeFactors_prime_pow hb.ne' hr]
    simp [show (3 : ℕ) ≠ r by omega]
  exact two_prime_cofactor_impossible ht ht1 hcard hp hp12 hj (cofactor_sum_gt_three ht1)
    ((reconstruct_iff (B := B) (C := C) (p := p) hp hj (cofactor_sum_gt_three ht1)).mpr ⟨hBC, rfl, hrem⟩)

private theorem separated_balance {s p e t : ℕ} (hst : s = p ^ e * t) (hcop : p.Coprime t)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) :
    2 * sigma 1 (t ^ 2) * sigma 1 (p ^ (2 * e)) = 3 * t ^ 2 * p ^ (2 * e) + 3 := by
  have hsq : s ^ 2 = p ^ (2 * e) * t ^ 2 := by rw [hst, mul_pow, ← pow_mul]; ring_nf
  rw [hsq, isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left _).pow_right _)] at eqn
  linarith only [eqn]

private theorem cofactor_three_primes {p e t : ℕ} (ht : Odd t) (ht1 : 1 < t) (hmulti : ¬ IsPrimePow t)
    (hp : p.Prime) (hp12 : p % 12 = 1) (he : 0 < e)
    (bal : 2 * sigma 1 (t ^ 2) * sigma 1 (p ^ (2 * e)) = 3 * t ^ 2 * p ^ (2 * e) + 3) :
    3 ≤ t.primeFactors.card := by
  by_contra! h
  have htwo := Finset.one_lt_card_iff_nontrivial.mpr ((Nat.not_isPrimePow_iff_nontrivial_of_two_le ht1).mp hmulti)
  exact two_prime_cofactor_impossible ht ht1 (by omega) hp hp12 (by omega) (cofactor_sum_gt_three ht1) bal

/-- Any odd square root satisfying Gallardo's equation has at least four distinct prime divisors. -/
theorem four_le_card_of_odd_square {s : ℕ} (hs : Odd s)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) : 4 ≤ s.primeFactors.card := by
  obtain ⟨p, e, t, hst, hp, hp12, he, ht, ht1, hmulti, hcop, _⟩ := candidate_cases hs eqn
  have hepos : 0 < e := by omega
  have hc := cofactor_three_primes ht ht1 hmulti hp hp12 hepos (separated_balance hst hcop eqn)
  have hnmem : p ∉ t.primeFactors := fun h => (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors h)
  rw [hst, (hcop.pow_left e).primeFactors_mul, Nat.primeFactors_prime_pow hepos.ne' hp,
    Finset.singleton_union, Finset.card_insert_of_notMem hnmem]
  omega

private theorem sigma_square_product {t : ℕ} (ht : t ≠ 0) :
    sigma 1 (t ^ 2) = ∏ q ∈ t.primeFactors, sigma 1 (q ^ (2 * t.factorization q)) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 ht),
    Nat.primeFactors_pow _ (by decide : 2 ≠ 0)]
  apply prod_congr rfl
  intro q hq
  simp [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq), Nat.factorization_pow]

private theorem cofactor_local_dvd {t q : ℕ} (ht : t ≠ 0) (hq : q ∈ t.primeFactors) :
    sigma 1 (q ^ (2 * t.factorization q)) ∣ sigma 1 (t ^ 2) := by
  rw [sigma_square_product ht]
  exact dvd_prod_of_mem _ hq

/-- The sign of the cofactor divisor sum modulo three is the parity of one
explicit class of prime factors. The exponent being counted is in t. -/
theorem cofactor_sign_mod_three {t : ℕ} (ht : t ≠ 0) (hfree : ¬ 3 ∣ sigma 1 (t ^ 2)) :
    ((sigma 1 (t ^ 2) : ℕ) : ZMod 3) =
      (-1) ^ (t.primeFactors.filter (fun q => q % 3 = 1 ∧ t.factorization q % 3 = 2)).card := by
  rw [sigma_square_product ht, Nat.cast_prod]
  calc
    _ = ∏ q ∈ t.primeFactors, if q % 3 = 1 ∧ t.factorization q % 3 = 2 then (-1 : ZMod 3) else 1 := by
      apply prod_congr rfl
      intro q hmem
      let f := t.factorization q
      have local_sum := cast_local_sum q f 3 (Nat.prime_of_mem_primeFactors hmem)
      change ((sigma 1 (q ^ (2 * f)) : ℕ) : ZMod 3) = _
      rw [local_sum]
      have choices : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1 := by decide
      rcases choices q with h | h | h
      · have hq := (ZMod.natCast_eq_zero_iff q 3).mp h
        simp [h, show q % 3 ≠ 1 by omega]
      · have hq := (ZMod.natCast_eq_natCast_iff' q 1 3).mp h
        rw [h, one_geom_sum] at local_sum ⊢
        have hn : ((2 * f + 1 : ℕ) : ZMod 3) ≠ 0 := by
          rw [← local_sum, ne_eq, ZMod.natCast_eq_zero_iff]
          exact fun hd => hfree (hd.trans (cofactor_local_dvd ht hmem))
        by_cases hf : f % 3 = 2
        · simp only [hq, true_and, show t.factorization q % 3 = 2 from hf, if_true]
          exact (ZMod.natCast_eq_natCast_iff' _ 2 3).mpr (by omega)
        · have hnon := (ZMod.natCast_eq_zero_iff _ _).not.mp hn
          simp only [hq, true_and, show t.factorization q % 3 ≠ 2 from hf, if_false]
          exact (ZMod.natCast_eq_natCast_iff' _ 1 3).mpr (by omega)
      · have hn : q % 3 ≠ 1 := by
          intro heq
          have := (ZMod.natCast_eq_natCast_iff' q 1 3).mpr heq
          rw [h] at this
          exact absurd this (by decide)
        simp [h, hn, show ¬ Even (2 * f + 1) by simp]
    _ = _ := by rw [prod_ite]; simp

/-- In the quadratic exceptional case the cofactor contains an odd number of
the indicated prime powers exactly when it contains 3. -/
theorem quadratic_cofactor_parity {p t : ℕ} (ht : t ≠ 0) (hp : p % 3 = 1)
    (hfree : ¬ 3 ∣ sigma 1 (t ^ 2))
    (bal : 2 * sigma 1 (t ^ 2) * (p ^ 2 + p + 1) = 3 * t ^ 2 * p ^ 2 + 3) :
    Odd (t.primeFactors.filter (fun q => q % 3 = 1 ∧ t.factorization q % 3 = 2)).card ↔ 3 ∣ t := by
  have table : ∀ x y z : ZMod 9, x.val % 3 = 1 →
      2 * z * (x ^ 2 + x + 1) = 3 * y ^ 2 * x ^ 2 + 3 → (z.val % 3 = 2 ↔ y.val % 3 = 0) := by decide
  have hmod := congrArg (fun z : ℕ => (z : ZMod 9)) bal
  push_cast at hmod
  have hs := table p t (sigma 1 (t ^ 2)) (by rw [ZMod.val_natCast]; omega) hmod
  simp only [ZMod.val_natCast] at hs
  rw [← neg_one_pow_eq_neg_one_iff_odd (by decide : (-1 : ZMod 3) ≠ 1), ← cofactor_sign_mod_three ht hfree]
  change ((sigma 1 (t ^ 2) : ℕ) : ZMod 3) = (2 : ℕ) ↔ _
  rw [ZMod.natCast_eq_natCast_iff']
  omega

/-- If 5 occurs in the cofactor, its exponent is even and the odd length of
its geometric sum is divisible by neither 3 nor 5. In particular 5^6 divides t. -/
theorem five_cofactor_exponent {s t : ℕ} (ht : t ≠ 0) (h5 : 5 ∣ t)
    (hd : sigma 1 (t ^ 2) ∣ s ^ 2 + 1) :
    let f := t.factorization 5
    Even f ∧ ¬ 3 ∣ 2 * f + 1 ∧ ¬ 5 ∣ 2 * f + 1 ∧ 5 ^ 6 ∣ t := by
  intro f
  have hmem : 5 ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, ht⟩
  have hloc := (cofactor_local_dvd ht hmem).trans hd
  change sigma 1 (5 ^ (2 * f)) ∣ s ^ 2 + 1 at hloc
  have hc := cast_local_sum 5 f 4 Nat.prime_five
  rw [show ((5 : ℕ) : ZMod 4) = 1 by decide, one_geom_sum] at hc
  have hodd : Odd (sigma 1 (5 ^ (2 * f))) := by
    apply Nat.odd_iff.mpr
    have hres := (ZMod.natCast_eq_natCast_iff' _ _ 4).mp hc
    omega
  have hfour := odd_divisor_mod_four hloc hodd
  have he : Even f := by
    have hres := (ZMod.natCast_eq_natCast_iff' _ _ 4).mp hc
    exact Nat.even_iff.mpr (by omega)
  have block {q k : ℕ} (hq : q.Prime) (hbad : q % 4 = 3) (hdiv : q ∣ ∑ i ∈ range k, 5 ^ i) :
      ¬ k ∣ 2 * f + 1 := by
    rintro ⟨v, hv⟩
    rw [sigma_one_apply_prime_pow Nat.prime_five, hv] at hloc
    have ho := hq.odd_of_ne_two (by omega)
    have := odd_divisor_mod_four ((hdiv.trans (geometric_block_dvd 5 k v)).trans hloc) ho
    omega
  have h3 := block (by decide : Nat.Prime 31) (by decide) (k := 3) (by decide)
  have hfive := block (by decide : Nat.Prime 11) (by decide) (k := 5) (by decide)
  have hfpos := Nat.prime_five.factorization_pos_of_dvd ht h5
  change 0 < f at hfpos
  have hf : 6 ≤ f := by
    by_contra! h
    obtain ⟨v, hv⟩ := he
    rcases (show f = 2 ∨ f = 4 by omega) with h | h
    · exact hfive (h ▸ (by decide : 5 ∣ 2 * 2 + 1))
    · exact h3 (h ▸ (by decide : 3 ∣ 2 * 4 + 1))
  exact ⟨he, h3, hfive, (pow_dvd_pow 5 hf).trans (Nat.ordProj_dvd t 5)⟩

private theorem sigma_euler_bound {s : ℕ} (hs : s ≠ 0) :
    ((sigma 1 (s ^ 2) : ℕ) : ℚ) ≤ (s : ℚ) ^ 2 * ∏ q ∈ s.primeFactors, (q : ℚ) / (q - 1) := by
  let j (q : ℕ) := 2 * s.factorization q
  have hpow : s ^ 2 = ∏ q ∈ s.primeFactors, q ^ j q := by
    simpa [j, Nat.factorization_pow, Nat.primeFactors_pow] using
      (Nat.prod_primeFactors_pow_factorization (pow_ne_zero 2 hs))
  calc
    _ = ∏ q ∈ s.primeFactors, ((sigma 1 (q ^ j q) : ℕ) : ℚ) := by
      rw [sigma_square_product hs, Nat.cast_prod]
    _ ≤ ∏ q ∈ s.primeFactors, ((q ^ j q : ℕ) : ℚ) * ((q : ℚ) / (q - 1)) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro q hq
      have hp := Nat.prime_of_mem_primeFactors hq
      have step : q - 1 + 1 = q := Nat.sub_add_cancel hp.pos
      have h := prime_power_bound (b := q - 1) hp step.le (j q)
      rw [step] at h
      have h' : ((q - 1 : ℕ) : ℚ) * ((sigma 1 (q ^ j q) : ℕ) : ℚ) + 1 ≤
          (q : ℚ) * ((q ^ j q : ℕ) : ℚ) := by exact_mod_cast h
      rw [Nat.cast_sub hp.pos] at h'
      norm_num only [Nat.cast_one, Nat.cast_ofNat, Nat.cast_succ, Nat.cast_zero, zero_add] at h'
      have hq1 : 1 < (q : ℚ) := by exact_mod_cast hp.one_lt
      rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
      linarith only [h']
    _ = _ := by rw [prod_mul_distrib, ← Nat.cast_prod, ← hpow, Nat.cast_pow]

/-- Upper bounds for local geometric sums give the strict Euler product
condition for any candidate. -/
theorem prime_support_product {s : ℕ} (hs : s ≠ 0) (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) :
    (3 : ℚ) < 2 * ∏ q ∈ s.primeFactors, (q : ℚ) / (q - 1) := by
  have hprod := sigma_euler_bound hs
  have hcast : 2 * ((sigma 1 (s ^ 2) : ℕ) : ℚ) = 3 * ((s : ℚ) ^ 2 + 1) := by exact_mod_cast eqn
  by_contra! h
  nlinarith only [hcast, hprod, mul_le_mul_of_nonneg_left h (sq_nonneg (s : ℚ))]

/-- Compare each large prime to T and account for the allowed smaller primes
individually, even if some of them do not occur in s. -/
private theorem support_cap {s T : ℕ} (hs : s ≠ 0) (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1))
    (hT : 1 < T) (small : Finset ℕ) (hsmall : ∀ q ∈ small, 1 < q ∧ q ≤ T)
    (cover : ∀ q ∈ s.primeFactors, q ∈ small ∨ T ≤ q) :
    let ratio (q : ℕ) := (q : ℚ) / (q - 1)
    (3 : ℚ) < 2 * ratio T ^ s.primeFactors.card * ∏ q ∈ small, ratio q / ratio T := by
  intro ratio
  have pos (q : ℕ) (hq : 1 < q) : 0 < ratio q := by
    have : (1 : ℚ) < q := by exact_mod_cast hq
    exact div_pos (by positivity) (by linarith)
  have anti {x y : ℕ} (hx : 1 < x) (hxy : x ≤ y) : ratio y ≤ ratio x := by
    have h1 : (1 : ℚ) < x := by exact_mod_cast hx
    have h2 : (x : ℚ) ≤ y := by exact_mod_cast hxy
    exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
  have hpos := pos T hT
  have cap : ∏ q ∈ s.primeFactors, ratio q ≤
      ratio T ^ s.primeFactors.card * ∏ q ∈ small, ratio q / ratio T := by
    calc
      _ ≤ ∏ q ∈ s.primeFactors, ratio T * (if q ∈ small then ratio q / ratio T else 1) := by
        apply prod_le_prod fun q hq => (pos q (Nat.prime_of_mem_primeFactors hq).one_lt).le
        intro q hq
        split_ifs with h
        · exact le_of_eq (by field_simp)
        · simpa only [mul_one] using anti hT ((cover q hq).resolve_left h)
      _ = ratio T ^ s.primeFactors.card *
          ∏ q ∈ s.primeFactors.filter (· ∈ small), ratio q / ratio T := by
        rw [prod_mul_distrib, prod_ite]; simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hpos.le _)
        apply prod_le_prod_of_subset_of_one_le (fun q hq => (mem_filter.mp hq).2)
        · intro q hq
          exact (div_pos (pos q (hsmall q (mem_filter.mp hq).2).1) hpos).le
        · intro q hq _
          exact (one_le_div hpos).mpr (anti (hsmall q hq).1 (hsmall q hq).2)
  have h := prime_support_product hs eqn
  change 3 < 2 * ∏ q ∈ s.primeFactors, ratio q at h
  linarith only [h, cap]

/-- A four-prime root missing 3 must contain 5 and at least one of 7, 11, 13,
independently of all four exponents. -/
theorem four_prime_support {s : ℕ} (hs : Odd s) (hc : s.primeFactors.card = 4) (h3 : ¬ 3 ∣ s)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) :
    5 ∣ s ∧ (7 ∣ s ∨ 11 ∣ s ∨ 13 ∣ s) := by
  have hs0 : s ≠ 0 := by obtain ⟨v, hv⟩ := hs; omega
  have small (q : ℕ) (hq : q ∈ s.primeFactors) : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ 17 ≤ q := by
    have hp := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hodd := Nat.odd_iff.mp (hs.of_dvd_nat hd)
    by_cases h : 17 ≤ q
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have hq17 : q ≤ 16 := by omega
    interval_cases q <;> first | omega | norm_num at hp
  constructor
  · by_contra h5
    have h := support_cap hs0 eqn (by decide : 1 < 17) {7, 11, 13} (by decide) (by
      intro q hq
      have hd := Nat.dvd_of_mem_primeFactors hq
      rcases small q hq with rfl | rfl | rfl | rfl | h <;> simp_all)
    norm_num [hc] at h
  · by_contra! hrest
    have h := support_cap hs0 eqn (by decide : 1 < 17) {5} (by decide) (by
      intro q hq
      have hd := Nat.dvd_of_mem_primeFactors hq
      rcases small q hq with rfl | rfl | rfl | rfl | h <;> simp_all)
    norm_num [hc] at h

private theorem last_prime_interval {z : ℕ} {L H C T : ℚ} (hz : z.Prime) (zl : 0 < L)
    (hlow : L * (1 + 1/(z:ℚ) + 1/(z:ℚ)^2) ≤ T) (hhigh : C < H * ((z:ℚ)/(z-1))) :
    L < T ∧ ⌊L/(T-L)⌋₊ + 1 ≤ z ∧ (H < C → z ≤ ⌊C/(C-H)⌋₊) := by
  have zpos : (0 : ℚ) < z := by exact_mod_cast hz.pos
  have zgt : (1 : ℚ) < z := by exact_mod_cast hz.one_lt
  have ltz : L * (1 + 1 / (z : ℚ)) < T := by
    have : 0 < L * (1 / (z : ℚ) ^ 2) := by positivity
    linarith only [hlow, this]
  have hLT : L < T := by
    have h1 : (1 : ℚ) < 1 + 1 / (z : ℚ) := by linarith only [one_div_pos.mpr zpos]
    exact lt_trans (by simpa only [mul_one] using mul_lt_mul_of_pos_left h1 zl) ltz
  refine ⟨hLT, ?_, ?_⟩
  · have hdiv : L / (T - L) < z := by
      apply (div_lt_iff₀ (sub_pos.mpr hLT)).mpr
      have hstep := mul_lt_mul_of_pos_right ltz zpos
      have hcancel : 1 / (z : ℚ) * z = 1 := by field_simp
      rw [mul_assoc, add_mul, one_mul, hcancel, mul_add, mul_one] at hstep
      rw [mul_sub, mul_comm (z : ℚ) T, mul_comm (z : ℚ) L]
      linarith only [hstep]
    exact (Nat.floor_lt (div_nonneg zl.le (sub_pos.mpr hLT).le)).mpr hdiv
  · intro hH
    apply Nat.le_floor
    apply (le_div_iff₀ (sub_pos.mpr hH)).mpr
    rw [← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr zgt)] at hhigh
    linarith only [hhigh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Let L and H bound twice the product of the first three local ratios. A viable
row satisfies L < T and H < 3. The last prime then satisfies
L/(T-L) < z ≤ 3/(3-H). The table checks the endpoints in ℚ and tests every
integer between them, so the search needs no independent cutoff for z. -/
private theorem certify_four_prime_windows {x y z i j : ℕ} (hx : x = 7 ∨ x = 11 ∨ x = 13)
    (hy : y.Prime) (hz : z.Prime) (hxy : x < y) (hyz : y < z) (hy80 : y < 80)
    (hi : 1 ≤ i ∧ i ≤ 3) (hj : 1 ≤ j ∧ j ≤ 3) :
    let localRatio (q k : ℕ) := ((∑ u ∈ range (2 * k + 1), q ^ u : ℕ) : ℚ) / (q : ℚ) ^ (2 * k)
    let limit (q : ℕ) := (q : ℚ) / (q - 1)
    let upper (q k : ℕ) := if k = 3 then limit q else localRatio q k
    let L := 2 * localRatio 5 6 * localRatio x i * localRatio y j
    let H := 2 * limit 5 * upper x i * upper y j
    let T := (3 : ℚ) + 3 / 5 ^ 12
    L * (1 + 1 / (z : ℚ) + 1 / (z : ℚ) ^ 2) ≤ T → 3 < H * limit z →
      x = 7 ∧ y = 47 ∧ z = 149 ∧ i = 2 ∧ j = 1 := by
  intro localRatio limit upper L H T hlow hhigh
  let left (l : ℚ) (y : ℕ) := max (y + 1) (⌊l / (T - l)⌋₊ + 1)
  let right (h : ℚ) := ⌊3 / (3 - h)⌋₊
  let row (x y i j : ℕ) :=
    let l := 2 * localRatio 5 6 * localRatio x i * localRatio y j
    let h := 2 * limit 5 * upper x i * upper y j
    T ≤ l ∨ (h < 3 ∧ (List.range (right h + 1 - left l y)).all (fun k =>
      let z := left l y + k
      decide (l * (1 + 1 / (z : ℚ) + 1 / (z : ℚ) ^ 2) ≤ T → 3 < h * limit z → z.Prime →
        x = 7 ∧ y = 47 ∧ z = 149 ∧ i = 2 ∧ j = 1)) = true)
  have table : ∀ X : Fin 14, (X.val = 7 ∨ X.val = 11 ∨ X.val = 13) →
      ∀ Y : Fin 80, X.val < Y.val → Y.val.Prime → ∀ I J : Fin 3,
        row X Y (I.val + 1) (J.val + 1) := by decide +kernel
  have hr : row x y i j := by
    have hh := table ⟨x, by omega⟩ hx ⟨y, hy80⟩ hxy hy ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩
    simpa only [Nat.sub_add_cancel hi.1, Nat.sub_add_cancel hj.1] using hh
  have zl : 0 < L := by
    have pos (q k : ℕ) (hq : 0 < q) : 0 < localRatio q k := by
      have hs : 0 < ∑ u ∈ range (2 * k + 1), q ^ u :=
        sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr (by omega), by simp⟩
      dsimp [localRatio]; positivity
    exact mul_pos (mul_pos (mul_pos (by decide) (pos 5 6 (by decide))) (pos x i (by omega))) (pos y j hy.pos)
  obtain ⟨hLT, lower, upperZ⟩ := last_prime_interval hz zl hlow hhigh
  rcases hr with h | ⟨hH, cells⟩
  · exact (not_le_of_gt hLT h).elim
  have lo : left L y ≤ z := max_le (by omega) lower
  have hiZ : z ≤ right H := upperZ hH
  have klt : z - left L y < right H + 1 - left L y := by omega
  have cell := List.all_eq_true.mp cells (z - left L y) (List.mem_range.mpr klt)
  change decide (_ → _ → Nat.Prime (left L y + (z - left L y)) → _) = true at cell
  rw [show left L y + (z - left L y) = z by omega] at cell
  exact of_decide_eq_true cell hlow hhigh hz

private theorem sorted_three_primes (F : Finset ℕ) (hF : F.card = 3) :
    ∃ x y z : ℕ, x < y ∧ y < z ∧ F = {x,y,z} := by
  have neF : F.Nonempty := card_pos.mp (by omega)
  let x := F.min' neF
  have mx : x ∈ F := F.min'_mem neF
  have hc2 : (F.erase x).card = 2 := by rw [card_erase_of_mem mx, hF]
  obtain ⟨u, v, huv, huvset⟩ := card_eq_two.mp hc2
  obtain ⟨y, z, hyz, hset⟩ : ∃ y z : ℕ, y < z ∧ F.erase x = {y, z} := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, huvset⟩
    · exact ⟨v, u, h, by simpa [pair_comm] using huvset⟩
  have my := mem_erase.mp (show y ∈ F.erase x by simp [hset])
  have hxy := lt_of_le_of_ne (F.min'_le y my.2) my.1.symm
  exact ⟨x,y,z,hxy,hyz, by rw [← insert_erase mx, hset]⟩

private theorem four_prime_order {s : ℕ} (hs : Odd s) (hc : s.primeFactors.card = 4)
    (hn3 : ¬ 3 ∣ s) (h5 : 5 ∣ s) (hsmall : 7 ∣ s ∨ 11 ∣ s ∨ 13 ∣ s) :
    ∃ x y z : ℕ, (x = 7 ∨ x = 11 ∨ x = 13) ∧ x < y ∧ y < z ∧
      s.primeFactors = {5, x, y, z} := by
  have hs0 : s ≠ 0 := by obtain ⟨v, hv⟩ := hs; omega
  have m5 := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hs0⟩
  let F := s.primeFactors.erase 5
  have hF : F.card = 3 := by simp [F, card_erase_of_mem m5, hc]
  obtain ⟨x,y,z,hxy,hyz,hset⟩ := sorted_three_primes F hF
  have mx : x ∈ F := by simp [hset]
  have full : s.primeFactors = {5,x,y,z} := by
    calc
      _ = insert 5 F := (insert_erase m5).symm
      _ = _ := by rw [hset]
  have xle (q : ℕ) (hq : q.Prime) (hd : q ∣ s) (hne : q ≠ 5) : x ≤ q := by
    have hm : q ∈ F := mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr ⟨hq, hd, hs0⟩⟩
    simp only [hset, mem_insert, mem_singleton] at hm
    omega
  have hx13 : x ≤ 13 := by
    rcases hsmall with h | h | h
    · exact (xle 7 (by decide) h (by decide)).trans (by decide)
    · exact (xle 11 (by decide) h (by decide)).trans (by decide)
    · exact xle 13 (by decide) h (by decide)
  obtain ⟨hx5, hxm⟩ := mem_erase.mp mx
  have hp := Nat.prime_of_mem_primeFactors hxm
  have hd := Nat.dvd_of_mem_primeFactors hxm
  have hodd := Nat.odd_iff.mp (hs.of_dvd_nat hd)
  refine ⟨x, y, z, ?_, hxy, hyz, full⟩
  interval_cases x <;> first | omega | norm_num at hp

private theorem local_ratio_bounds {q k i : ℕ} (hp : q.Prime) (hi : i ≤ k) :
    let R (n : ℕ) := ((∑ u ∈ range (2 * n + 1), q ^ u : ℕ) : ℚ) / (q : ℚ) ^ (2 * n)
    R i ≤ R k ∧ R k ≤ (q : ℚ) / (q - 1) := by
  intro R
  have hq : (1 : ℚ) < q := by exact_mod_cast hp.one_lt
  have hq0 : (q : ℚ) ≠ 0 := by linarith
  have hsub : (q : ℚ) - 1 ≠ 0 := by linarith
  have form (n : ℕ) : R n = ((q : ℚ) - 1 / (q : ℚ) ^ (2 * n)) / (q - 1) := by
    have g := local_geom hp (2*n)
    rw [sigma_one_apply_prime_pow hp] at g
    have gc := congrArg (Nat.cast : ℕ → ℚ) g
    push_cast [Nat.cast_sub hp.pos] at gc
    dsimp [R]
    push_cast
    field_simp [hq0, hsub]
    linarith only [gc]
  rw [form i, form k]
  have hpow : (q : ℚ) ^ (2*i) ≤ (q : ℚ) ^ (2*k) := pow_le_pow_right₀ hq.le (by omega)
  have hp0 : 0 < (q : ℚ) ^ (2*i) := by positivity
  have hp1 : 0 < (q : ℚ) ^ (2*k) := by positivity
  constructor <;> apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ (q : ℚ) - 1)
  · linarith only [one_div_le_one_div_of_le hp0 hpow]
  · linarith only [one_div_pos.mpr hp1]

set_option maxHeartbeats 800000 in
/-- The normalized balance is exactly 3 + 3/s². The factor 5^6 gives a uniform
upper bound, while local geometric sums increase to q/(q−1). Truncating at
exponent three therefore bounds every higher exponent in the same row. -/
private theorem four_prime_ratio_window {s x y z : ℕ} (hs : s ≠ 0) (hx : x = 7 ∨ x = 11 ∨ x = 13)
    (hxy : x < y) (hyz : y < z) (supp : s.primeFactors = {5,x,y,z}) (h5 : 5 ^ 6 ∣ s)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) : x = 7 ∧ y = 47 ∧ z = 149 := by
  let f := s.factorization
  let R (q k : ℕ) := ((∑ u ∈ range (2*k+1), q ^ u : ℕ) : ℚ) / (q : ℚ) ^ (2*k)
  let U (q : ℕ) := (q : ℚ) / (q - 1)
  let A (q k : ℕ) := if k = 3 then U q else R q k
  let i := min (f x) 3
  let j := min (f y) 3
  have h5x : 5 < x := by omega
  have h5y := h5x.trans hxy
  have h5z := h5y.trans hyz
  have hxz := hxy.trans hyz
  have mx : x ∈ s.primeFactors := by simp [supp]
  have my : y ∈ s.primeFactors := by simp [supp]
  have mz : z ∈ s.primeFactors := by simp [supp]
  have px := Nat.prime_of_mem_primeFactors mx
  have py := Nat.prime_of_mem_primeFactors my
  have pz := Nat.prime_of_mem_primeFactors mz
  have expPos {q : ℕ} (m : q ∈ s.primeFactors) : 1 ≤ f q :=
    (Nat.prime_of_mem_primeFactors m).factorization_pos_of_dvd hs (Nat.dvd_of_mem_primeFactors m)
  have hf5 := (Nat.prime_five.pow_dvd_iff_le_factorization hs).mp h5
  have hnum := sigma_square_product hs
  have hpow : s ^ 2 = ∏ q ∈ s.primeFactors, q ^ (2 * f q) := by
    simpa [f, Nat.factorization_pow, Nat.primeFactors_pow] using
      (Nat.prod_primeFactors_pow_factorization (pow_ne_zero 2 hs))
  simp [supp, h5x.ne, h5y.ne, h5z.ne, hxy.ne, hxz.ne, hyz.ne] at hpow hnum
  have castEq : 2 * ((sigma 1 (s^2) : ℕ) : ℚ) = 3 * ((s:ℚ)^2 + 1) := by exact_mod_cast eqn
  have den : (s:ℚ)^2 = 5^(2*f 5) * ((x:ℚ)^(2*f x) * ((y:ℚ)^(2*f y) * (z:ℚ)^(2*f z))) := by
    exact_mod_cast hpow
  have ratioEq : 2 * R 5 (f 5) * R x (f x) * R y (f y) * R z (f z) = 3 + 3 / (s:ℚ)^2 := by
    have ratio (q : ℕ) (hp : q.Prime) : R q (f q) = ((sigma 1 (q^(2*f q)) : ℕ) : ℚ) / (q:ℚ)^(2*f q) := by
      simp [R, sigma_one_apply_prime_pow hp]
    rw [ratio 5 Nat.prime_five, ratio x px, ratio y py, ratio z pz]
    calc
      _ = (2 * ((sigma 1 (s^2) : ℕ) : ℚ)) / (s:ℚ)^2 := by rw [hnum, den]; push_cast; ring
      _ = _ := by rw [castEq]; field_simp
  have rpos (q k : ℕ) : 0 ≤ R q k := by dsimp [R]; positivity
  have up {q : ℕ} (hp : q.Prime) : R q (f q) ≤ U q := (local_ratio_bounds hp (le_refl (f q))).2
  have truncated {q : ℕ} (hp : q.Prime) : R q (f q) ≤ A q (min (f q) 3) := by
    dsimp only [A]
    split_ifs with h
    · exact up hp
    · rw [min_eq_left (by omega)]
  have low {q k : ℕ} (hp : q.Prime) (hk : k ≤ f q) : R q k ≤ R q (f q) := (local_ratio_bounds hp hk).1
  have lower : 2 * R 5 6 * R x i * R y j * R z 1 ≤ 3 + 3 / (s:ℚ)^2 := by
    rw [← ratioEq]
    gcongr <;> first
      | exact rpos _ _
      | exact low Nat.prime_five hf5
      | exact low px (min_le_left _ _)
      | exact low py (min_le_left _ _)
      | exact low pz (expPos mz)
  have strict : 3 < 2 * R 5 (f 5) * R x (f x) * R y (f y) * R z (f z) := by
    rw [ratioEq]
    exact lt_add_of_pos_right _ (div_pos (by decide) (sq_pos_of_ne_zero (by exact_mod_cast hs)))
  have bound {a b c d : ℚ} (ha : R 5 (f 5) ≤ a) (hb : R x (f x) ≤ b)
      (hc : R y (f y) ≤ c) (hd : R z (f z) ≤ d) : 3 < 2 * a * b * c * d := by
    have ha0 := (rpos 5 (f 5)).trans ha
    have hb0 := (rpos x (f x)).trans hb
    have hc0 := (rpos y (f y)).trans hc
    have hab := mul_le_mul (mul_le_mul_of_nonneg_left ha (by decide : (0:ℚ) ≤ 2)) hb (rpos x _) (by positivity)
    have habc := mul_le_mul hab hc (rpos y _) (by positivity)
    exact strict.trans_le (mul_le_mul habc hd (rpos z _) (by positivity))
  have high : 3 < 2 * U 5 * A x i * A y j * U z :=
    bound (up Nat.prime_five) (truncated px) (truncated py) (up pz)
  have smallY : y < 80 := by
    by_contra! hy
    have anti {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) : U b ≤ U a := by
      have h1 : (1 : ℚ) < a := by exact_mod_cast ha
      have h2 : (a : ℚ) ≤ b := by exact_mod_cast hab
      exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
    have cap : 3 < 2 * U 5 * U 7 * U 80 * U 80 :=
      bound (up Nat.prime_five) ((up px).trans (anti (by decide) (by omega)))
        ((up py).trans (anti (by decide) hy)) ((up pz).trans (anti (by decide) (by omega)))
    norm_num [U] at cap
  have sz : (5:ℚ)^6 ≤ s := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hs) h5
  have sq : (5:ℚ)^12 ≤ (s:ℚ)^2 := by
    calc
      _ = ((5:ℚ)^6)^2 := by norm_num
      _ ≤ _ := by gcongr
  have z0 : (z:ℚ) ≠ 0 := by exact_mod_cast pz.ne_zero
  have lastRatio : R z 1 = 1 + 1/(z:ℚ) + 1/(z:ℚ)^2 := by
    norm_num [R, sum_range_succ]
    field_simp
    ring
  rw [lastRatio] at lower
  have l := lower.trans (add_le_add (le_refl (3 : ℚ))
    (div_le_div_of_nonneg_left (by decide : (0 : ℚ) ≤ 3) (by norm_num) sq))
  obtain ⟨ex,ey,ez,_,_⟩ := certify_four_prime_windows hx py pz hxy hyz smallY
    (show 1 ≤ i ∧ i ≤ 3 by dsimp [i]; have := expPos mx; omega)
    (show 1 ≤ j ∧ j ≤ 3 by dsimp [j]; have := expPos my; omega) l high
  exact ⟨ex,ey,ez⟩

/-- A cofactor prime other than 3 occurring to exponent one is at least 47,
is 11 modulo 12, and avoids both roots of X²+X+1 modulo 7. -/
theorem simple_cofactor_prime {s t q : ℕ} (ht : Odd t) (hfree : ¬ 3 ∣ sigma 1 (t ^ 2))
    (hd : sigma 1 (t ^ 2) ∣ s ^ 2 + 1) (hmem : q ∈ t.primeFactors)
    (hf : t.factorization q = 1) (hne : q ≠ 3) :
    47 ≤ q ∧ q % 12 = 11 ∧ q % 7 ≠ 2 ∧ q % 7 ≠ 4 := by
  have ht0 : t ≠ 0 := by obtain ⟨v, hv⟩ := ht; omega
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hqt := Nat.dvd_of_mem_primeFactors hmem
  have ho := ht.of_dvd_nat hqt
  have hlocal := cofactor_local_dvd ht0 hmem
  rw [hf, mul_one] at hlocal
  have hcycl : sigma 1 (q ^ 2) = q ^ 2 + q + 1 := by
    rw [sigma_one_apply_prime_pow hp]; simp [sum_range_succ]; ring
  have h7 := forbidden_mod_seven (fun w => @exceptional_base_sieve s q 2 hp (by decide)
    ((hlocal.trans hd).trans (dvd_mul_left _ 3)) w)
  rw [hcycl] at hlocal
  have hfour := odd_divisor_mod_four (hlocal.trans hd) ((ho.pow.add_odd ho).add_odd (by decide : Odd 1))
  have hq4 : q % 4 = 3 := by
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h | h
    · have hz := (ZMod.natCast_eq_natCast_iff' _ 1 4).mpr hfour
      push_cast at hz
      rw [(ZMod.natCast_eq_natCast_iff' q 1 4).mpr h] at hz
      exact False.elim (absurd hz (by decide))
    · exact h
  have hq0 : ¬ 3 ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hq1 : q % 3 ≠ 1 := by
    intro h
    apply hfree
    apply dvd_trans _ hlocal
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [(ZMod.natCast_eq_natCast_iff' q 1 3).mpr h]; decide
  have hq12 : q % 12 = 11 := by omega
  refine ⟨?_, hq12, h7⟩
  by_contra! h
  rcases (show q = 11 ∨ q = 23 ∨ q = 35 by omega) with he | he | he <;> subst q <;> first | omega | norm_num at hp

private theorem quadratic_balance {s p t : ℕ} (hp : p.Prime) (hcop : p.Coprime t) (hst : s = p * t)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) :
    2 * sigma 1 (t ^ 2) * (p ^ 2 + p + 1) = 3 * t ^ 2 * p ^ 2 + 3 := by
  have hst' : s = p ^ 1 * t := by simpa using hst
  have hlocal : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    rw [sigma_one_apply_prime_pow hp]; simp [sum_range_succ]; ring
  simpa only [mul_one, hlocal] using separated_balance hst' hcop eqn

/-- The quadratic case splits according to 3. If 3 occurs there is a
second prime with exponent 2 modulo 3. Otherwise a three-prime cofactor
contains 5^6, and contains 7², 11² or 13² unless p = 13. -/
theorem quadratic_support_cases {s p t : ℕ} (hs : Odd s) (hp : p.Prime) (hp12 : p % 12 = 1)
    (ht : Odd t) (hcop : p.Coprime t) (hst : s = p * t)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1))
    (hfree : ¬ 3 ∣ sigma 1 (t ^ 2)) (hd : sigma 1 (t ^ 2) ∣ s ^ 2 + 1)
    (hc : 3 ≤ t.primeFactors.card) :
    (Odd (t.primeFactors.filter (fun q => q % 3 = 1 ∧ t.factorization q % 3 = 2)).card ↔ 3 ∣ t) ∧
    ((3 ∣ t ∧ ∃ q ∈ t.primeFactors, q % 3 = 1 ∧ t.factorization q % 3 = 2 ∧ q ^ 2 ∣ t) ∨
     (¬ 3 ∣ t ∧ (4 ≤ t.primeFactors.card ∨
       5 ^ 6 ∣ t ∧ (7 ^ 2 ∣ t ∨ 11 ^ 2 ∣ t ∨ p = 13 ∨ 13 ^ 2 ∣ t)))) := by
  have ht0 : t ≠ 0 := by obtain ⟨v, hv⟩ := ht; omega
  have bal := quadratic_balance hp hcop hst eqn
  have parity := quadratic_cofactor_parity ht0 (by omega : p % 3 = 1) hfree bal
  refine ⟨parity, ?_⟩
  by_cases h3 : 3 ∣ t
  · refine Or.inl ⟨h3, ?_⟩
    obtain ⟨v, hv⟩ := parity.mpr h3
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (t.primeFactors.filter
      (fun q => q % 3 = 1 ∧ t.factorization q % 3 = 2)).card by omega)
    obtain ⟨hm, hq3, hf⟩ := mem_filter.mp hq
    exact ⟨q, hm, hq3, hf, (pow_dvd_pow q (show 2 ≤ t.factorization q by omega)).trans (Nat.ordProj_dvd t q)⟩
  · refine Or.inr ⟨h3, ?_⟩
    by_cases hmany : 4 ≤ t.primeFactors.card
    · exact Or.inl hmany
    right
    have hnmem : p ∉ t.primeFactors := fun h => (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors h)
    have sc : s.primeFactors.card = 4 := by
      rw [hst, hcop.primeFactors_mul, hp.primeFactors, Finset.singleton_union,
        Finset.card_insert_of_notMem hnmem]
      omega
    have split {q : ℕ} (hq : q.Prime) (h : q ∣ s) : q = p ∨ q ∣ t := by
      rw [hst] at h
      exact (hq.dvd_mul.mp h).imp ((Nat.prime_dvd_prime_iff_eq hq hp).mp) id
    have hs3 : ¬ 3 ∣ s := fun h => (split Nat.prime_three h).elim (by intro h; omega) h3
    obtain ⟨hs5, hsmall⟩ := four_prime_support hs sc hs3 eqn
    have ht5 : 5 ∣ t := (split Nat.prime_five hs5).resolve_left (by omega)
    refine ⟨(five_cofactor_exponent ht0 ht5 hd).2.2.2, ?_⟩
    have twice {q : ℕ} (hq : q.Prime) (hlo : 3 < q) (hhi : q < 47) (hdq : q ∣ t) : q ^ 2 ∣ t := by
      have hm := Nat.mem_primeFactors.mpr ⟨hq, hdq, ht0⟩
      have hf := hq.factorization_pos_of_dvd ht0 hdq
      have hn : t.factorization q ≠ 1 := fun he =>
        (not_le_of_gt hhi) (simple_cofactor_prime ht hfree hd hm he (by omega)).1
      exact (pow_dvd_pow q (show 2 ≤ t.factorization q by omega)).trans (Nat.ordProj_dvd t q)
    rcases hsmall with h | h | h
    · exact Or.inl (twice (by decide : Nat.Prime 7) (by decide) (by decide)
        ((split (by decide : Nat.Prime 7) h).resolve_left (by omega)))
    · exact Or.inr (Or.inl (twice (by decide : Nat.Prime 11) (by decide) (by decide)
        ((split (by decide : Nat.Prime 11) h).resolve_left (by omega))))
    · exact Or.inr (Or.inr ((split (by decide : Nat.Prime 13) h).imp Eq.symm
        (twice (by decide : Nat.Prime 13) (by decide) (by decide))))

private theorem reciprocal_product_bound (F : Finset ℕ) (hf : ∀ q ∈ F, 1 < q) :
    (1 - ∑ q ∈ F, 1 / (q : ℚ)) * (∏ q ∈ F, (q : ℚ) / (q - 1)) ≤ 1 := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert q F hq ih =>
    have hq1 : (1 : ℚ) < q := by exact_mod_cast hf q (mem_insert_self _ _)
    have hF (x : ℕ) (hx : x ∈ F) := hf x (mem_insert_of_mem hx)
    have hprod : 0 ≤ ∏ x ∈ F, (x : ℚ) / (x - 1) := by
      apply prod_nonneg
      intro x hx
      have : (1 : ℚ) < x := by exact_mod_cast hF x hx
      exact div_nonneg (by positivity) (by linarith)
    let S := ∑ x ∈ F, 1 / (x : ℚ)
    have hS : 0 ≤ S := sum_nonneg (fun _ _ => by positivity)
    have hstep : (1 - (1 / (q : ℚ) + S)) * ((q : ℚ) / (q - 1)) ≤ 1 - S := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      have cancel : 1 / (q : ℚ) * q = 1 := by field_simp
      nlinarith only [cancel, hS]
    rw [sum_insert hq, prod_insert hq, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hstep hprod).trans (ih hF)

/-- The exceptional quadratic factor contributes at most 183/169 of its
leading term, the value at p = 13. This leaves a uniform lower bound for
the sum of reciprocals of the cofactor primes. -/
theorem quadratic_reciprocal_bound {t p : ℕ} (ht : t ≠ 0) (hp : 13 ≤ p)
    (bal : 2 * sigma 1 (t ^ 2) * (p ^ 2 + p + 1) = 3 * t ^ 2 * p ^ 2 + 3) :
    (47 / 169 : ℚ) < ∑ q ∈ t.primeFactors, 1 / (q : ℚ) := by
  by_contra! h
  let P := ∏ q ∈ t.primeFactors, (q : ℚ) / (q - 1)
  have hprod := sigma_euler_bound ht
  change ((sigma 1 (t ^ 2) : ℕ) : ℚ) ≤ (t : ℚ) ^ 2 * P at hprod
  have hP : 0 ≤ P := prod_nonneg fun q hq => by
    have h1 : (1 : ℚ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt
    exact div_nonneg (by positivity) (by linarith)
  have hb := reciprocal_product_bound t.primeFactors fun q hq => (Nat.prime_of_mem_primeFactors hq).one_lt
  change (1 - ∑ q ∈ t.primeFactors, 1 / (q : ℚ)) * P ≤ 1 at hb
  have hpc : 122 * P ≤ 169 := by linarith only [hb, mul_le_mul_of_nonneg_right h hP]
  have htc : 122 * ((sigma 1 (t ^ 2) : ℕ) : ℚ) ≤ 169 * (t : ℚ) ^ 2 := by
    nlinarith only [hprod, mul_le_mul_of_nonneg_right hpc (sq_nonneg (t : ℚ))]
  have hp' : (13 : ℚ) ≤ p := by exact_mod_cast hp
  have hs : 169 * ((p : ℚ) ^ 2 + p + 1) ≤ 183 * (p : ℚ) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp') (show 0 ≤ 14 * (p : ℚ) + 13 by positivity)]
  have hbal : 2 * ((sigma 1 (t ^ 2) : ℕ) : ℚ) * ((p : ℚ) ^ 2 + p + 1) =
      3 * (t : ℚ) ^ 2 * (p : ℚ) ^ 2 + 3 := by exact_mod_cast bal
  nlinarith only [hbal, mul_le_mul htc hs (by positivity) (by positivity)]



set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- In units of 2^(-20), each prime contributes at most 64 plus the
rounded excess tabulated below 16384. -/
private theorem screened_reciprocals (F : Finset ℕ)
    (allowed : ∀ q ∈ F, q.Prime ∧ 47 ≤ q ∧ q % 12 = 11 ∧ q % 7 ≠ 2 ∧ q % 7 ≠ 4) :
    (∑ q ∈ F, (1048576 : ℚ) / q) ≤ 169117 + 64 * F.card := by
  let divisors : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43}
  let weight (q : ℕ) := if q % 7 ≠ 2 ∧ q % 7 ≠ 4 ∧ (∀ d ∈ divisors, ¬ d ∣ q) then
    1048576 / q + 1 - 64 else 0
  let value (i : ℕ) := 47 + 12 * i
  have table : ∑ i ∈ range 1362, weight (value i) ≤ 169117 := by decide +kernel
  let small := F.filter (· < 16384)
  have cover : small ⊆ (range 1362).image value := by
    intro q hq
    obtain ⟨hqF, hqT⟩ := mem_filter.mp hq
    obtain ⟨_, hlo, h12, _, _⟩ := allowed q hqF
    exact mem_image.mpr ⟨(q - 47) / 12, mem_range.mpr (by omega), by dsimp [value]; omega⟩
  have sumW : ∑ q ∈ small, weight q ≤ 169117 := calc
    _ ≤ ∑ q ∈ (range 1362).image value, weight q := sum_le_sum_of_subset cover
    _ = ∑ i ∈ range 1362, weight (value i) := sum_image (fun i _ j _ hij => by dsimp [value] at hij; omega)
    _ ≤ _ := table
  have cap (q : ℕ) (hq : q ∈ F) :
      (1048576 : ℚ) / q ≤ (if q < 16384 then (weight q : ℚ) else 0) + 64 := by
    obtain ⟨hp, hlo, _, h2, h4⟩ := allowed q hq
    have hpos : (0 : ℚ) < q := by exact_mod_cast hp.pos
    split_ifs with h
    · have good : ∀ d ∈ divisors, ¬ d ∣ q := by
        intro d hd hdq
        have all : ∀ x ∈ divisors, 1 < x ∧ x < 47 := by decide
        rcases (Nat.dvd_prime hp).mp hdq with he | he <;> have := all d hd <;> omega
      have hfloor : 64 ≤ 1048576 / q := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have hw : weight q + 64 = 1048576 / q + 1 := by
        dsimp only [weight]; rw [if_pos ⟨h2, h4, good⟩]; omega
      have hceil : (1048576 : ℚ) ≤ ((1048576 / q + 1 : ℕ) : ℚ) * q := by
        exact_mod_cast (by simpa [mul_comm] using (Nat.lt_mul_div_succ 1048576 hp.pos).le :
          1048576 ≤ (1048576 / q + 1) * q)
      rw [← hw, Nat.cast_add] at hceil
      exact (div_le_iff₀ hpos).mpr hceil
    · have hlarge : (16384 : ℚ) ≤ q := by exact_mod_cast (Nat.le_of_not_gt h)
      apply (div_le_iff₀ hpos).mpr
      linarith
  calc
    _ ≤ ∑ q ∈ F, ((if q < 16384 then (weight q : ℚ) else 0) + 64) := sum_le_sum cap
    _ = ((∑ q ∈ small, weight q : ℕ) : ℚ) + 64 * F.card := by
      simp [small, sum_add_distrib, sum_filter, mul_comm]
    _ ≤ _ := by exact_mod_cast Nat.add_le_add_right sumW (64 * F.card)

/-- A squarefree cofactor in the quadratic case must have more than 1914
distinct primes. The bound applies to cofactor primes of every size. -/
theorem squarefree_quadratic_cofactor {s p t : ℕ} (hp : p.Prime) (hp12 : p % 12 = 1)
    (ht : Odd t) (hcop : p.Coprime t) (hst : s = p * t)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) (hfree : ¬ 3 ∣ sigma 1 (t ^ 2))
    (hd : sigma 1 (t ^ 2) ∣ s ^ 2 + 1) (hsq : Squarefree t) :
    ¬ 3 ∣ t ∧ 1914 < t.primeFactors.card := by
  have bal := quadratic_balance hp hcop hst eqn
  have parity := quadratic_cofactor_parity hsq.ne_zero (by omega : p % 3 = 1) hfree bal
  have exponent (q : ℕ) (hq : q ∈ t.primeFactors) : t.factorization q = 1 := by
    have := hsq.natFactorization_le_one q
    have := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hsq.ne_zero (Nat.dvd_of_mem_primeFactors hq)
    omega
  have empty : t.primeFactors.filter (fun q => q % 3 = 1 ∧ t.factorization q % 3 = 2) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hm, _, hf⟩ := mem_filter.mp hq
    rw [exponent q hm] at hf
    contradiction
  have hn3 : ¬ 3 ∣ t := by simpa [empty] using parity.mpr
  refine ⟨hn3, ?_⟩
  have hcap := screened_reciprocals t.primeFactors fun q hq => ⟨Nat.prime_of_mem_primeFactors hq,
    simple_cofactor_prime ht hfree hd hq (exponent q hq) (fun h => hn3 (h ▸ Nat.dvd_of_mem_primeFactors hq))⟩
  have harm := quadratic_reciprocal_bound hsq.ne_zero (by have := hp.two_le; omega : 13 ≤ p) bal
  have hscale : ∑ q ∈ t.primeFactors, (1048576 : ℚ) / q =
      1048576 * ∑ q ∈ t.primeFactors, 1 / (q : ℚ) := by
    rw [mul_sum]; apply sum_congr rfl; intro q _; ring
  rw [hscale] at hcap
  by_contra! h
  have hcount : (t.primeFactors.card : ℚ) ≤ 1914 := by exact_mod_cast h
  linarith only [harm, hcap, hcount]

private theorem cofactor_sigma_dvd {s p e t : ℕ} (hst : s = p ^ e * t)
    (bal : 2 * (sigma 1 (p ^ (2 * e)) / 3) * sigma 1 (t ^ 2) = p ^ (2 * e) * t ^ 2 + 1) :
    sigma 1 (t ^ 2) ∣ s ^ 2 + 1 := by
  have hsq : s ^ 2 = p ^ (2 * e) * t ^ 2 := by rw [hst, mul_pow, ← pow_mul]; ring_nf
  exact ⟨_, by rw [hsq, ← bal, mul_comm]⟩

/-- A root with exactly four distinct prime factors must be divisible by 3.
Without 3 the divisor-sum bounds force {5,7,47,149}, which has no exceptional prime. -/
theorem three_dvd_of_four_prime_root {s : ℕ} (hs : Odd s) (hc : s.primeFactors.card = 4)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) : 3 ∣ s := by
  by_contra h3
  have hs0 : s ≠ 0 := by obtain ⟨v, hv⟩ := hs; omega
  obtain ⟨h5, hsmall⟩ := four_prime_support hs hc h3 eqn
  obtain ⟨x,y,z,hx,hxy,hyz,supp⟩ := four_prime_order hs hc h3 h5 hsmall
  obtain ⟨p,e,t,hst,hp,hp12,he,_,ht1,_,_,_,_,bal⟩ := candidate_cases hs eqn
  have ht5 : 5 ∣ t := by
    rw [hst] at h5
    apply (Nat.prime_five.dvd_mul.mp h5).resolve_left
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.prime_five.dvd_of_dvd_pow h)
    omega
  have htDiv : t ∣ s := by rw [hst]; exact dvd_mul_left _ _
  have hs5 := (five_cofactor_exponent (by omega : t ≠ 0) ht5 (cofactor_sigma_dvd hst bal)).2.2.2.trans htDiv
  obtain ⟨rfl,rfl,rfl⟩ := four_prime_ratio_window hs0 hx hxy hyz supp hs5 eqn
  have hpDiv : p ∣ s := by rw [hst]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : e ≠ 0)) _
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hpDiv,hs0⟩
  simp only [supp, mem_insert, mem_singleton] at hm
  omega

/-- A root prime to 3 needs at least five distinct prime divisors. -/
theorem five_le_card_of_three_free_root {s : ℕ} (hs : Odd s) (h3 : ¬ 3 ∣ s)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) : 5 ≤ s.primeFactors.card := by
  have h := four_le_card_of_odd_square hs eqn
  by_contra! hsmall
  exact h3 (three_dvd_of_four_prime_root hs (by omega) eqn)

private theorem cofactor_support {s p e t : ℕ} (hs : Odd s) (hst : s = p ^ e * t)
    (hp : p.Prime) (hp12 : p % 12 = 1) (he : 0 < e) (hcop : p.Coprime t)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) : 3 ∣ t ∨ 4 ≤ t.primeFactors.card := by
  by_cases ht : 3 ∣ t
  · exact Or.inl ht
  right
  have hs3 : ¬ 3 ∣ s := by
    rw [hst]
    intro h
    have hd := Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp h).resolve_right ht)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  have hc := five_le_card_of_three_free_root hs hs3 eqn
  have hm : p ∉ t.primeFactors := fun m => (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors m)
  rw [hst, (hcop.pow_left e).primeFactors_mul, Nat.primeFactors_prime_pow he.ne' hp,
    singleton_union, card_insert_of_notMem hm] at hc
  omega

/-- In the quadratic branch with just three cofactor primes, exactly one prime has
both residue 1 modulo 3 and exponent 2 modulo 3. -/
theorem minimal_quadratic_cofactor {s p t : ℕ} (hs : Odd s) (hst : s = p * t) (ht : Odd t)
    (hp : p.Prime) (hp12 : p % 12 = 1) (hcop : p.Coprime t) (hc : t.primeFactors.card = 3)
    (hfree : ¬ 3 ∣ sigma 1 (t ^ 2)) (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) :
    3 ∣ t ∧ ∃! q, q ∈ t.primeFactors ∧ q % 3 = 1 ∧ t.factorization q % 3 = 2 := by
  have ht0 : t ≠ 0 := by obtain ⟨v, hv⟩ := ht; omega
  have h3 := (cofactor_support hs (by simpa only [pow_one] using hst : s = p ^ 1 * t)
    hp hp12 (by decide) hcop eqn).resolve_right (by omega)
  refine ⟨h3, ?_⟩
  let F := t.primeFactors.filter (fun q => q % 3 = 1 ∧ t.factorization q % 3 = 2)
  have ho : Odd F.card := (quadratic_cofactor_parity ht0 (by omega : p % 3 = 1) hfree
    (quadratic_balance hp hcop hst eqn)).mpr h3
  have m3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, ht0⟩
  have sub : F ⊂ t.primeFactors := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, by
    intro h
    have : 3 ∈ F := h.symm ▸ m3
    simp [F] at this⟩
  have hlt := card_lt_card sub
  obtain ⟨k,hk⟩ := ho
  obtain ⟨q,hq⟩ := card_eq_one.mp (show F.card = 1 by omega)
  have iff_mem (n : ℕ) : (n ∈ t.primeFactors ∧ n % 3 = 1 ∧ t.factorization n % 3 = 2) ↔ n = q := by
    exact (mem_filter (p := fun a => a % 3 = 1 ∧ t.factorization a % 3 = 2)).symm.trans
      (show n ∈ F ↔ n = q by rw [hq, mem_singleton])
  exact ⟨q, (iff_mem q).mpr rfl, fun n hn => (iff_mem n).mp hn⟩

/-- Exact residual equation after removing the full power of 3 from a root. -/
theorem three_power_balance_iff {s a u : ℕ} (hsu : s = 3 ^ a * u) (hc : Nat.Coprime 3 u) :
    let L := 3 ^ (2 * a + 1)
    2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1) ↔ (L - 1) * sigma 1 (u ^ 2) = L * u ^ 2 + 3 := by
  intro L
  have g := local_geom Nat.prime_three (2 * a)
  have step : 2 * sigma 1 (3 ^ (2 * a)) + 1 = L := by
    simpa [L, pow_succ, mul_comm] using g
  have sq : s ^ 2 = 3 ^ (2 * a) * u ^ 2 := by rw [hsu,mul_pow,← pow_mul]; ring_nf
  rw [sq, isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left _).pow_right _),
    show L - 1 = 2 * sigma 1 (3 ^ (2 * a)) by omega]
  dsimp [L]
  rw [pow_succ 3 (2 * a)]
  constructor <;> intro h <;> linarith only [h]

/-- Removing the exact power 3^a leaves only primes strictly above 3^(2a+1),
regardless of the number of distinct prime divisors. -/
theorem prime_gt_three_power {s q : ℕ} (hs : Odd s) (h3 : 3 ∣ s) (hq : q.Prime)
    (hd : q ∣ s) (hne : q ≠ 3) (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) :
    3 ^ (2 * s.factorization 3 + 1) < q := by
  let a := s.factorization 3
  let u := s / 3 ^ a
  let L := 3 ^ (2 * a + 1)
  have hs0 : s ≠ 0 := by obtain ⟨v, hv⟩ := hs; omega
  have ha : 0 < a := Nat.prime_three.factorization_pos_of_dvd hs0 h3
  have hu0 : 0 < u := Nat.ordCompl_pos 3 hs0
  have hsu : s = 3 ^ a * u := (Nat.ordProj_mul_ordCompl_eq_self s 3).symm
  have hc : Nat.Coprime 3 u := Nat.coprime_ordCompl Nat.prime_three hs0
  have hqu : q ∣ u := by
    rw [hsu] at hd
    exact (hq.dvd_mul.mp hd).resolve_left (fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)))
  have hq5 : 5 ≤ q := by have := Nat.odd_iff.mp (hs.of_dvd_nat hd); have := hq.two_le; omega
  obtain ⟨v,hv⟩ := hqu
  let d := q * v ^ 2
  have hv0 : 0 < v := by by_contra! h; simp [hv, show v = 0 by omega] at hu0
  have heq : u ^ 2 = q * d := by rw [hv]; dsimp [d]; ring
  have hdq : q ≤ d := Nat.le_mul_of_pos_right _ (pow_pos hv0 2)
  have hdlt : d < u ^ 2 := by
    rw [heq]; simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (by omega : 0 < d)
  have hm : ({d, u ^ 2} : Finset ℕ) ⊆ (u ^ 2).divisors := by
    intro n hn
    rcases (show n = d ∨ n = u ^ 2 by simpa using hn) with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨heq ▸ dvd_mul_left _ _, by positivity⟩
    · exact Nat.mem_divisors_self _ (by positivity)
  have low : d + u ^ 2 ≤ sigma 1 (u ^ 2) := by
    rw [sigma_one_apply]
    simpa [hdlt.ne] using (sum_le_sum_of_subset (f := id) hm)
  have bal := (three_power_balance_iff hsu hc).mp eqn
  change (L - 1) * sigma 1 (u ^ 2) = L * u ^ 2 + 3 at bal
  have Lpos : 0 < L := pow_pos (by decide) _
  have Lodd : Odd L := (show Odd 3 by decide).pow
  have qodd := Nat.odd_iff.mp (hs.of_dvd_nat hd)
  have hmod := Nat.odd_iff.mp Lodd
  have ne : q ≠ L := fun h => Nat.Prime.not_prime_pow (by omega : 2 ≤ 2 * a + 1) (h ▸ hq : L.Prime)
  change L < q
  by_contra! h
  have step : q + 1 ≤ L - 1 := by omega
  have cap := (Nat.mul_le_mul_left (L - 1) low).trans bal.le
  nlinarith only [cap, Nat.mul_le_mul_right d step, congrArg (fun n => n * u ^ 2)
    (show L - 1 + 1 = L by omega), heq, hdq, hq5]

private theorem forbidden_three_block {s d q : ℕ} (hs : Odd s) (hd : 1 < d) (hq : q.Prime)
    (hq3 : 3 < q) (hr : q % 4 = 3) (factor : q ∣ ∑ i ∈ range d, 3^i)
    (eqn : 2 * sigma 1 (s^2) = 3 * (s^2+1)) : ¬ d ∣ 2 * s.factorization 3 + 1 := by
  rintro ⟨k,hk⟩
  have hs0 : s ≠ 0 := by obtain ⟨v,hv⟩ := hs; omega
  have hf : 0 < s.factorization 3 := by
    by_contra! h
    have dd : d ∣ 1 := ⟨k,by omega⟩
    have := Nat.le_of_dvd (by decide : 0 < 1) dd
    omega
  have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos hf.ne', hs0⟩
  have loc := cofactor_local_dvd hs0 hm
  rw [sigma_one_apply_prime_pow Nat.prime_three,hk] at loc
  have hsig := (factor.trans (geometric_block_dvd 3 d k)).trans loc
  have right : q ∣ 3 * (s^2+1) := eqn ▸ dvd_mul_of_dvd_right hsig 2
  have nd : ¬ q ∣ 3 := fun h => (not_le.mpr hq3) (Nat.le_of_dvd (by decide) h)
  have bad := odd_divisor_mod_four ((hq.dvd_mul.mp right).resolve_left nd) (hq.odd_of_ne_two (by omega))
  omega

/-- A length divisible by five would put 11 into the divisor sum of the
3-power and hence into s²+1. -/
theorem five_not_dvd_three_length {s : ℕ} (hs : Odd s)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) : ¬ 5 ∣ 2 * s.factorization 3 + 1 := by
  exact forbidden_three_block hs (by decide) (by decide : Nat.Prime 11) (by decide) (by decide) (by decide) eqn

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
/-- With 3 occurring once, the target after removing its local factor is 27.
Use the prime ordering to bound the correction by 3/(xy²)². -/
private theorem exact_three_windows {x y z i j : ℕ} (px : x.Prime) (py : y.Prime) (pz : z.Prime)
    (hx : 29 ≤ x) (hxy : x < y) (hyz : y < z) (xb : x < 84) (yb : y < 800)
    (hi : 1 ≤ i ∧ i ≤ 3) (hj : 1 ≤ j ∧ j ≤ 3) :
    let R (q k : ℕ) := ((∑ u ∈ range (2*k+1), q^u : ℕ) : ℚ) / (q:ℚ)^(2*k)
    let U (q : ℕ) := (q:ℚ) / (q-1)
    let A (q k : ℕ) := if k = 3 then U q else R q k
    let L := 26 * R x i * R y j
    let H := 26 * A x i * A y j
    let T := 27 + 3 / ((x:ℚ) * y * y)^2
    27 < 26 * U x * U y * U y →
    L * (1 + 1/(z:ℚ) + 1/(z:ℚ)^2) ≤ T → 27 < H * U z →
      (x = 29 ∧ y = 467 ∧ z = 1979) ∨ (x = 37 ∧ y = 151 ∧ z = 271 ∧ i = 2) := by
  intro R U A L H T hcap hlow hhigh
  let left (l t : ℚ) (y : ℕ) := max (y+1) (⌊l/(t-l)⌋₊ + 1)
  let right (h : ℚ) := ⌊27/(27-h)⌋₊
  let row (x y i j : ℕ) :=
    let l := 26 * R x i * R y j
    let h := 26 * A x i * A y j
    let t := 27 + 3 / ((x:ℚ) * y * y)^2
    t ≤ l ∨ (h < 27 ∧ (List.range (right h + 1 - left l t y)).all (fun k =>
      let z := left l t y + k
      decide (l * (1 + 1/(z:ℚ) + 1/(z:ℚ)^2) ≤ t → 27 < h * U z →
        (z % 2 ≠ 0 ∧ z % 3 ≠ 0 ∧ z % 5 ≠ 0 ∧ z % 11 ≠ 0 ∧ z % 13 ≠ 0) →
        (x = 29 ∧ y = 467 ∧ z = 1979) ∨ (x = 37 ∧ y = 151 ∧ z = 271 ∧ i = 2))) = true)
  let checkPair (x y : ℕ) := x < y → 27 * (x-1) * (y-1)^2 < 26*x*y^2 → y.Prime →
    ∀ I J : Fin 3, row x y (I.val+1) (J.val+1)
  have table : (List.range 84).all (fun x => decide (29 ≤ x → x.Prime →
      (List.range 800).all (fun y => decide (checkPair x y)) = true)) = true := by decide +kernel
  have xgt : (1:ℚ) < x := by exact_mod_cast px.one_lt
  have ygt : (1:ℚ) < y := by exact_mod_cast py.one_lt
  have cap : 27 * (x-1) * (y-1)^2 < 26 * x * y^2 := by
    have capQ : (27:ℚ) * (x-1) * (y-1)^2 < 26 * x * y^2 := by
      dsimp [U] at hcap
      field_simp [show 0 < (x:ℚ)-1 by linarith, show 0 < (y:ℚ)-1 by linarith] at hcap
      linarith only [hcap]
    exact_mod_cast (by simpa [Nat.cast_sub px.pos, Nat.cast_sub py.pos] using capQ :
      (27:ℚ) * ((x-1:ℕ):ℚ) * ((y-1:ℕ):ℚ)^2 < 26 * x * (y:ℚ)^2)
  have hr : row x y i j := by
    have xs := of_decide_eq_true (List.all_eq_true.mp table x (List.mem_range.mpr xb)) hx px
    have ys : checkPair x y := of_decide_eq_true (List.all_eq_true.mp xs y (List.mem_range.mpr yb))
    have hh := ys hxy cap py ⟨i-1,by omega⟩ ⟨j-1,by omega⟩
    simpa only [Nat.sub_add_cancel hi.1, Nat.sub_add_cancel hj.1] using hh
  have pos (q k : ℕ) (hq : 0 < q) : 0 < R q k := by
    have hs : 0 < ∑ u ∈ range (2*k+1), q^u :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr (by omega),by simp⟩
    dsimp [R]; positivity
  have zl : 0 < L := mul_pos (mul_pos (by decide) (pos x i px.pos)) (pos y j py.pos)
  obtain ⟨ltT,lower,upper⟩ := last_prime_interval pz zl hlow hhigh
  rcases hr with bad | ⟨ltH,cells⟩
  · exact (not_le_of_gt ltT bad).elim
  have lo : left L T y ≤ z := max_le (by omega) lower
  have hiZ : z ≤ right H := upper ltH
  have klt : z - left L T y < right H + 1 - left L T y := by omega
  have cell := List.all_eq_true.mp cells (z - left L T y) (List.mem_range.mpr klt)
  let w := left L T y + (z - left L T y)
  change decide (_ → _ → (w % 2 ≠ 0 ∧ w % 3 ≠ 0 ∧ w % 5 ≠ 0 ∧ w % 11 ≠ 0 ∧ w % 13 ≠ 0) → _) = true at cell
  dsimp only [w] at cell
  rw [show left L T y + (z - left L T y) = z by omega] at cell
  have screen (d : ℕ) (hd : 1 < d) (hlt : d < z) : z % d ≠ 0 := by
    intro h
    have := (Nat.dvd_prime pz).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  exact of_decide_eq_true cell hlow hhigh ⟨screen 2 (by decide) (by omega), screen 3 (by decide) (by omega),
    screen 5 (by decide) (by omega), screen 11 (by decide) (by omega), screen 13 (by decide) (by omega)⟩

set_option maxHeartbeats 800000 in
private theorem exact_three_support {u x y z : ℕ} (hu : u ≠ 0) (hx : 29 ≤ x)
    (hxy : x < y) (hyz : y < z) (supp : u.primeFactors = {x,y,z})
    (bal : 26 * sigma 1 (u ^ 2) = 27 * u ^ 2 + 3) :
    (x = 29 ∧ y = 467 ∧ z = 1979) ∨ (x = 37 ∧ y = 151 ∧ z = 271 ∧ u.factorization x = 2) := by
  let f := u.factorization
  let R (q k : ℕ) := ((∑ v ∈ range (2*k+1), q^v : ℕ) : ℚ) / (q:ℚ)^(2*k)
  let U (q : ℕ) := (q:ℚ)/(q-1)
  let A (q k : ℕ) := if k = 3 then U q else R q k
  let i := min (f x) 3
  let j := min (f y) 3
  have mx : x ∈ u.primeFactors := by simp [supp]
  have my : y ∈ u.primeFactors := by simp [supp]
  have mz : z ∈ u.primeFactors := by simp [supp]
  have px := Nat.prime_of_mem_primeFactors mx
  have py := Nat.prime_of_mem_primeFactors my
  have pz := Nat.prime_of_mem_primeFactors mz
  have expPos {q : ℕ} (m : q ∈ u.primeFactors) : 1 ≤ f q :=
    (Nat.prime_of_mem_primeFactors m).factorization_pos_of_dvd hu (Nat.dvd_of_mem_primeFactors m)
  have num := sigma_square_product hu
  have den : u ^ 2 = ∏ q ∈ u.primeFactors, q ^ (2 * f q) := by
    simpa [f, Nat.factorization_pow, Nat.primeFactors_pow] using
      (Nat.prod_primeFactors_pow_factorization (pow_ne_zero 2 hu))
  have root := Nat.prod_primeFactors_pow_factorization hu
  simp [supp, hxy.ne, hyz.ne, (hxy.trans hyz).ne] at num den root
  have size : x * y * y ≤ u := by
    rw [root, ← mul_assoc]
    have onePow {q : ℕ} (m : q ∈ u.primeFactors) : q ≤ q^(f q) := by
      simpa using Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors m).pos (expPos m)
    exact Nat.mul_le_mul (Nat.mul_le_mul (onePow mx) (onePow my)) (hyz.le.trans (onePow mz))
  have eqQ : 26 * ((sigma 1 (u^2) : ℕ) : ℚ) = 27 * (u:ℚ)^2 + 3 := by exact_mod_cast bal
  have denQ : (u:ℚ)^2 = (x:ℚ)^(2*f x) * ((y:ℚ)^(2*f y) * (z:ℚ)^(2*f z)) := by exact_mod_cast den
  have ratioEq : 26 * R x (f x) * R y (f y) * R z (f z) = 27 + 3/(u:ℚ)^2 := by
    have ratio (q : ℕ) (hp : q.Prime) : R q (f q) = ((sigma 1 (q^(2*f q)):ℕ):ℚ)/(q:ℚ)^(2*f q) := by
      simp [R, sigma_one_apply_prime_pow hp]
    rw [ratio x px, ratio y py, ratio z pz]
    calc
      _ = (26 * ((sigma 1 (u^2):ℕ):ℚ))/(u:ℚ)^2 := by rw [num,denQ]; push_cast; ring
      _ = _ := by rw [eqQ]; field_simp
  have rp (q k : ℕ) : 0 ≤ R q k := by dsimp [R]; positivity
  have up {q : ℕ} (hp : q.Prime) : R q (f q) ≤ U q := (local_ratio_bounds hp (le_refl (f q))).2
  have trunc {q : ℕ} (hp : q.Prime) : R q (f q) ≤ A q (min (f q) 3) := by
    dsimp only [A]; split_ifs
    · exact up hp
    · rw [min_eq_left (by omega)]
  have anti {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) : U b ≤ U a := by
    have h1 : (1:ℚ) < a := by exact_mod_cast ha
    have h2 : (a:ℚ) ≤ b := by exact_mod_cast hab
    exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
  have bound {a b c : ℚ} (ha : R x (f x) ≤ a) (hb : R y (f y) ≤ b) (hc : R z (f z) ≤ c) :
      27 < 26 * a * b * c := by
    have apos := (rp x (f x)).trans ha
    have bpos := (rp y (f y)).trans hb
    have h := mul_le_mul (mul_le_mul_of_nonneg_left ha (by decide : (0:ℚ) ≤ 26)) hb (rp y _) (by positivity)
    have h' := mul_le_mul h hc (rp z _) (by positivity)
    rw [ratioEq] at h'
    exact (lt_add_of_pos_right _ (div_pos (by decide) (sq_pos_of_ne_zero (by exact_mod_cast hu)))).trans_le h'
  have xb : x < 84 := by
    by_contra! h
    have cap : 27 < 26 * U 84 * U 84 * U 84 :=
      bound ((up px).trans (anti (by decide) h)) ((up py).trans (anti (by decide) (by omega)))
        ((up pz).trans (anti (by decide) (by omega)))
    norm_num [U] at cap
  have yb : y < 800 := by
    by_contra! h
    have cap : 27 < 26 * U 29 * U 800 * U 800 :=
      bound ((up px).trans (anti (by decide) hx)) ((up py).trans (anti (by decide) h))
        ((up pz).trans (anti (by decide) (by omega)))
    norm_num [U] at cap
  have lower : 26 * R x i * R y j * R z 1 ≤ 27 + 3/(u:ℚ)^2 := by
    rw [← ratioEq]
    have h1 : R x i ≤ R x (f x) := (local_ratio_bounds px (min_le_left _ _)).1
    have h2 : R y j ≤ R y (f y) := (local_ratio_bounds py (min_le_left _ _)).1
    have h3 : R z 1 ≤ R z (f z) := (local_ratio_bounds pz (expPos mz)).1
    have hxy' := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by decide : (0:ℚ) ≤ 26)) h2 (rp y _)
      (mul_nonneg (by decide) (rp x _))
    exact mul_le_mul hxy' h3 (rp z _) (mul_nonneg (mul_nonneg (by decide) (rp x _)) (rp y _))
  have z0 : (z:ℚ) ≠ 0 := by exact_mod_cast pz.ne_zero
  have lastRatio : R z 1 = 1 + 1/(z:ℚ) + 1/(z:ℚ)^2 := by
    norm_num [R, sum_range_succ]
    field_simp
    ring
  rw [lastRatio] at lower
  have sizeQ : (x:ℚ)*y*y ≤ u := by exact_mod_cast size
  have xpos : (0:ℚ) < x := by exact_mod_cast px.pos
  have ypos : (0:ℚ) < y := by exact_mod_cast py.pos
  have low := lower.trans (add_le_add (le_refl (27:ℚ)) (div_le_div_of_nonneg_left
    (by decide : (0:ℚ) ≤ 3) (by positivity : 0 < ((x:ℚ)*y*y)^2) (by gcongr)))
  have hi : 1 ≤ i ∧ i ≤ 3 := by dsimp [i]; have := expPos mx; omega
  have hj : 1 ≤ j ∧ j ≤ 3 := by dsimp [j]; have := expPos my; omega
  have candidates := exact_three_windows px py pz hx hxy hyz xb yb hi hj
    (bound (up px) (up py) ((up pz).trans (anti py.one_lt hyz.le))) low
    (bound (trunc px) (trunc py) (up pz))
  refine candidates.imp id ?_
  rintro ⟨ex,ey,ez,hi2⟩
  exact ⟨ex,ey,ez,show f x = 2 by dsimp [i] at hi2; omega⟩

private theorem four_prime_three_exponent_ne_one {s : ℕ} (hs : Odd s) (hc : s.primeFactors.card = 4)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) : s.factorization 3 ≠ 1 := by
  intro ha
  have hs0 : s ≠ 0 := by obtain ⟨v,hv⟩ := hs; omega
  let u := s / 3 ^ s.factorization 3
  have hu : u ≠ 0 := (Nat.ordCompl_pos 3 hs0).ne'
  have hsu : s = 3 * u := by
    have h := (Nat.ordProj_mul_ordCompl_eq_self s 3).symm
    change s = 3 ^ s.factorization 3 * u at h
    simpa only [ha,pow_one] using h
  have cp : Nat.Coprime 3 u := Nat.coprime_ordCompl Nat.prime_three hs0
  have hm3 : 3 ∉ u.primeFactors := fun m =>
    (Nat.prime_three.coprime_iff_not_dvd.mp cp) (Nat.dvd_of_mem_primeFactors m)
  have card : u.primeFactors.card = 3 := by
    rw [hsu,cp.primeFactors_mul,Nat.prime_three.primeFactors,singleton_union,card_insert_of_notMem hm3] at hc
    omega
  obtain ⟨x,y,z,hxy,hyz,supp⟩ := sorted_three_primes u.primeFactors card
  have mx : x ∈ u.primeFactors := by simp [supp]
  have dx := Nat.dvd_of_mem_primeFactors mx
  have ud : u ∣ s := hsu ▸ dvd_mul_left _ _
  have d3 : 3 ∣ s := hsu ▸ dvd_mul_right _ _
  have hxn : x ≠ 3 := fun h => hm3 (h ▸ mx)
  have hxb := prime_gt_three_power hs d3 (Nat.prime_of_mem_primeFactors mx) (dx.trans ud) hxn eqn
  rw [ha] at hxb
  have hx := Nat.odd_iff.mp (hs.of_dvd_nat (dx.trans ud))
  have bal : 26 * sigma 1 (u^2) = 27 * u^2 + 3 :=
    (three_power_balance_iff (by simpa only [pow_one] using hsu : s = 3 ^ 1 * u) cp).mp eqn
  have cases := exact_three_support hu (by omega : 29 ≤ x) hxy hyz supp bal
  obtain ⟨p,e,t,hst,hp,hp12,he,_,ht1,_,hcop,_⟩ := candidate_cases hs eqn
  have hps : p ∣ s := hst ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : e ≠ 0)) _
  rw [hsu] at hps
  have hpu := (hp.dvd_mul.mp hps).resolve_left (fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    omega)
  have mem := Nat.mem_primeFactors.mpr ⟨hp,hpu,hu⟩
  rw [supp] at mem
  simp only [mem_insert,mem_singleton] at mem
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,hf⟩
  · omega
  · have hp37 : p = 37 := by omega
    subst p
    have val : s.factorization 37 = e := by
      rw [hst, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (by omega), Finsupp.add_apply,
        Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop), add_zero]
    rw [hsu, Nat.factorization_mul (by decide) hu, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 37 ∣ 3), zero_add,hf] at val
    omega

/-- Every four-prime root is divisible by 27. Each of the other three primes
is larger than 3^(2a+1), where a is the exact exponent of 3 in the root. -/
theorem four_prime_three_power {s : ℕ} (hs : Odd s) (hc : s.primeFactors.card = 4)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) :
    27 ∣ s ∧ ¬ 5 ∣ 2 * s.factorization 3 + 1 ∧
      ∀ q ∈ s.primeFactors, q ≠ 3 → 3 ^ (2 * s.factorization 3 + 1) < q := by
  have hs0 : s ≠ 0 := by obtain ⟨v,hv⟩ := hs; omega
  have h3 := three_dvd_of_four_prime_root hs hc eqn
  have pos := Nat.prime_three.factorization_pos_of_dvd hs0 h3
  have ne1 := four_prime_three_exponent_ne_one hs hc eqn
  have len := five_not_dvd_three_length hs eqn
  refine ⟨(Nat.prime_three.pow_dvd_iff_le_factorization hs0).mpr (by omega : 3 ≤ s.factorization 3),len,?_⟩
  exact fun q hq hne => prime_gt_three_power hs h3 (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq) hne eqn

/-- At least one of the three primes left after removing 3^a lies below 3L.
Above that threshold even three limiting geometric ratios give too small a product. -/
private theorem small_prime_after_three {u L : ℕ} (hu : u ≠ 0) (hL : 1 < L) (hc : u.primeFactors.card = 3)
    (bal : (L-1) * sigma 1 (u^2) = L * u^2 + 3) :
    ∃ q ∈ u.primeFactors, q < 3 * L := by
  by_contra! large
  let Q := (3 * (L:ℚ)) / (3*L-1)
  have Lgt : (1:ℚ) < L := by exact_mod_cast hL
  have Qden : (0:ℚ) < 3*L-1 := by linarith

  have cap : (∏ q ∈ u.primeFactors, (q:ℚ) / (q-1)) ≤ Q^3 := by
    calc
      _ ≤ ∏ _q ∈ u.primeFactors, Q := by
        apply prod_le_prod
        · intro q hq
          have : (1:ℚ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt
          exact div_nonneg (by positivity) (by linarith)
        · intro q hq
          have h : (3:ℚ)*L ≤ q := by exact_mod_cast large q hq
          exact (div_le_div_iff₀ (by linarith) Qden).mpr (by nlinarith only [h])
      _ = _ := by simp [hc]
  have limit : ((L:ℚ)-1) * Q^3 ≤ L := by
    dsimp [Q]
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos Qden 3)]
    nlinarith only [mul_nonneg (by positivity : (0:ℚ) ≤ L) (by linarith : 0 ≤ 9*(L:ℚ)-1)]
  have hb := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast [Nat.cast_sub hL.le] at hb
  have total := (sigma_euler_bound hu).trans (mul_le_mul_of_nonneg_left cap (sq_nonneg (u:ℚ)))
  nlinarith only [hb, mul_le_mul_of_nonneg_left total (sub_pos.mpr Lgt).le,
    mul_le_mul_of_nonneg_right limit (sq_nonneg (u:ℚ))]

private theorem lower_integer_window {l b z : ℕ} (hl : 3 < l)
    (low : l*(z*z+z+1) ≤ b*(z*z)+3) :
    l < b ∧ l/(b-l) < z ∧ ∀ w, z ≤ w → l*(w+1) ≤ (b-l)*w*w+3 := by
  have lt : l < b := by
    by_contra! h
    nlinarith only [low, Nat.mul_le_mul_right (z*z) h, hl, Nat.zero_le (l*z)]
  have add := Nat.sub_add_cancel lt.le
  have first : l < (b-l)*z := by
    by_contra! h
    nlinarith only [low, Nat.mul_le_mul_right z h, congrArg (· * (z*z)) add, hl]
  refine ⟨lt,(Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt lt)).mpr (by simpa [mul_comm] using first),?_⟩
  intro w hw
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hw
  have base : l*(z+1) ≤ (b-l)*z*z+3 := by nlinarith only [low,congrArg (· * (z*z)) add]
  calc
    l*(z+k+1) = l*(z+1)+l*k := by ring
    _ ≤ (b-l)*z*z+3+((b-l)*z)*k := Nat.add_le_add base (Nat.mul_le_mul_right k first.le)
    _ ≤ _ := by nlinarith only [Nat.zero_le ((b-l)*k*z), Nat.zero_le ((b-l)*k*k)]

private theorem upper_integer_window {c h z : ℕ} (hz : 0 < z) (hc : h < c)
    (high : c*(z-1) < h*z) : z ≤ (c-1)/(c-h) := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hc)).mpr
  have g : (c-h)*z < c := by
    nlinarith only [high,congrArg (· * z) (Nat.sub_add_cancel hc.le),
      congrArg (c * ·) (Nat.sub_add_cancel hz)]
  rw [mul_comm]; omega

private theorem middle_integer_window {x y z : ℕ} (hx : 2187 < x) (hxy : x < y) (hyz : y < z)
    (low : 2186*(x*x+x+1)*(y*y+y+1)*(z*z+z+1) ≤ 2187*(x*x)*(y*y)*(z*z)+3)
    (high : 2187*(x-1)*(y-1)*(z-1) < 2186*x*y*z) :
    x < 6561 ∧ 2186*(x*x+x+1)/(2187*x*x-2186*(x*x+x+1)) < y ∧ y ≤ 4374*(x-1)/(x-2187) := by
  have x1 : x-1+1=x := by omega
  have y1 : y-1+1=y := by omega
  have z1 : z-1+1=z := by omega
  have yz : (y-1)*z ≤ (z-1)*y := by
    nlinarith only [congrArg (· * z) y1,congrArg (· * y) z1,hyz]
  have cap : 2187*(x-1)*(y-1)*(y-1) < 2186*x*y*y := by
    apply Nat.lt_of_mul_lt_mul_right (a := z)
    nlinarith only [Nat.mul_le_mul_left (2187*(x-1)*(y-1)) yz,Nat.mul_lt_mul_of_pos_right high
      (by omega : 0 < y)]
  have gap : (x-2187)*y < 4374*(x-1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := y)
    nlinarith only [cap,congrArg (fun n => n*y^2) (Nat.sub_add_cancel hx.le),
      congrArg (fun n => n*y^2) x1,congrArg (fun n => 2187*(x-1)*n)
        (show (y-1)*(y-1)+2*y=y*y+1 by nlinarith only [congrArg (· * (y-1)) y1,congrArg (· * y) y1,y1]),
      Nat.zero_le (x-1)]
  have xb : x < 6561 := by
    by_contra! h
    have hg : 4374 ≤ x-2187 := by clear * - h; omega
    have hmul := Nat.mul_le_mul hg hxy.le
    omega
  have firstTwo : 2186*(x*x+x+1)*(y*y+y+1) ≤ (2187*x*x)*(y*y)+3 := by
    have zp : 0 < z := by omega
    apply Nat.le_of_mul_le_mul_right (c := z*z) _ (mul_pos zp zp)
    have up := Nat.mul_le_mul_left (2186*(x*x+x+1)*(y*y+y+1)) (show z*z ≤ z*z+z+1 by omega)
    have pos : 0 < z*z := by positivity
    nlinarith only [low,up,pos]
  exact ⟨xb,(lower_integer_window (by nlinarith only [Nat.zero_le (x*x),hx] : 3 < 2186*(x*x+x+1)) firstTwo).2.1,
    (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hx)).mpr (by simpa [mul_comm] using gap.le)⟩

/-- Each entry contains a lower and an upper fraction for a local divisor-sum ratio.
The first two entries are exact. The third uses the ratio at exponent 3 below
and the geometric limit q/(q−1) above. The lower denominator always divides the actual power. -/
private theorem geometric_entries {q f : ℕ} (hp : q.Prime) (hf : 0 < f) :
    let p := q*q
    let s := p+q+1
    let t := s*p+q+1
    let entries : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
      [((s,p),(s,p)), ((t,p*p),(t,p*p)), ((t*p+q+1,p*p*p),(q,q-1))]
    let P := q ^ (2*f)
    let S := sigma 1 P
    let valid (X : (ℕ × ℕ) × (ℕ × ℕ)) := 0 < X.1.1 ∧ 0 < X.2.2 ∧ X.1.2 ≤ P ∧
      X.1.1*P ≤ X.1.2*S ∧ X.2.2*S ≤ X.2.1*P
    valid ((s,p),(q,q-1)) ∧ ∃ X ∈ entries, valid X := by
  intro p s t entries P S valid
  have lower (k : ℕ) (hk : k ≤ f) :
      sigma 1 (q^(2*k)) * P ≤ q^(2*k) * S := by
    have g := local_geom hp (2*k)
    have h : (q-1)*S+1 = q*P := local_geom hp (2*f)
    have powLe : q^(2*k) ≤ P := Nat.pow_le_pow_right hp.pos (by omega)
    apply Nat.le_of_mul_le_mul_left (c := q-1) _ (by have := hp.one_lt; omega)
    nlinarith only [congrArg (· * P) g, congrArg (· * q^(2*k)) h, powLe]
  have upper : (q-1)*S ≤ q*P := by have h : (q-1)*S+1 = q*P := local_geom hp (2*f); omega
  have one : sigma 1 (q^2) = s := by rw [sigma_one_apply_prime_pow hp]; simp [s,p,sum_range_succ]; ring
  have two : sigma 1 (q^4) = t := by rw [sigma_one_apply_prime_pow hp]; simp [t,s,p,sum_range_succ]; ring
  have three : sigma 1 (q^6) = t*p+q+1 := by rw [sigma_one_apply_prime_pow hp]; simp [t,s,p,sum_range_succ]; ring
  have p1 : q^2 = p := pow_two _
  have p2 : q^4 = p*p := by dsimp [p]; ring
  have p3 : q^6 = p*p*p := by dsimp [p]; ring
  have qpos := hp.pos
  have dpos : 0 < q-1 := by have := hp.one_lt; omega
  have ppos : 0 < p := mul_pos qpos qpos
  have spos : 0 < s := by dsimp [s]; omega
  have tpos : 0 < t := by dsimp [t]; positivity
  have pl : p ≤ P := p1 ▸ Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ 2*f)
  have low1 := lower 1 hf
  norm_num only [Nat.reduceMul] at low1
  rw [one,p1] at low1
  refine ⟨⟨spos,dpos,pl,low1,upper⟩,?_⟩
  rcases (show f = 1 ∨ f = 2 ∨ 3 ≤ f by omega) with h | h | h
  · refine ⟨((s,p),(s,p)), by simp [entries], ?_⟩
    dsimp only [valid, P, S]
    rw [h,show 2*1=2 by decide,one,p1]
    exact ⟨spos,ppos,le_rfl,by rw [mul_comm],by rw [mul_comm]⟩
  · refine ⟨((t,p*p),(t,p*p)), by simp [entries], ?_⟩
    dsimp only [valid, P, S]
    rw [h,show 2*2=4 by decide,two,p2]
    exact ⟨tpos,mul_pos ppos ppos,le_rfl,by rw [mul_comm],by rw [mul_comm]⟩
  · have low3 := lower 3 h
    norm_num only [Nat.reduceMul] at low3
    rw [three,p3] at low3
    exact ⟨((t*p+q+1,p*p*p),(q,q-1)),by simp [entries],
      by exact ⟨show 0 < t*p+q+1 by omega,dpos,p3 ▸ Nat.pow_le_pow_right hp.pos (by omega : 6 ≤ 2*f),low3,upper⟩⟩

private theorem three_box_bounds {A C P Q R S T U : ℕ} (p : 0 < P) (q : 0 < Q) (r : 0 < R)
    (bal : A*(S*T*U) = C*(P*Q*R)+3) (X Y Z : (ℕ × ℕ) × (ℕ × ℕ))
    (vx : 0 < X.1.1 ∧ 0 < X.2.2 ∧ X.1.2 ≤ P ∧ X.1.1*P ≤ X.1.2*S ∧ X.2.2*S ≤ X.2.1*P)
    (vy : 0 < Y.1.1 ∧ 0 < Y.2.2 ∧ Y.1.2 ≤ Q ∧ Y.1.1*Q ≤ Y.1.2*T ∧ Y.2.2*T ≤ Y.2.1*Q)
    (vz : 0 < Z.1.1 ∧ 0 < Z.2.2 ∧ Z.1.2 ≤ R ∧ Z.1.1*R ≤ Z.1.2*U ∧ Z.2.2*U ≤ Z.2.1*R) :
    A*X.1.1*Y.1.1*Z.1.1 ≤ C*X.1.2*Y.1.2*Z.1.2+3 ∧ C*X.2.2*Y.2.2*Z.2.2 < A*X.2.1*Y.2.1*Z.2.1 := by
  have pos := mul_pos (mul_pos p q) r
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := P*Q*R) _ pos
    have prod := Nat.mul_le_mul (Nat.mul_le_mul vx.2.2.2.1 vy.2.2.2.1) vz.2.2.2.1
    have size := Nat.mul_le_mul (Nat.mul_le_mul vx.2.2.1 vy.2.2.1) vz.2.2.1
    nlinarith only [Nat.mul_le_mul_left A prod,congrArg (· * (X.1.2*Y.1.2*Z.1.2)) bal,size]
  · apply Nat.lt_of_mul_lt_mul_right (a := P*Q*R)
    have prod := Nat.mul_le_mul (Nat.mul_le_mul vx.2.2.2.2 vy.2.2.2.2) vz.2.2.2.2
    have hpos := mul_pos (mul_pos vx.2.1 vy.2.1) vz.2.1
    nlinarith only [Nat.mul_le_mul_left A prod,congrArg (· * (X.2.2*Y.2.2*Z.2.2)) bal,hpos]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
/-- Integer certificate for all ordered first and second primes. For the largest prime z,
the two lower fractions give l(z²+z+1) ≤ (d+l)z²+3. The upper fractions give
c(z−1) < hz, hence z ≤ w when c > h. If the lower inequality fails at w, it fails
throughout the interval. In every remaining fine row the endpoints agree, so only
z = w needs the three possible local bounds. -/
private theorem excluded_2187_rows {x y : ℕ} (px : x.Prime) (py : y.Prime)
    (hx : 2187 < x) (xb : x < 6561) (hxy : x < y)
    (yl : 2186 * (x*x+x+1) / (2187*x*x - 2186*(x*x+x+1)) < y)
    (yh : y ≤ 4374*(x-1)/(x-2187)) :
    let coarse (q : ℕ) := ((q*q+q+1, q*q), (q, q-1))
    let entries (q : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
      let p := q*q
      let s := p+q+1
      let t := s*p+q+1
      [((s,p),(s,p)), ((t,p*p),(t,p*p)), ((t*p+q+1,p*p*p),(q,q-1))]
    let row (y : ℕ) (X Y : (ℕ × ℕ) × (ℕ × ℕ)) (fine : Bool) :=
      let l := 2186 * X.1.1 * Y.1.1
      let d := 2187 * X.1.2 * Y.1.2 - l
      let h := 2186 * X.2.1 * Y.2.1
      let c := 2187 * X.2.2 * Y.2.2
      if d = 0 then true else if c ≤ h then false else
        let w := (c-1)/(c-h)
        if w ≤ y ∨ d*w*w+3 < l*(w+1) then true else
          fine && decide (w ≤ max (y+1) (l/d+1)) && (entries w).all (fun Z =>
            decide (l*Z.1.1 > (d+l)*Z.1.2+3 ∨ h*Z.2.1 ≤ c*Z.2.2))
    row y (coarse x) (coarse y) false ||
      (entries x).all (fun X => row y X (coarse y) false || (entries y).all (fun Y => row y X Y true)) := by
  intro coarse entries row
  let pair (x y : ℕ) := row y (coarse x) (coarse y) false ||
    (entries x).all (fun X => row y X (coarse y) false || (entries y).all (fun Y => row y X Y true))
  -- Product of the primes up to 800. The divisibility check below proves that
  -- every prime in either search interval passes this gcd test.
  let K : ℕ := 468405945691230122082552154507771119834390665276571642098039242897988331047759657246743920587707038738581673615379942781905304971093178687760838827377684382162234213457490285552993515609716889055339546621883883956670689571966765071949122838217955191272461334371217858490868099798621835205156211529050798512840706877961950179815310
  let lo (x : ℕ) := max x (2186*(x*x+x+1)/(2187*x*x-2186*(x*x+x+1)))
  let start (x : ℕ) := 2*((lo x+1)/2)+1
  let hi (x : ℕ) := 4374*(x-1)/(x-2187)
  -- Check odd y in blocks of 128. The final block may extend past hi x.
  let test (x : ℕ) := if x.gcd K = 1 then
    (List.range ((hi x + 1 - start x)/256+1)).all (fun b => (List.range 128).all (fun j =>
      let y := start x + 256*b + 2*j
      if y.gcd K = 1 then pair x y else true)) else true
  have allRows (b : Fin 274) : (List.range 16).all (fun i => test (2188 + 16*b.val+i)) = true := by
    fin_cases b <;> decide +kernel
  have divides : K ∣ Nat.factorial 800 := by decide +kernel
  have ok {q : ℕ} (pq : q.Prime) (hq : 800 < q) : q.gcd K = 1 :=
    (pq.coprime_iff_not_dvd.mpr fun d => (not_le.mpr hq) (pq.dvd_factorial.mp (d.trans divides)))
  have h := List.all_eq_true.mp (allRows ⟨(x-2188)/16,by omega⟩) ((x-2188)%16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change test (2188 + 16*((x-2188)/16)+(x-2188)%16) = true at h
  rw [show 2188 + 16*((x-2188)/16)+(x-2188)%16 = x by omega] at h
  dsimp only [test] at h
  rw [if_pos (ok px (by omega))] at h
  have hodd := Nat.odd_iff.mp (py.odd_of_ne_two (by omega))
  have hlo : lo x < y := max_lt hxy yl
  have hs : start x ≤ y := by dsimp [start]; omega
  have heven : (y - start x) % 2 = 0 := by dsimp [start] at *; omega
  have hhi : y ≤ hi x := yh
  let k := (y - start x)/2
  have hb : k/128 < (hi x + 1 - start x)/256+1 := by dsimp [k]; omega
  have sub := List.all_eq_true.mp h (k/128) (List.mem_range.mpr hb)
  have cell := List.all_eq_true.mp sub (k%128) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have ix : start x + 256*(k/128) + 2*(k%128) = y := by dsimp [k]; omega
  change (if (start x + 256*(k/128) + 2*(k%128)).gcd K = 1 then
    pair x (start x + 256*(k/128) + 2*(k%128)) else true) = true at cell
  rw [ix,if_pos (ok py (by omega))] at cell
  exact cell

/-- With 3 occurring to exponent three in a four-prime root, no choice of
the other three primes or their positive exponents satisfies the residual equation. -/
theorem no_2187_three_prime_balance {x y z i j k : ℕ} (px : x.Prime) (py : y.Prime) (pz : z.Prime)
    (hx : 2187 < x) (hxy : x < y) (hyz : y < z) (ei : 0 < i) (ej : 0 < j) (ek : 0 < k) :
    2186 * (sigma 1 (x^(2*i)) * sigma 1 (y^(2*j)) * sigma 1 (z^(2*k))) ≠
      2187 * (x^(2*i) * y^(2*j) * z^(2*k)) + 3 := by
  intro bal
  let coarse (q : ℕ) := ((q*q+q+1, q*q), (q, q-1))
  let entries (q : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
    let p := q*q
    let s := p+q+1
    let t := s*p+q+1
    [((s,p),(s,p)), ((t,p*p),(t,p*p)), ((t*p+q+1,p*p*p),(q,q-1))]
  let row (y : ℕ) (X Y : (ℕ × ℕ) × (ℕ × ℕ)) (fine : Bool) :=
    let l := 2186 * X.1.1 * Y.1.1
    let d := 2187 * X.1.2 * Y.1.2 - l
    let h := 2186 * X.2.1 * Y.2.1
    let c := 2187 * X.2.2 * Y.2.2
    if d = 0 then true else if c ≤ h then false else
      let w := (c-1)/(c-h)
      if w ≤ y ∨ d*w*w+3 < l*(w+1) then true else
        fine && decide (w ≤ max (y+1) (l/d+1)) && (entries w).all (fun Z =>
          decide (l*Z.1.1 > (d+l)*Z.1.2+3 ∨ h*Z.2.1 ≤ c*Z.2.2))
  let valid (q f : ℕ) (X : (ℕ × ℕ) × (ℕ × ℕ)) :=
    let P := q^(2*f)
    let S := sigma 1 P
    0 < X.1.1 ∧ 0 < X.2.2 ∧ X.1.2 ≤ P ∧ X.1.1*P ≤ X.1.2*S ∧ X.2.2*S ≤ X.2.1*P
  have choices {q f : ℕ} (hp : q.Prime) (hf : 0 < f) :
      valid q f (coarse q) ∧ ∃ X ∈ entries q, valid q f X := geometric_entries hp hf
  obtain ⟨cx,X,mx,vx⟩ := choices px ei
  obtain ⟨cy,Y,my,vy⟩ := choices py ej
  obtain ⟨cz,Z,mz,vz⟩ := choices pz ek
  have bounds {X Y Z} (vx : valid x i X) (vy : valid y j Y) (vz : valid z k Z) :=
    three_box_bounds (pow_pos px.pos (2*i)) (pow_pos py.pos (2*j)) (pow_pos pz.pos (2*k)) bal X Y Z vx vy vz
  obtain ⟨l0,h0⟩ := bounds cx cy cz
  obtain ⟨xb,yl,yh⟩ := middle_integer_window hx hxy hyz l0 h0
  have cert := excluded_2187_rows px py hx xb hxy yl yh
  change (row y (coarse x) (coarse y) false ||
    (entries x).all (fun X => row y X (coarse y) false || (entries y).all (fun Y => row y X Y true))) = true at cert
  have live {X Y} (vX : valid x i X) (vY : valid y j Y) (fine : Bool) : row y X Y fine ≠ true := by
    intro rejected
    let l := 2186 * X.1.1 * Y.1.1
    let b := 2187 * X.1.2 * Y.1.2
    let h := 2186 * X.2.1 * Y.2.1
    let c := 2187 * X.2.2 * Y.2.2
    let w := (c-1)/(c-h)
    change (if b-l = 0 then true else if c ≤ h then false else
      if w ≤ y ∨ (b-l)*w*w+3 < l*(w+1) then true else
        fine && decide (w ≤ max (y+1) (l/(b-l)+1)) && (entries w).all (fun V =>
          decide (l*V.1.1 > (b-l+l)*V.1.2+3 ∨ h*V.2.1 ≤ c*V.2.2))) = true at rejected
    obtain ⟨low,high⟩ := bounds vX vY cz
    change l*(z*z+z+1) ≤ b*(z*z)+3 at low
    change c*(z-1) < h*z at high
    have hl : 3 < l := by
      have hh := mul_pos vX.1 vY.1
      dsimp [l]; nlinarith only [hh]
    obtain ⟨lt,lz,mon⟩ := lower_integer_window hl low
    rw [if_neg (Nat.sub_pos_of_lt lt).ne'] at rejected
    by_cases hc : c ≤ h
    · simp only [if_pos hc, Bool.false_eq_true] at rejected
    rw [if_neg hc] at rejected
    have zw : z ≤ w := upper_integer_window pz.pos (by omega) high
    have keep : ¬ (w ≤ y ∨ (b-l)*w*w+3 < l*(w+1)) := by have := mon w zw; omega
    rw [if_neg keep] at rejected
    obtain ⟨head,cells⟩ := Bool.and_eq_true_iff.mp rejected
    have small := of_decide_eq_true (Bool.and_eq_true_iff.mp head).2
    have eq : w = z := by have hmax : max (y+1) (l/(b-l)+1) ≤ z := max_le (by omega) (by omega); omega
    rw [eq] at cells
    have bad := of_decide_eq_true (List.all_eq_true.mp cells Z mz)
    rw [Nat.sub_add_cancel lt.le] at bad
    obtain ⟨lo,hi⟩ := bounds vX vY vz
    change l*Z.1.1 ≤ b*Z.1.2+3 at lo
    change c*Z.2.2 < h*Z.2.1 at hi
    exact bad.elim (not_lt_of_ge lo) (not_le_of_gt hi)
  have cells := (Bool.or_eq_true_iff.mp cert).resolve_left (live cx cy false)
  have ys := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp cells X mx)).resolve_left (live vx cy false)
  exact live vx vy true (List.all_eq_true.mp ys Y my)

/-- For a = 3 the balance implies u² = −3 modulo the prime 1093.
Its two square roots are 303 and −303. -/
private theorem first_three_power_residues {u : ℕ} (bal : 2186 * sigma 1 (u ^ 2) = 2187 * u ^ 2 + 3) :
    u % 1093 = 303 ∨ u % 1093 = 790 := by
  have negRoot : -(303 : ZMod 1093) = (790 : ℕ) := by decide
  have h := congrArg (fun n : ℕ => (n : ZMod 1093)) bal
  push_cast at h
  rw [show (2186 : ZMod 1093) = 0 by decide, zero_mul,
    show (2187 : ZMod 1093) = 1 by decide, one_mul] at h
  have root : (303 : ZMod 1093)^2 + 3 = 0 := by decide
  have sq : (u : ZMod 1093)^2 = 303^2 := by linear_combination -h - root
  have : Fact (Nat.Prime 1093) := ⟨by norm_num⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq | eq
  · exact Or.inl ((ZMod.natCast_eq_natCast_iff' u 303 1093).mp eq)
  · exact Or.inr ((ZMod.natCast_eq_natCast_iff' u 790 1093).mp (eq.trans negRoot))

/-- The smallest surviving exponent of 3 gives two residue classes and an
explicit divisor-sum equation. Every other four-prime root has exponent at least four. -/
theorem four_prime_three_exponent_cases {s : ℕ} (hs : Odd s) (hc : s.primeFactors.card = 4)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) :
    let a := s.factorization 3
    let u := s / 3 ^ a
    (a = 3 ∧ 2186 * sigma 1 (u ^ 2) = 2187 * u ^ 2 + 3 ∧ (u % 1093 = 303 ∨ u % 1093 = 790)) ∨
      (4 ≤ a ∧ ¬ 5 ∣ 2 * a + 1) := by
  intro a u
  have hs0 : s ≠ 0 := by obtain ⟨v,hv⟩ := hs; omega
  obtain ⟨h27,len,_⟩ := four_prime_three_power hs hc eqn
  have ha : 3 ≤ a := (Nat.prime_three.pow_dvd_iff_le_factorization hs0).mp h27
  by_cases h : a = 3
  · have hsu : s = 3 ^ a * u := (Nat.ordProj_mul_ordCompl_eq_self s 3).symm
    have b := (three_power_balance_iff hsu (Nat.coprime_ordCompl Nat.prime_three hs0)).mp eqn
    rw [h] at b
    exact Or.inl ⟨h,b,first_three_power_residues b⟩
  · exact Or.inr ⟨by omega,len⟩

/-- Removing 27 from a four-prime root never gives the required three-prime balance. -/
theorem four_le_three_exponent {s : ℕ} (hs : Odd s) (hc : s.primeFactors.card = 4)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) : 4 ≤ s.factorization 3 := by
  let a := s.factorization 3
  let u := s / 3 ^ a
  rcases four_prime_three_exponent_cases hs hc eqn with ⟨ha,bal,_⟩ | ⟨ha,_⟩
  · exfalso
    have hs0 : s ≠ 0 := by obtain ⟨v,hv⟩ := hs; omega
    have hu : u ≠ 0 := (Nat.ordCompl_pos 3 hs0).ne'
    have cp : Nat.Coprime 3 u := Nat.coprime_ordCompl Nat.prime_three hs0
    have d3 := three_dvd_of_four_prime_root hs hc eqn
    have hsu : s = 3 ^ a * u := (Nat.ordProj_mul_ordCompl_eq_self s 3).symm
    have ua : u ∣ s := hsu ▸ dvd_mul_left _ _
    have nm : 3 ∉ u.primeFactors := fun m =>
      (Nat.prime_three.coprime_iff_not_dvd.mp cp) (Nat.dvd_of_mem_primeFactors m)
    have hcard : u.primeFactors.card = 3 := by
      rw [hsu,(cp.pow_left a).primeFactors_mul,Nat.primeFactors_prime_pow (by omega : a ≠ 0) Nat.prime_three,
        singleton_union,card_insert_of_notMem nm] at hc
      omega
    obtain ⟨x,y,z,hxy,hyz,supp⟩ := sorted_three_primes u.primeFactors hcard
    have mx : x ∈ u.primeFactors := by simp [supp]
    have my : y ∈ u.primeFactors := by simp [supp]
    have mz : z ∈ u.primeFactors := by simp [supp]
    have px := Nat.prime_of_mem_primeFactors mx
    have py := Nat.prime_of_mem_primeFactors my
    have pz := Nat.prime_of_mem_primeFactors mz
    have hx := prime_gt_three_power hs d3 px ((Nat.dvd_of_mem_primeFactors mx).trans ua)
      (fun h => nm (h ▸ mx)) eqn
    rw [ha] at hx
    have expPos {q : ℕ} (m : q ∈ u.primeFactors) : 0 < u.factorization q :=
      (Nat.prime_of_mem_primeFactors m).factorization_pos_of_dvd hu (Nat.dvd_of_mem_primeFactors m)
    have num := sigma_square_product hu
    have den : u ^ 2 = ∏ q ∈ u.primeFactors, q ^ (2 * u.factorization q) := by
      simpa [Nat.factorization_pow, Nat.primeFactors_pow] using
        (Nat.prod_primeFactors_pow_factorization (pow_ne_zero 2 hu))
    simp [supp,hxy.ne,hyz.ne,(hxy.trans hyz).ne] at num den
    change 2186 * sigma 1 (u^2) = 2187 * u^2 + 3 at bal
    rw [num,den] at bal
    exact no_2187_three_prime_balance px py pz hx hxy hyz (expPos mx) (expPos my) (expPos mz)
      (by simpa only [mul_assoc] using bal)
  · exact ha

/-- As for length five, the length eleven block contains a prime that is
3 modulo 4. This eliminates a = 5 even for roots with more than four primes. -/
theorem eleven_not_dvd_three_length {s : ℕ} (hs : Odd s)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) : ¬ 11 ∣ 2 * s.factorization 3 + 1 := by
  exact forbidden_three_block hs (by decide) (by decide : Nat.Prime 23) (by decide) (by decide) (by decide) eqn

/-- In the next residual equation u² = −3 modulo 9841 = 13 · 757. -/
private theorem exponent_four_residues {u : ℕ} (bal : 19682 * sigma 1 (u^2) = 19683 * u^2 + 3) :
    u % 9841 = 812 ∨ u % 9841 = 2216 ∨ u % 9841 = 7625 ∨ u % 9841 = 9029 := by
  have h := congrArg (fun n : ℕ => (n : ZMod 9841)) bal
  push_cast at h
  rw [show (19682 : ZMod 9841) = 0 by decide,zero_mul,show (19683 : ZMod 9841) = 1 by decide,one_mul] at h
  let r := u % 9841
  have modEq : (r*r+3)%9841 = 0 := by
    have hr : (r : ZMod 9841) = u := ZMod.natCast_mod u 9841
    apply Nat.mod_eq_zero_of_dvd
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hr,← pow_two]
    exact h.symm
  have table : ∀ b i : Fin 100,
      let n := 100*b.val+i.val
      n < 9841 → (n*n+3)%9841 = 0 → n = 812 ∨ n = 2216 ∨ n = 7625 ∨ n = 9029 := by decide +kernel
  have small : r < 9841 := Nat.mod_lt _ (by decide)
  have row := table ⟨r/100,by omega⟩ ⟨r%100,Nat.mod_lt _ (by decide)⟩
  dsimp only at row
  rw [show 100*(r/100)+r%100 = r by omega] at row
  exact row small modEq

/-- With four primes, the exponent of 3 is exactly four or at least six.
The first branch has one fixed equation and four residue classes. -/
theorem four_prime_remaining_three_exponents {s : ℕ} (hs : Odd s) (hc : s.primeFactors.card = 4)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) :
    let a := s.factorization 3
    let u := s / 3 ^ a
    (a = 4 ∧ 19682 * sigma 1 (u^2) = 19683 * u^2 + 3 ∧
      (u % 9841 = 812 ∨ u % 9841 = 2216 ∨ u % 9841 = 7625 ∨ u % 9841 = 9029)) ∨
      (6 ≤ a ∧ ¬ 5 ∣ 2*a+1 ∧ ¬ 11 ∣ 2*a+1) := by
  intro a u
  have hs0 : s ≠ 0 := by obtain ⟨v,hv⟩ := hs; omega
  have ge : 4 ≤ a := four_le_three_exponent hs hc eqn
  have len : ¬ 11 ∣ 2*a+1 := eleven_not_dvd_three_length hs eqn
  by_cases h : a = 4
  · have hsu : s = 3 ^ a * u := (Nat.ordProj_mul_ordCompl_eq_self s 3).symm
    have b := (three_power_balance_iff hsu (Nat.coprime_ordCompl Nat.prime_three hs0)).mp eqn
    rw [h] at b
    exact Or.inl ⟨h,b,exponent_four_residues b⟩
  · exact Or.inr ⟨by omega,five_not_dvd_three_length hs eqn,len⟩

/-- The smallest of the three other primes lies in (L,3L). -/
theorem four_prime_first_window {s : ℕ} (hs : Odd s) (hc : s.primeFactors.card = 4)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) :
    let L := 3 ^ (2 * s.factorization 3 + 1)
    ∃ q ∈ s.primeFactors, q ≠ 3 ∧ L < q ∧ q < 3 * L := by
  intro L
  have hs0 : s ≠ 0 := by obtain ⟨v,hv⟩ := hs; omega
  have h3 := three_dvd_of_four_prime_root hs hc eqn
  let a := s.factorization 3
  let u := s / 3 ^ a
  have ha : 0 < a := Nat.prime_three.factorization_pos_of_dvd hs0 h3
  have hu : u ≠ 0 := (Nat.ordCompl_pos 3 hs0).ne'
  have hsu : s = 3 ^ a * u := (Nat.ordProj_mul_ordCompl_eq_self s 3).symm
  have cp : Nat.Coprime 3 u := Nat.coprime_ordCompl Nat.prime_three hs0
  have nm : 3 ∉ u.primeFactors := fun m => (Nat.prime_three.coprime_iff_not_dvd.mp cp) (Nat.dvd_of_mem_primeFactors m)
  have card : u.primeFactors.card = 3 := by
    rw [hsu,(cp.pow_left a).primeFactors_mul,Nat.primeFactors_prime_pow ha.ne' Nat.prime_three,
      singleton_union,card_insert_of_notMem nm] at hc
    omega
  have hL : 1 < L := one_lt_pow₀ (by decide : 1 < 3) (by omega : 2 * a + 1 ≠ 0)
  obtain ⟨q,hq,hb⟩ := small_prime_after_three hu hL card ((three_power_balance_iff hsu cp).mp eqn)
  have qp := Nat.prime_of_mem_primeFactors hq
  have qs := (Nat.dvd_of_mem_primeFactors hq).trans (show u ∣ s from hsu ▸ dvd_mul_left _ _)
  have ne : q ≠ 3 := fun h => nm (h ▸ hq)
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨qp,qs,hs0⟩,ne,prime_gt_three_power hs h3 qp qs ne eqn,hb⟩

private theorem minimal_cofactor_three_bounds {s p e t : ℕ} (hs : Odd s) (hst : s = p ^ e * t)
    (hp : p.Prime) (hp12 : p % 12 = 1) (he : 0 < e) (hcop : p.Coprime t) (hc : t.primeFactors.card = 3)
    (eqn : 2 * sigma 1 (s^2) = 3 * (s^2+1)) :
    let a := t.factorization 3
    let L := 3 ^ (2*a+1)
    let F := insert p t.primeFactors
    let u := p ^ e * t / 3 ^ a
    ((a = 4 ∧ (u % 9841 = 812 ∨ u % 9841 = 2216 ∨ u % 9841 = 7625 ∨ u % 9841 = 9029)) ∨
      (6 ≤ a ∧ ¬ 5 ∣ 2 * a + 1 ∧ ¬ 11 ∣ 2 * a + 1)) ∧
      (∀ q ∈ F, q ≠ 3 → L < q) ∧ ∃ q ∈ F, q ≠ 3 ∧ q < 3 * L := by
  intro a L F u
  have fp : s.primeFactors = F := by
    rw [hst,(hcop.pow_left e).primeFactors_mul,Nat.primeFactors_prime_pow he.ne' hp,singleton_union]
  have nm : p ∉ t.primeFactors := fun m => (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors m)
  have sc : s.primeFactors.card = 4 := by rw [fp,card_insert_of_notMem nm,hc]
  have nd : ¬ 3 ∣ p^e := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  have val : s.factorization 3 = a := by
    rw [hst, Nat.factorization_mul_apply_of_coprime (hcop.pow_left e), Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
  obtain ⟨_,_,lower⟩ := four_prime_three_power hs sc eqn
  rw [val] at lower
  obtain ⟨q,m,ne,_,lt⟩ := four_prime_first_window hs sc eqn
  rw [val] at lt
  rw [fp] at lower m
  refine ⟨?_,lower,q,m,ne,lt⟩
  rcases four_prime_remaining_three_exponents hs sc eqn with ⟨ha,_,res⟩ | ⟨ha,len⟩
  · rw [val] at ha res
    rw [hst] at res
    exact Or.inl ⟨ha,res⟩
  · rw [val] at ha len
    exact Or.inr ⟨ha,len⟩

/-- Any squarefree odd square root satisfying Gallardo's equation has at least
1916 distinct prime factors, all different from 3. -/
theorem squarefree_root_support {s : ℕ} (hs : Odd s) (hsq : Squarefree s)
    (eqn : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) :
    ¬ 3 ∣ s ∧ 1916 ≤ s.primeFactors.card := by
  obtain ⟨p, e, t, hst, hp, hp12, he, ht, ht1, hmulti, hcop, hfree, _, hbal⟩ := candidate_cases hs eqn
  have hpe := hsq.squarefree_of_dvd (show p ^ e ∣ s by rw [hst]; exact dvd_mul_right _ _)
  have htSq := hsq.squarefree_of_dvd (show t ∣ s by rw [hst]; exact dvd_mul_left _ _)
  have he1 := ((Nat.squarefree_pow_iff hp.ne_one (by omega : e ≠ 0)).mp hpe).2
  have hd := cofactor_sigma_dvd hst hbal
  subst e
  have hst' : s = p * t := by simpa only [pow_one] using hst
  obtain ⟨hn3, hcard⟩ := squarefree_quadratic_cofactor hp hp12 ht hcop hst' eqn hfree hd htSq
  have hnot : p ∉ t.primeFactors := fun h => (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors h)
  rw [hst', hcop.primeFactors_mul, hp.primeFactors, singleton_union, card_insert_of_notMem hnot]
  exact ⟨fun h => (Nat.prime_three.dvd_mul.mp h).elim (by omega) hn3, by omega⟩

/-- At least three cofactor primes, with exceptional exponent two in the square. -/
def H1 : Prop := ∀ t : ℕ, Odd t → 3 ≤ t.primeFactors.card → ¬ 3 ∣ sigma 1 (t ^ 2) →
    let B := 2 * sigma 1 (t ^ 2)
    let C := 3 * t ^ 2
    let D := C - B
    let p := C / D
    B < C → p.Prime → p % 12 = 1 → p.Coprime t →
    (Odd (t.primeFactors.filter (fun q => q % 3 = 1 ∧ t.factorization q % 3 = 2)).card ↔ 3 ∣ t) →
    let a := t.factorization 3
    let L := 3 ^ (2 * a + 1)
    let F := insert p t.primeFactors
    let u := p * t / 3 ^ a
    ((t.primeFactors.card = 3 ∧ (∃! q, q ∈ t.primeFactors ∧ q % 3 = 1 ∧ t.factorization q % 3 = 2) ∧
      ((a = 4 ∧ (u % 9841 = 812 ∨ u % 9841 = 2216 ∨ u % 9841 = 7625 ∨ u % 9841 = 9029)) ∨
        (6 ≤ a ∧ ¬ 5 ∣ 2 * a + 1 ∧ ¬ 11 ∣ 2 * a + 1)) ∧
      (∀ q ∈ F, q ≠ 3 → L < q) ∧ ∃ q ∈ F, q ≠ 3 ∧ q < 3 * L) ∨ 4 ≤ t.primeFactors.card) →
    (Squarefree t → 1914 < t.primeFactors.card) →
    (∀ q : ℕ, q.Prime → q ∣ p ^ 2 + p + 1 → q = 3 ∨ q % 12 = 1) →
    (p ^ 2 + p + 1) / 3 ∣ t ^ 2 + p →
    (C % D) * p ^ 2 ≠ B + 3 * (p - 1)

/-- At least three cofactor primes, with higher exceptional exponent determined by M. -/
def H2 : Prop := ∀ t : ℕ, Odd t → 3 ≤ t.primeFactors.card → ¬ 3 ∣ sigma 1 (t ^ 2) →
    let B := 2 * sigma 1 (t ^ 2)
    let C := 3 * t ^ 2
    let D := C - B
    let p := C / D
    let M := B + 3 * (p - 1)
    let v := M.factorization p
    B < C → p.Prime → p % 12 = 1 → p.Coprime t →
    let a := t.factorization 3
    let L := 3 ^ (2 * a + 1)
    let F := insert p t.primeFactors
    let u := p ^ (v / 2) * t / 3 ^ a
    ((t.primeFactors.card = 3 ∧
      ((a = 4 ∧ (u % 9841 = 812 ∨ u % 9841 = 2216 ∨ u % 9841 = 7625 ∨ u % 9841 = 9029)) ∨
        (6 ≤ a ∧ ¬ 5 ∣ 2 * a + 1 ∧ ¬ 11 ∣ 2 * a + 1)) ∧
      (∀ q ∈ F, q ≠ 3 → L < q) ∧ ∃ q ∈ F, q ≠ 3 ∧ q < 3 * L) ∨ 4 ≤ t.primeFactors.card) →
    (∀ q : ℕ, q.Prime → q ∣ p ^ 2 + p + 1 → q = 3 ∨ q % 12 = 1) →
    14 ≤ v → (v % 36 = 2 ∨ v % 36 = 14) →
    sigma 1 (p ^ v) / 3 ∣ t ^ 2 + p → (C % D) * p ^ v ≠ M

theorem main : H1 → H2 → OMA.R_mo_65487_R1.H2 := by
  intro h1 h2 s hs eqn
  obtain ⟨p, e, t, hst, hp, hp12, he, ht, ht1, hmulti, hcop, hfree, hcong, hbalanced⟩ :=
    candidate_cases hs eqn
  let B := 2 * sigma 1 (t ^ 2)
  let C := 3 * t ^ 2
  have hB : 3 < B := cofactor_sum_gt_three ht1
  have bal : B * sigma 1 (p ^ (2 * e)) = C * p ^ (2 * e) + 3 := separated_balance hst hcop eqn
  have hlocal : sigma 1 (p ^ (2 * e)) ∣ 3 * (s ^ 2 + 1) := by
    refine ⟨2 * sigma 1 (t ^ 2), ?_⟩
    have hsq : s ^ 2 = p ^ (2 * e) * t ^ 2 := by rw [hst, mul_pow, ← pow_mul]; ring_nf
    rw [hsq]
    dsimp [B, C] at bal
    linarith only [bal]
  have hsieve (q : ℕ) := @exceptional_base_sieve s p (2 * e) hp (by omega) hlocal q
  obtain ⟨hBC, hquot, hid⟩ := (reconstruct_iff hp (by omega : 2 ≤ 2 * e) hB).mp bal
  have hpc : ¬ p ∣ C := by
    intro hd
    rcases hp.dvd_mul.mp (show p ∣ 3 * t ^ 2 from hd) with hthree | hpow
    · have := Nat.le_of_dvd (by decide : 0 < 3) hthree
      have := hp.two_le
      omega
    · exact (hp.coprime_iff_not_dvd.mp hcop) (hp.dvd_of_dvd_pow hpow)
  have hv := recover_exponent hp hpc hquot hid
  have hc := cofactor_three_primes ht ht1 hmulti hp hp12 (by omega : 0 < e) bal
  have minimal := minimal_cofactor_three_bounds hs hst hp hp12 (by omega) hcop (eqn := eqn)
  by_cases he1 : e = 1
  · subst e
    have h := h1 t ht hc hfree
    change B < C → _ at h
    rw [hquot] at h
    have hh : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
      rw [sigma_one_apply_prime_pow hp]
      simp [sum_range_succ]; ring
    have hst' : s = p * t := by simpa only [pow_one] using hst
    have hd := cofactor_sigma_dvd hst hbalanced
    have hpar := quadratic_cofactor_parity (by omega : t ≠ 0) (by omega : p % 3 = 1) hfree
      (quadratic_balance hp hcop hst' eqn)
    refine h hBC hp hp12 hcop hpar ?_
      (fun hsq => (squarefree_quadratic_cofactor hp hp12 ht hcop hst' eqn hfree hd hsq).2)
      hsieve (by simpa only [mul_one, hh] using hcong) hid
    by_cases hthree : t.primeFactors.card = 3
    · exact Or.inl ⟨hthree, (minimal_quadratic_cofactor hs hst' ht hp hp12 hcop hthree hfree eqn).2,
        by simpa only [pow_one] using minimal hthree⟩
    · exact Or.inr (by omega)
  · have h := h2 t ht hc hfree
    change B < C → _ at h
    rw [hquot, hv] at h
    have exps : 14 ≤ 2 * e ∧ (2 * e % 36 = 2 ∨ 2 * e % 36 = 14) := by
      clear * - he he1
      omega
    refine h hBC hp hp12 hcop ?_ hsieve exps.1 exps.2 hcong hid
    by_cases hthree : t.primeFactors.card = 3
    · exact Or.inl ⟨hthree, by simpa only [show 2 * e / 2 = e by omega] using minimal hthree⟩
    · exact Or.inr (by omega)

end OMA.R_mo_65487_R1_H2_R1

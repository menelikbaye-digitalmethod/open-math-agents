import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1

/-!
For an input divisible by four, the divisor sum has a Mersenne divisor congruent
to seven modulo eight. The Jacobi symbols of minus one and minus two at this
divisor rule out both square shapes for the first iterate. The second is odd.
Thus an orbit that never reaches an odd value consists entirely of terms of the
form twice an odd square. Their roots satisfy the recurrence in H2. A prime
root p would force the next root v to be congruent to plus or minus one modulo
p, while p + 1 < v < 2p - 1, so each root is composite. Every divisor of the divisor sum of its square is 1 or 3
modulo 8, which excludes prime factors 3 or 5 modulo 8 occurring exactly once.

On the odd side, the classical complementary-divisor congruence (M. V. Subbarao,
Some remarks on the partition function, 1966) makes 23 modulo 24 an invariant class.
An odd starting input whose divisor sum is divisible by 24 enters that class in one step.
Inside the class, H1 only concerns composite values produced by a smaller member of the
class and whose own successor is composite. The prime-factor identity also certifies
four distinct squarefree starting values with the same terminal prime. A fourfold
prime replacement and 49 concrete prime pairs supply the finite inputs for the
Maynard–Tao construction described in the pull request.

The preceding R1 reduction of this step also uses divisor-sum growth and the
parity of geometric sums at odd primes.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R2

open Finset
open scoped ArithmeticFunction.sigma

private theorem step_ge_self {n : ℕ} (hn : 1 < n) : n ≤ σ 1 n - 1 := by
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.one_mem_divisors.mpr (by omega)
    · obtain rfl := Finset.mem_singleton.mp hd
      exact Nat.mem_divisors_self _ (by omega)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) hsub (by intros; omega)
  rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ n), ← ArithmeticFunction.sigma_one_apply] at h
  omega

private theorem odd_part_square {u : ℕ} (hu : Odd u) (hs : Odd (σ 1 u)) : IsSquare u := by
  have h0 : u ≠ 0 := by rcases hu with ⟨z, hz⟩; omega
  have hprod : Odd (∏ p ∈ u.primeFactors, ∑ j ∈ range (u.factorization p + 1), p ^ j) := by
    rwa [← Nat.sum_divisors h0, ← ArithmeticFunction.sigma_one_apply]
  rw [Nat.prod_primeFactors_pow_factorization h0]
  apply Finset.isSquare_prod
  intro p hp
  have hpo : Odd p := by
    obtain ⟨s, hs'⟩ := Nat.dvd_of_mem_primeFactors hp
    rw [hs'] at hu
    exact (Nat.odd_mul.mp hu).1
  have hdiv : (∑ j ∈ range (u.factorization p + 1), p ^ j) ∣
      ∏ q ∈ u.primeFactors, ∑ j ∈ range (u.factorization q + 1), q ^ j :=
    Finset.dvd_prod_of_mem _ hp
  obtain ⟨w, hw⟩ := hdiv
  rw [hw] at hprod
  have hsum := (Nat.odd_mul.mp hprod).1
  rw [odd_sum_iff_odd_card_odd] at hsum
  have he : Even (u.factorization p) := by
    have h := (Nat.odd_add_one.mp (show Odd (u.factorization p + 1) by simpa [hpo.pow] using hsum))
    exact Nat.not_odd_iff_even.mp h
  obtain ⟨a, ha⟩ := he
  exact ⟨p ^ a, by rw [ha, pow_add]⟩

private theorem square_or_twice_square {m : ℕ} (hm : m ≠ 0) (hs : Odd (σ 1 m)) :
    (∃ r : ℕ, m = r ^ 2) ∨ (∃ r : ℕ, m = 2 * r ^ 2) := by
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hu.coprime_two_left.pow_left a)] at hs
  obtain ⟨r, hr⟩ := (odd_part_square hu (Nat.odd_mul.mp hs).2).exists_sq
  rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact Or.inl ⟨2 ^ k * r, by rw [hk, hr, pow_add]; ring⟩
  · exact Or.inr ⟨2 ^ k * r, by rw [show a = k + k + 1 by omega, hr, pow_succ, pow_add]; ring⟩

private theorem not_square_shapes {d m : ℕ} (hd : d % 8 = 7) (hm : d ∣ m + 1) :
    ¬ ((∃ r : ℕ, m = r ^ 2) ∨ (∃ r : ℕ, m = 2 * r ^ 2)) := by
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  have hj1 : jacobiSym (-1) d = -1 := by
    rw [jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four (by omega)]
  have hj2 : jacobiSym (-2) d = -1 := by
    rw [jacobiSym.at_neg_two ho, ZMod.χ₈'_nat_eq_if_mod_eight, hd]
    norm_num [show d % 2 = 1 by omega]
  have castZero := (ZMod.natCast_eq_zero_iff (m + 1) d).mpr hm
  rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
  · apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj1
    refine ⟨(r : ZMod d), ?_⟩
    push_cast at castZero ⊢
    linear_combination -castZero
  · apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj2
    refine ⟨2 * (r : ZMod d), ?_⟩
    push_cast at castZero ⊢
    linear_combination -2 * castZero

/-- If four divides the starting value, the second iterate is odd. -/
theorem odd_second_iterate {n : ℕ} (hn : 1 < n) (h4 : 4 ∣ n) :
    Odd (σ 1 (σ 1 n - 1) - 1) := by
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have ha : 2 ≤ a := by
    by_contra! h
    have uodd := Nat.odd_iff.mp hu
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> norm_num at h4 <;> omega
  let d := σ 1 (2 ^ a)
  have hd : d + 1 = 2 ^ (a + 1) := by
    dsimp [d]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    simpa using geom_sum_mul_add (1 : ℕ) (a + 1)
  have h8 : 8 ∣ 2 ^ (a + 1) := (show (2 : ℕ) ^ 3 ∣ 2 ^ (a + 1) from pow_dvd_pow 2 (by omega))
  have hres : d % 8 = 7 := by omega
  have hdvd : d ∣ σ 1 (2 ^ a * u) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hu.coprime_two_left.pow_left a)]
    exact dvd_mul_right _ _
  let m := σ 1 (2 ^ a * u) - 1
  have hm : 1 < m := lt_of_lt_of_le hn (step_ge_self hn)
  have hplus : m + 1 = σ 1 (2 ^ a * u) := by dsimp [m] at *; omega
  have he : Even (σ 1 m) := by
    apply Nat.not_odd_iff_even.mp
    intro h
    exact not_square_shapes hres (hplus ▸ hdvd) (square_or_twice_square (by omega) h)
  exact Nat.Even.sub_odd (ArithmeticFunction.sigma_pos_iff.mpr (by omega : 0 < m)) he (by decide)

private theorem no_multiple_between {p t : ℕ} (h : p < t) (ht : t < 2 * p) :
    ¬ p ∣ t := by
  rintro ⟨k, rfl⟩
  cases k with
  | zero => simp at h
  | succ k =>
    cases k with
    | zero => simp at h
    | succ k => simp only [Nat.mul_succ] at ht; omega

/-- A prime odd root cannot be followed by another root. -/
theorem no_prime_root {p v : ℕ} (hp : p.Prime) (ho : Odd p) :
    2 * v ^ 2 + 1 ≠ 3 * σ 1 (p ^ 2) := by
  intro h
  have h3 : 3 ≤ p := by have := hp.two_le; rcases ho with ⟨b, hb⟩; omega
  have hσ : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    simp [Finset.sum_range_succ]
    ring
  rw [hσ] at h
  have hlo : p + 1 < v := by
    by_contra! hn
    have h' := Nat.pow_le_pow_left hn 2
    nlinarith [Nat.mul_le_mul h3 (show 1 ≤ p by omega)]
  have hhi : v + 1 < 2 * p := by
    by_contra! hn
    have hk : 2 * p - 1 ≤ v := by omega
    have hs := Nat.pow_le_pow_left hk 2
    have heq : 2 * p - 1 + 1 = 2 * p := by omega
    nlinarith [Nat.mul_le_mul_left p h3]
  obtain _ | w := v
  · omega
  have hd : p ∣ 2 * (w * (w + 2)) := ⟨3 * (p + 1), by nlinarith only [h]⟩
  rcases hp.dvd_mul.mp hd with hd | hd
  · have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  · rcases hp.dvd_mul.mp hd with hd | hd
    · exact no_multiple_between (by omega : p < w) (by omega) hd
    · exact no_multiple_between (by omega : p < w + 2) (by omega) hd

/-- Every divisor of the divisor sum on an edge between twice-squares is 1 or 3 modulo 8. -/
theorem transition_divisor_mod_eight {u v d : ℕ} (h : 2 * v^2 + 1 = 3 * σ 1 (u^2))
    (hd : d ∣ σ 1 (u^2)) : d % 8 = 1 ∨ d % 8 = 3 := by
  have hdiv : d ∣ 2 * v^2 + 1 := h ▸ dvd_mul_of_dvd_right hd 3
  have hod : Odd d := by
    obtain ⟨k, hk⟩ := hdiv
    have hval : Odd (2 * v^2 + 1) := ⟨v^2, rfl⟩
    rw [hk] at hval
    exact (Nat.odd_mul.mp hval).1
  by_contra hn
  have hj : jacobiSym (-2) d = -1 := by
    rw [jacobiSym.at_neg_two hod, ZMod.χ₈'_nat_eq_if_mod_eight]
    simp [Nat.odd_iff.mp hod, hn]
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  have hz := (ZMod.natCast_eq_zero_iff (2 * v^2 + 1) d).mpr hdiv
  refine ⟨2 * (v : ZMod d), ?_⟩
  push_cast at hz ⊢
  linear_combination -2 * hz

/-- A prime factor with residue 3 or 5 modulo 8 cannot occur to exponent one in the root. -/
theorem transition_prime_square_dvd {u v p : ℕ} (h : 2 * v^2 + 1 = 3 * σ 1 (u^2))
    (hp : p.Prime) (hmod : p % 8 = 3 ∨ p % 8 = 5) (hpu : p ∣ u) : p^2 ∣ u := by
  by_contra hn
  obtain ⟨b, hb⟩ := hpu
  have hcop : p.Coprime b := hp.coprime_iff_not_dvd.mpr (by
    rintro ⟨r, hr⟩
    exact hn ⟨r, by rw [hb, hr]; ring⟩)
  have hd : σ 1 (p^2) ∣ σ 1 (u^2) := by
    rw [hb, mul_pow, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)]
    exact dvd_mul_right _ _
  have hr := transition_divisor_mod_eight h hd
  have hg : σ 1 (p^2) = p^2 + p + 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    simp [Finset.sum_range_succ]
    ring
  have hsq : p^2 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases hmod with he | he <;> rw [he]
  rw [hg] at hr
  omega

/-- For n congruent to -1 modulo 24, complementary divisors add to zero modulo 24. -/
theorem twenty_four_dvd_sigma {n : ℕ} (hn : n % 24 = 23) : 24 ∣ σ 1 n := by
  have hn0 : n ≠ 0 := by omega
  have hnz : (n : ZMod 24) = 23 := by rw [← ZMod.natCast_mod n 24, hn]; rfl
  have pairs : ∀ x y : ZMod 24, x * y = 23 → x + y = 0 ∧ x ≠ y := by decide
  have pair (d : ℕ) (hd : d ∈ n.divisors) :
      (d : ZMod 24) + ((n / d : ℕ) : ZMod 24) = 0 ∧ (d : ZMod 24) ≠ ((n / d : ℕ) : ZMod 24) := by
    apply pairs
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hnz]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  apply Finset.sum_involution (fun d (_ : d ∈ n.divisors) => n / d)
  · exact fun d hd => (pair d hd).1
  · intro d hd _ heq
    exact (pair d hd).2 (congrArg (fun r : ℕ => (r : ZMod 24)) heq.symm)
  · exact fun d hd => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn0⟩
  · exact fun d hd => Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn0

/-- The residue class -1 modulo 24 is closed under every iterate. -/
theorem iterate_twenty_three {n : ℕ} (hn : n % 24 = 23) (i : ℕ) :
    ((fun m : ℕ => σ 1 m - 1)^[i] n) % 24 = 23 := by
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hd := twenty_four_dvd_sigma ih
    have hp := step_ge_self (n := (fun m : ℕ => σ 1 m - 1)^[i] n) (by omega)
    omega

/-- An even second iterate from an even input forces an exact transition between twice-squares. -/
theorem even_second_forces_root_pair {n : ℕ} (hn : 1 < n) (hEven : Even n)
    (hNext : Even (σ 1 (σ 1 n - 1) - 1)) :
    ∃ u v : ℕ, Odd u ∧ n = 2 * u^2 ∧ σ 1 n - 1 = 2 * v^2 ∧ 2 * v^2 + 1 = 3 * σ 1 (u^2) := by
  have hnot4 : ¬ 4 ∣ n := fun h4 => Nat.not_odd_iff_even.mpr hNext (odd_second_iterate hn h4)
  obtain ⟨t, ht⟩ := hEven
  have ht' : n = 2*t := by omega
  have hto : Odd t := by
    apply Nat.odd_iff.mpr
    omega
  have hsigma : σ 1 n = 3 * σ 1 t := by
    have htwo : σ 1 (2 : ℕ) = 3 := by
      simpa using ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) Nat.prime_two
    rw [ht', ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hto.coprime_two_left, htwo]
  let m := σ 1 n - 1
  have hm : 1 < m := lt_of_lt_of_le hn (step_ge_self hn)
  have hplus : m + 1 = σ 1 n := by dsimp [m] at *; omega
  have hsm : Odd (σ 1 m) := by
    have hpos : 0 < σ 1 m := ArithmeticFunction.sigma_pos_iff.mpr (by omega : 0 < m)
    change Even (σ 1 m - 1) at hNext
    rw [Nat.even_iff] at hNext
    apply Nat.odd_iff.mpr
    omega
  rcases square_or_twice_square (by omega : m ≠ 0) hsm with ⟨r, hr⟩ | ⟨v, hv⟩
  · have hres : r^2 % 3 = 2 := by omega
    rw [Nat.pow_mod] at hres
    have : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases this with h | h | h <;> rw [h] at hres <;> norm_num at hres
  · have hsOdd : Odd (σ 1 t) := by apply Nat.odd_iff.mpr; omega
    obtain ⟨u, hu⟩ := (odd_part_square hto hsOdd).exists_sq
    have huOdd : Odd u := by
      rw [hu, pow_two] at hto
      exact (Nat.odd_mul.mp hto).1
    exact ⟨u, v, huOdd, by rw [ht', hu], hv, by rw [← hu]; omega⟩

private theorem step_gt_composite {b : ℕ} (hb : 1 < b) (hc : ¬ b.Prime) :
    b < σ 1 b - 1 := by
  obtain ⟨d, hd, hd₂, hdb⟩ := (Nat.not_prime_iff_exists_dvd_lt hb).mp hc
  have hsub : ({d, 1, b} : Finset ℕ) ⊆ b.divisors := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨hd, by omega⟩
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have h := sum_le_sum_of_subset_of_nonneg (f := id) hsub (by intros; omega)
  have hnot : d ∉ ({1,b} : Finset ℕ) := by simp; omega
  rw [sum_insert hnot, sum_pair (by omega : 1 ≠ b)] at h
  change d + (1+b) ≤ ∑ i ∈ b.divisors, i at h
  rw [← ArithmeticFunction.sigma_one_apply] at h
  omega

private theorem sigma_at_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm] using
    (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp)

/-- Multiplying a cofactor by a new prime gives an exact one-step formula. -/
theorem prime_factor_step {d p : ℕ} (hp : p.Prime) (hc : d.Coprime p) :
    σ 1 (d*p) - 1 = σ 1 d * (p+1) - 1 := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, sigma_at_prime hp]

private theorem pair_step {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : a.Coprime b) :
    σ 1 (a*b) - 1 = (a+1)*(b+1)-1 := by
  rw [prime_factor_step hb hc, sigma_at_prime ha]

private theorem pair_certificate {n a b P : ℕ} (hn : n = a*b)
    (ha : a.Prime) (hb : b.Prime) (hc : a.Coprime b) (hP : (a+1)*(b+1)-1 = P) :
    σ 1 n - 1 = P :=
  (congrArg (fun k : ℕ => σ 1 k - 1) hn).trans ((pair_step ha hb hc).trans hP)

/-- Four different semiprimes in the invariant class have a common prime successor. -/
theorem four_preimages_of_9239 :
    Nat.Prime 9239 ∧ ∀ n ∈ ([8567,8759,8903,9047] : List ℕ),
      ¬ n.Prime ∧ n % 24 = 23 ∧ σ 1 n - 1 = 9239 := by
  constructor
  · norm_num
  · intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    all_goals refine ⟨by norm_num, by decide, ?_⟩
    · exact pair_certificate (n := 8567) (P := 9239) (a := 13) (b := 659)
        (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
    · exact pair_certificate (n := 8759) (P := 9239) (a := 19) (b := 461)
        (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
    · exact pair_certificate (n := 8903) (P := 9239) (a := 29) (b := 307)
        (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
    · exact pair_certificate (n := 9047) (P := 9239) (a := 83) (b := 109)
        (by decide) (by norm_num) (by norm_num) (by decide) (by decide)

/-- A prime can be replaced by four times a different prime without changing the divisor sum. -/
theorem fourfold_prime_swap {a s p : ℕ} (hs : s.Prime) (hp : p.Prime)
    (hv : p+1 = 7*(s+1)) (h4 : Nat.Coprime 4 s) (hc : a.Coprime p)
    (hc' : a.Coprime (4*s)) : σ 1 (a*p) - 1 = σ 1 (a*(4*s)) - 1 := by
  have hfour : σ 1 4 = 7 := by
    change σ 1 (2^2) = 7
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    norm_num [Finset.sum_range_succ]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc',
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h4,
    sigma_at_prime hp, sigma_at_prime hs, hfour, hv]

set_option maxRecDepth 4096 in
/-- Finite input for the fifty-linear-form construction of even and odd preimages. -/
theorem forty_nine_prime_blocks : ∃ v : List ℕ, v.length = 49 ∧ v.Nodup ∧
    ∀ s ∈ v, s % 24 = 13 ∧ s.Prime ∧ (7*s+6).Prime := by
  refine ⟨[13, 61, 109, 229, 373, 421, 541, 613, 709, 1069, 1429, 1453, 1621,
    1669, 1861, 1933, 2269, 2293, 2389, 2749, 3061, 3181, 3253, 3541, 3709,
    4093, 4261, 4549, 4621, 4789, 4861, 4909, 4933, 5413, 6133, 6229, 6373,
    6421, 6469, 6661, 6733, 6829, 6949, 7213, 7309, 7573, 7621, 7741, 8053], rfl, by decide, ?_⟩
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by decide, by norm_num, by norm_num⟩

/-- 1196 is four times an odd squarefree integer and 2231 is an odd semiprime. -/
theorem even_and_odd_preimages_of_2351 :
    Nat.Prime 2351 ∧ σ 1 1196 - 1 = 2351 ∧ σ 1 2231 - 1 = 2351 := by
  have he : σ 1 2231 - 1 = 2351 := pair_certificate (a := 23) (b := 97)
    (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  have hswap : σ 1 2231 - 1 = σ 1 1196 - 1 := calc
    σ 1 2231 - 1 = σ 1 (23*97) - 1 := congrArg (fun m : ℕ => σ 1 m - 1) (by decide)
    _ = σ 1 (23*(4*13)) - 1 := fourfold_prime_swap (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide)
    _ = σ 1 1196 - 1 := congrArg (fun m : ℕ => σ 1 m - 1) (by decide)
  exact ⟨by norm_num, hswap.symm.trans he, he⟩

/-- Composite outputs of the invariant class whose successor is still composite. -/
def H1 : Prop := ∀ n : ℕ, 300 < n → n % 24 = 23 → ¬ n.Prime → ¬ (σ 1 n - 1).Prime →
  (∃ b : ℕ, 300 < b ∧ b < n ∧ b % 24 = 23 ∧ σ 1 b = n+1) →
  ∃ i, ((fun m : ℕ => σ 1 m - 1)^[i] n).Prime

/-- There is no infinite sequence of odd, nonprime roots of a permanently even orbit. -/
def H2 : Prop := ¬ ∃ u : ℕ → ℕ, 300 < 2 * (u 0) ^ 2 ∧
  (∀ i, Odd (u i) ∧ ¬ (u i).Prime) ∧
  (∀ i p, p.Prime → (p % 8 = 3 ∨ p % 8 = 5) → p ∣ u i → p^2 ∣ u i) ∧
  ∀ i, 2 * (u (i + 1)) ^ 2 + 1 = 3 * σ 1 ((u i) ^ 2)

/-- Odd inputs that do not immediately enter the invariant class. -/
def H3 : Prop := ∀ n : ℕ, 300 < n → Odd n → ¬ 24 ∣ σ 1 n →
  ∃ i, ((fun m : ℕ => σ 1 m - 1)^[i] n).Prime

theorem main : H1 → H2 → H3 → OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1.H2 := by
  intro hres hchain hexception n hn
  have hclass (b : ℕ) (hb : 300 < b) (hmod : b % 24 = 23) :
      ∃ i, ((fun m : ℕ => σ 1 m - 1)^[i] b).Prime := by
    by_cases bp : b.Prime
    · exact ⟨0, bp⟩
    let m := σ 1 b - 1
    have hlt : b < m := step_gt_composite (by omega) bp
    have hm : m % 24 = 23 := iterate_twenty_three hmod 1
    by_cases mp : m.Prime
    · exact ⟨1, mp⟩
    by_cases np : (σ 1 m - 1).Prime
    · exact ⟨2, np⟩
    have hs : σ 1 b = m+1 := by dsimp [m] at *; omega
    obtain ⟨i,hi⟩ := hres m (by omega) hm mp np ⟨b,hb,hlt,hmod,hs⟩
    exact ⟨i+1, by simpa only [Function.iterate_succ_apply] using hi⟩
  have hodd (b : ℕ) (hb : 300 < b) (ho : Odd b) :
      ∃ i, ((fun m : ℕ => σ 1 m - 1)^[i] b).Prime := by
    by_cases h24 : 24 ∣ σ 1 b
    · have hg := step_ge_self (n := b) (by omega)
      obtain ⟨i, hi⟩ := hclass (σ 1 b - 1) (by omega) (by omega)
      exact ⟨i + 1, by simpa only [Function.iterate_succ_apply] using hi⟩
    · exact hexception b hb ho h24
  let f := fun m : ℕ => σ 1 m - 1
  let a := fun i : ℕ => f^[i] n
  have ha0 : a 0 = n := rfl
  have hs (i : ℕ) : a (i + 1) = σ 1 (a i) - 1 := Function.iterate_succ_apply' f i n
  have hsize (i : ℕ) : 300 < a i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [hs]; exact lt_of_lt_of_le ih (step_ge_self (by omega))
  by_contra hfail
  have haven (i : ℕ) : Even (a i) := by
    apply Nat.not_odd_iff_even.mp
    intro ho
    obtain ⟨j, hj⟩ := hodd (a i) (hsize i) ho
    apply hfail
    exact ⟨j + i, by simpa only [Function.iterate_add_apply] using hj⟩
  have hnot4 (i : ℕ) : ¬ 4 ∣ a i := by
    intro h4
    have ho := odd_second_iterate (n := a i) (by have := hsize i; omega) h4
    rw [← hs i, ← hs (i + 1)] at ho
    exact (Nat.not_odd_iff_even.mpr (haven _)) ho
  have hroots (i : ℕ) : ∃ r : ℕ, Odd r ∧ a i = 2 * r ^ 2 := by
    have hi := hsize i
    have hn4 := hnot4 i
    have hev := haven i
    have hpos : 0 < σ 1 (a i) := ArithmeticFunction.sigma_pos_iff.mpr (by omega)
    have hsig : Odd (σ 1 (a i)) := by
      have hx := haven (i + 1)
      rw [hs] at hx
      exact Nat.odd_iff.mpr (by rw [Nat.even_iff] at hx; omega)
    rcases square_or_twice_square (by omega : a i ≠ 0) hsig with ⟨r, hr⟩ | ⟨r, hr⟩
    · rcases Nat.even_or_odd r with ⟨s, hs'⟩ | ho
      · exact False.elim (hn4 ⟨s ^ 2, by rw [hr, hs']; ring⟩)
      · exact False.elim (Nat.not_odd_iff_even.mpr hev (hr ▸ ho.pow))
    · refine ⟨r, ?_, hr⟩
      by_contra h
      obtain ⟨s, hs'⟩ := Nat.not_odd_iff_even.mp h
      exact hn4 ⟨2 * s ^ 2, by rw [hr, hs']; ring⟩
  choose u hu huval using hroots
  have orbit_eq (i : ℕ) : 2 * (u (i + 1)) ^ 2 + 1 = 3 * σ 1 ((u i) ^ 2) := by
    have hnext := hs i
    rw [huval (i + 1), huval i, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((hu i).pow.coprime_two_left)] at hnext
    have htwo : σ 1 (2 : ℕ) = 3 := by
      simpa using ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) Nat.prime_two
    rw [htwo] at hnext
    have hp' : 0 < σ 1 ((u i) ^ 2) := by
      apply ArithmeticFunction.sigma_pos_iff.mpr
      rcases hu i with ⟨w, hw⟩
      exact pow_pos (by omega) _
    omega
  exact hchain ⟨u, by simpa only [← huval, ha0] using hn,
    fun i => ⟨hu i, fun hp => no_prime_root hp (hu i) (orbit_eq i)⟩,
    fun i _ hp hmod hdiv => transition_prime_square_dvd (orbit_eq i) hp hmod hdiv, orbit_eq⟩

end OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R2

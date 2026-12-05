import OMAReductions.R_Erdos1052_erdos_1052_R2

/-!
# Necessary conditions on exponents for a fixed odd powerful core

Prime powers dividing an odd exponent and primes dividing a twice-odd exponent
require distinct divisors of the seed 2^a+1 that are two modulo three.
The fixed core and its multiplicity of three bound the number of such divisors.
For a twice-odd exponent two distinct seed primes are required for each tested
prime, in addition to the permanent divisor five. For a multiple of four the
seed has at least one residue-two prime, and the same upper bound applies.
Each of the three uniform bounds in the residual hypotheses remains open.

Uses the factor arguments attributed to @adammcarter and @Progren in the
lemmas below, and the fixed-core valuation identities of @ubuwaits.
-/

/-! Distinct residue-two prime witnesses for prime powers in an odd exponent.
The quotient congruence and prime extraction are adapted from the checked
R1.H2.R1.H1.R1 reduction by @adammcarter. The multiplicative-order and
distinctness arguments below use those facts in the R2 fixed-core branch. -/

namespace FixedCorePrimePower

private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

private theorem odd_pow_add_one_int (z : ℤ) (k : ℕ) :
    (z + 1) ^ 2 ∣ z ^ (2 * k + 1) + 1 - (2 * (k : ℤ) + 1) * (z + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨z ^ 2 * c + ((2 * (k : ℤ) + 1) * (z - 1) - 1), ?_⟩
    push_cast
    linear_combination z ^ 2 * hc

private theorem exists_quot_mod {z e : ℕ} (he : Odd e) :
    ∃ Q : ℕ, 1 + z ^ e = (z + 1) * Q ∧ Q % (z + 1) = e % (z + 1) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨Q, hQ⟩ := Odd.nat_add_dvd_pow_add_pow z 1 (n := 2 * k + 1) ⟨k, rfl⟩
  rw [one_pow] at hQ
  refine ⟨Q, by linarith, ?_⟩
  obtain ⟨c, hc⟩ := odd_pow_add_one_int (z : ℤ) k
  have hQ' : ((z : ℤ)) ^ (2 * k + 1) + 1 = ((z : ℤ) + 1) * Q := by exact_mod_cast hQ
  have hz1 : ((z : ℤ) + 1) ≠ 0 := by positivity
  have h2 : (Q : ℤ) - (2 * (k : ℤ) + 1) = ((z : ℤ) + 1) * c := by
    apply mul_left_cancel₀ hz1
    linear_combination hc - hQ'
  have h3 : (Q : ℤ) ≡ ((2 * k + 1 : ℕ) : ℤ) [ZMOD ((z + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-c, by push_cast; linarith⟩
  exact Int.natCast_modEq_iff.mp h3

private theorem plus_dvd_iff_neg_two_pow {q s : ℕ} (hs : Odd s) :
    q ∣ (2 : ℕ) ^ s + 1 ↔ (-2 : ZMod q) ^ s = 1 := by
  rw [hs.neg_pow (2 : ZMod q)]
  constructor
  · intro hd
    have hz : (2 : ZMod q) ^ s + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
        (ZMod.natCast_eq_zero_iff _ q).mpr hd
    linear_combination -hz
  · intro hz
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    push_cast
    linear_combination -hz

private theorem base_prime_not_dvd {l : ℕ} (hl : l.Prime) (hl3 : l ≠ 3) (j : ℕ) :
    ¬l ∣ (2 : ℕ) ^ (l ^ j) + 1 := by
  letI : Fact l.Prime := ⟨hl⟩
  intro hd
  have hz : (2 : ZMod l) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
      ZMod.pow_card_pow] using (ZMod.natCast_eq_zero_iff _ l).mpr hd
  have hthree : ((3 : ℕ) : ZMod l) = 0 := by
    push_cast
    linear_combination hz
  exact hl3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff 3 l).mp hthree))

/-- A prime factor of the indicated quotient has residue 2 mod 3 and exact
orders for both −2 and 2. The input `j` starts at zero, so the witnessed
prime power is `l^(j+1)`. -/
theorem prime_pow_witness {l : ℕ} (hl : l.Prime) (hl6 : l % 6 = 5) (j : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧
      q ∣ ((2 : ℕ) ^ (l ^ (j + 1)) + 1) / (2 ^ (l ^ j) + 1) ∧
      orderOf (-2 : ZMod q) = l ^ (j + 1) ∧
      orderOf (2 : ZMod q) = 2 * l ^ (j + 1) := by
  letI : Fact l.Prime := ⟨hl⟩
  have hlo : Odd l := Nat.odd_iff.mpr (by omega)
  have ho : Odd (l ^ j) := hlo.pow
  have hos : Odd (l ^ (j + 1)) := hlo.pow
  obtain ⟨Q, hQ, hmod⟩ := exists_quot_mod (z := 2 ^ (l ^ j)) hlo
  have hprod : (2 : ℕ) ^ (l ^ (j + 1)) + 1 = (2 ^ (l ^ j) + 1) * Q := by
    rw [pow_succ l j, pow_mul]
    exact (Nat.add_comm _ _).trans hQ
  have h3low : 3 ∣ (2 : ℕ) ^ (l ^ j) + 1 := by
    simpa only [one_pow] using (Odd.nat_add_dvd_pow_add_pow 2 1 ho)
  have hQ3 : Q % 3 = l % 3 := Nat.ModEq.of_dvd h3low hmod
  obtain ⟨q, hq, hqQ, hq3⟩ := exists_prime_mod3 Q (by omega)
  have hupp : q ∣ (2 : ℕ) ^ (l ^ (j + 1)) + 1 := by
    rw [hprod]
    exact hqQ.mul_left _
  have hnotlow : ¬q ∣ (2 : ℕ) ^ (l ^ j) + 1 := by
    intro hlow
    have ht : Q % q = l % q := Nat.ModEq.of_dvd hlow hmod
    have hdiv : q ∣ l := Nat.dvd_of_mod_eq_zero (ht.symm.trans (Nat.mod_eq_zero_of_dvd hqQ))
    have hmatch := (Nat.prime_dvd_prime_iff_eq hq hl).mp hdiv
    exact base_prime_not_dvd hl (by omega) (j + 1) (hmatch ▸ hupp)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have he : 2 ∣ (2 : ℕ) ^ (l ^ (j + 1)) := dvd_pow_self 2 (pow_ne_zero _ hl.ne_zero)
    exact absurd ((Nat.dvd_add_right he).mp hupp) (by decide)
  letI : Fact q.Prime := ⟨hq⟩
  have hn : orderOf (-2 : ZMod q) = l ^ (j + 1) :=
    orderOf_eq_prime_pow (fun h => hnotlow ((plus_dvd_iff_neg_two_pow ho).mpr h))
      ((plus_dvd_iff_neg_two_pow hos).mp hupp)
  have hminus : orderOf (-1 : ZMod q) = 2 := by
    rw [orderOf_neg_one, ringChar.eq (ZMod q) q, if_neg hq2]
  have hcop : (orderOf (-1 : ZMod q)).Coprime (orderOf (-2 : ZMod q)) := by
    rw [hminus, hn]
    exact hos.coprime_two_left
  have ho2 : orderOf (2 : ZMod q) = 2 * l ^ (j + 1) := by
    have hh := (Commute.all (-1 : ZMod q) (-2 : ZMod q)).orderOf_mul_eq_mul_orderOf_of_coprime hcop
    simpa only [neg_mul_neg, one_mul, hminus, hn] using hh
  refine ⟨q, hq, hq3, ?_, hn, ho2⟩
  rw [hprod, Nat.mul_div_cancel_left Q (by positivity)]
  exact hqQ

/-- Simultaneously choose distinct prime witnesses for every indicated prime
power dividing the odd number `a`. Each selected prime divides `2^a+1`. -/
theorem prime_pow_witnesses {a : ℕ} (ha : Odd a) (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∣ a ∧ ∃ l j : ℕ, l.Prime ∧ l % 6 = 5 ∧ d = l ^ (j + 1)) :
    ∃ f : D ↪ ℕ, ∀ d : D, (f d).Prime ∧ f d % 3 = 2 ∧ f d ∣ (2 : ℕ) ^ a + 1 ∧
      orderOf (-2 : ZMod (f d)) = (d : ℕ) := by
  classical
  have hex : ∀ d : D, ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ (2 : ℕ) ^ a + 1 ∧
      orderOf (-2 : ZMod q) = (d : ℕ) := by
    intro d
    obtain ⟨hda, l, j, hl, hl6, hd⟩ := hD d.val d.property
    obtain ⟨q, hq, hr, _, hn, _⟩ := prime_pow_witness hl hl6 j
    have hor : orderOf (-2 : ZMod q) = (d : ℕ) := hn.trans hd.symm
    refine ⟨q, hq, hr, (plus_dvd_iff_neg_two_pow ha).mpr ?_, hor⟩
    apply orderOf_dvd_iff_pow_eq_one.mp
    rwa [hor]
  choose f hf using hex
  refine ⟨⟨f, ?_⟩, hf⟩
  intro x y hxy
  apply Subtype.ext
  calc (x : ℕ) = orderOf (-2 : ZMod (f x)) := (hf x).2.2.2.symm
    _ = orderOf (-2 : ZMod (f y)) := by rw [hxy]
    _ = (y : ℕ) := (hf y).2.2.2

end FixedCorePrimePower

/- The seed-divisibility calculation follows the accepted R2.H2.R2 reduction.
The prime-product valuation calculation follows the accepted R2.H2.R3 reduction. -/
namespace FixedCoreBudget

theorem seed_dvd_u {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    2 ^ a + 1 ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
  have hb : 2 ^ a * c ≠ 0 := mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨z, hz⟩ := hc; omega
  have h2b : 2 ∈ (2 ^ a * c).primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _, hb⟩
  have hval : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, Nat.add_zero]
  simpa only [hval, Nat.add_comm 1 (2 ^ a)] using Finset.dvd_prod_of_mem
    (fun p : ℕ => 1 + p ^ (2 ^ a * c).factorization p) h2b

theorem seed_prime_cases {a c u : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime) (hs : 2 ^ a + 1 ∣ u)
    (E : u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p)
    {q : ℕ} (hq : q.Prime) (hqs : q ∣ 2 ^ a + 1) : q ∣ c ∨ q ∈ S := by
  have hq2 : ¬ q ∣ 2 := by
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
    subst q
    have ht : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
    omega
  have hx : q ∣ u * ∏ p ∈ S, (1 + p) := (hqs.trans hs).mul_right _
  rw [E] at hx
  rcases hq.dvd_mul.mp hx with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · exact (hq2 h).elim
    · rcases hq.dvd_mul.mp h with h | h
      · exact (hq2 (hq.dvd_of_dvd_pow h)).elim
      · exact Or.inl h
  · obtain ⟨p, hpS, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
    have he := (Nat.prime_dvd_prime_iff_eq hq (hp p hpS)).mp hqp
    exact Or.inr (he.symm ▸ hpS)

private theorem prime_product_val (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod (fun p hpS => (hp p hpS).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hpS => by rw [(hp p hpS).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem power_budget {a c u j : ℕ} {S T : Finset ℕ} (hc : c ≠ 0)
    (hthree : 3 ^ j ∣ 2 ^ a + 1)
    (hp : ∀ p ∈ S, p.Prime) (hs : 2 ^ a + 1 ∣ u)
    (E : u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p)
    (hTS : T ⊆ S) (ht : ∀ p ∈ T, p % 3 = 2) :
    T.card + j ≤ c.factorization 3 + (if 3 ∈ S then 1 else 0) := by
  have hpow : 3 ^ T.card ∣ ∏ p ∈ T, (1 + p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hpT => by
      have hh := ht p hpT
      omega)
  have hus : 3 ^ (T.card + j) ∣ u * ∏ p ∈ S, (1 + p) := by
    rw [pow_add, mul_comm (3 ^ T.card) (3 ^ j)]
    exact mul_dvd_mul (hthree.trans hs)
      (hpow.trans (Finset.prod_dvd_prod_of_subset T S (fun p => 1 + p) hTS))
  rw [E, show 2 * (2 ^ a * c) * (∏ p ∈ S, p) =
    2 ^ (a + 1) * (c * ∏ p ∈ S, p) by rw [pow_succ]; ac_rfl] at hus
  have hS : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hpS => (hp p hpS).ne_zero)
  have htwo : ¬ 3 ∣ 2 ^ (a + 1) := fun hh =>
    (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hh)
  have hval := (Nat.prime_three.pow_dvd_iff_le_factorization
    (mul_ne_zero (Nat.two_pow_pos (a + 1)).ne' (mul_ne_zero hc hS))).mp hus
  rw [Nat.factorization_mul (Nat.two_pow_pos (a + 1)).ne' (mul_ne_zero hc hS),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd htwo, zero_add,
    Nat.factorization_mul hc hS, Finsupp.add_apply, prime_product_val S hp 3] at hval
  exact hval

theorem residue_budget {a c u : ℕ} {S T : Finset ℕ} (ha : Odd a) (hc : c ≠ 0)
    (hp : ∀ p ∈ S, p.Prime) (hs : 2 ^ a + 1 ∣ u)
    (E : u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p)
    (hTS : T ⊆ S) (ht : ∀ p ∈ T, p % 3 = 2) :
    T.card + 1 ≤ c.factorization 3 + (if 3 ∈ S then 1 else 0) := by
  have hthree : 3 ^ 1 ∣ 2 ^ a + 1 := by
    simpa using (Odd.nat_add_dvd_pow_add_pow 2 1 (n := a) ha)
  exact power_budget hc hthree hp hs E hTS ht

private theorem compare_seed_support {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime)
    (E : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).card ≤
      c.primeFactors.card + (S.filter (fun p => p % 3 = 2)).card := by
  let T := (2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)
  let U := S.filter (fun p => p % 3 = 2)
  have hseed := seed_dvd_u (a := a) ha hc
  have hsub : T ⊆ c.primeFactors ∪ U := by
    intro q hq
    obtain ⟨hqf, hr⟩ := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hqf
    have hqd := Nat.dvd_of_mem_primeFactors hqf
    rcases seed_prime_cases ha hp hseed E hqp hqd with h | h
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqp, h, hc.pos.ne'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hr⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le c.primeFactors U)

theorem seed_residue_count {a c : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime)
    (E : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).card ≤
      c.primeFactors.card + c.factorization 3 := by
  let U := S.filter (fun p => p % 3 = 2)
  have hseed := seed_dvd_u (a := a) ha.pos hc
  have hu := residue_budget ha hc.pos.ne' hp hseed E (show U ⊆ S from Finset.filter_subset _ _)
    (fun p hpU => (Finset.mem_filter.mp hpU).2)
  have hU : U.card ≤ c.factorization 3 := by split_ifs at hu <;> omega
  exact (compare_seed_support ha.pos hc hp E).trans (Nat.add_le_add_left hU _)

theorem seed_residue_count_general {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime)
    (E : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).card ≤
      c.primeFactors.card + c.factorization 3 + 1 := by
  let U := S.filter (fun p => p % 3 = 2)
  have hseed := seed_dvd_u (a := a) ha hc
  have hu := power_budget hc.pos.ne' (by simp : 3 ^ 0 ∣ 2 ^ a + 1) hp hseed E
    (show U ⊆ S from Finset.filter_subset _ _) (fun p hpU => (Finset.mem_filter.mp hpU).2)
  have hU : U.card ≤ c.factorization 3 + 1 := by split_ifs at hu <;> omega
  have total := (compare_seed_support ha hc hp E).trans (Nat.add_le_add_left hU c.primeFactors.card)
  simpa only [Nat.add_assoc] using total

-- Prime extraction follows @adammcarter’s accepted R1.H2.R1.H1.R1 proof.
private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

theorem even_seed_residue_nonempty {a : ℕ} (ha : 2 ∣ a) :
    ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).Nonempty := by
  obtain ⟨k, hk⟩ := ha
  have hm : (2 ^ a + 1) % 3 = 2 := by
    rw [hk, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨p, hp, hd, hr⟩ := exists_prime_mod3 (2 ^ a + 1) hm
  exact ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, by positivity⟩, hr⟩⟩

theorem four_dvd_seed_residue_nonempty {a : ℕ} (ha : 4 ∣ a) :
    ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).Nonempty :=
  even_seed_residue_nonempty ((by decide : 2 ∣ 4).trans ha)

end FixedCoreBudget

/-! Pairs of distinct primes dividing `2^(2*m)+1` for odd `m`.
The Aurifeuillean identity, coprimality, congruences and prime extraction from
the two factors are adapted from @Progren's checked `even_mod8` in
R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1. The residue-two prime extraction
lemma is adapted from @adammcarter's R1.H2.R1.H1.R1.
The exact orders identify the divisor of the exponent for each witness. -/

namespace FixedCoreTwice

private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

private theorem four_pow_odd_add_one_mod25 (k : ℕ) :
    (4 ^ (2 * k + 1) + 1) % 25 = (5 * (2 * k + 1)) % 25 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep : 4 ^ (2 * (k + 1) + 1) + 1 = 16 * (4 ^ (2 * k + 1) + 1) - 15 := by
      have h1 : 4 ^ (2 * (k + 1) + 1) = 16 * 4 ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
        ring
      omega
    have hge : 15 ≤ 16 * (4 ^ (2 * k + 1) + 1) := by
      have : 1 ≤ 4 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    omega

private lemma not_dvd_25_two_pow_two_mul {d : ℕ} (hd : d % 2 = 1) (hd5 : ¬ 5 ∣ d) :
    ¬ 25 ∣ 2 ^ (2 * d) + 1 := by
  have hk : d = 2 * (d / 2) + 1 := by omega
  have h4 : 2 ^ (2 * d) = 4 ^ d := by
    rw [pow_mul]
    norm_num
  rw [h4, hk]
  intro h25
  have hmod : (4 ^ (2 * (d / 2) + 1) + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd h25
  rw [four_pow_odd_add_one_mod25] at hmod
  have : 5 ∣ 2 * (d / 2) + 1 := by omega
  rw [← hk] at this
  exact hd5 this

private lemma two_pow_mod3 (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    split_ifs at ih ⊢ <;> omega

private lemma two_pow_mod5 (n : ℕ) :
    2 ^ n % 5 = match n % 4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h, Nat.add_mod]

private lemma aurifeuillean_prod (k : ℕ) :
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) =
      2 ^ (2 * (2 * k + 1)) + 1 := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  zify [show 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 by omega]
  have hsq : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  have h2d : (2 : ℤ) ^ (2 * (2 * k + 1)) = ((2 : ℤ) ^ (2 * k + 1)) ^ 2 := by
    rw [mul_comm, pow_mul]
  linarith [hsq, h2d]

private lemma aurifeuillean_coprime (k : ℕ) :
    Nat.Coprime (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) := by
  set L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
  set M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLodd : L % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hpg : (Nat.gcd L M).minFac ∣ Nat.gcd L M := Nat.minFac_dvd _
  have hpL : (Nat.gcd L M).minFac ∣ L := hpg.trans (Nat.gcd_dvd_left L M)
  have hpM : (Nat.gcd L M).minFac ∣ M := hpg.trans (Nat.gcd_dvd_right L M)
  have hsub : M - L = 2 ^ (k + 2) := by
    have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    omega
  have hp2 : (Nat.gcd L M).minFac ∣ 2 ^ (k + 2) := by
    rw [← hsub]
    exact Nat.dvd_sub hpM hpL
  have hq2 : (Nat.gcd L M).minFac = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2)
  rw [hq2] at hpL
  omega

private theorem two_factor_primes {d : ℕ} (hd : d.Prime) (hd5 : d ≠ 5)
    (h8 : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ p q : ℕ, p ≠ q ∧
      (p.Prime ∧ p % 3 = 2 ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ∣ 2 ^ (2 * d) + 1) ∧
      (q.Prime ∧ q % 3 = 2 ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ 2 ^ (2 * d) + 1) := by
  have hdo : d % 2 = 1 := by omega
  have hnd25 : ¬ 25 ∣ 2 ^ (2 * d) + 1 := by
    apply not_dvd_25_two_pow_two_mul hdo
    intro h5d
    exact hd5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hd).mp h5d).symm
  set k := d / 2
  have hdk : d = 2 * k + 1 := by omega
  set L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
  set M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
  have hLM : L * M = 2 ^ (2 * d) + 1 := by rw [hdk]; exact aurifeuillean_prod k
  have hcop : Nat.Coprime L M := aurifeuillean_coprime k
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLodd : L % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  have hModd : M % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  -- Construct coprime odd numbers A, B dividing 2^(2d)+1, neither divisible by 5, both ≡ 2 (mod 3).
  have hAB : ∃ A B : ℕ, A ∣ L ∧ B ∣ M ∧ A % 3 = 2 ∧ B % 3 = 2 ∧ ¬ 5 ∣ A ∧ ¬ 5 ∣ B := by
    have hm3d : 2 ^ (2 * k + 1) % 3 = 2 := by rw [two_pow_mod3]; simp
    rcases h8 with h8 | h8
    · -- d ≡ 5 (mod 8) => k ≡ 2 (mod 4), k + 1 ≡ 3 (mod 4)
      have hm3k : 2 ^ (k + 1) % 3 = 2 := by rw [two_pow_mod3]; split_ifs <;> omega
      have hm5d : 2 ^ (2 * k + 1) % 5 = 2 := by
        rw [two_pow_mod5, show (2 * k + 1) % 4 = 1 by omega]; rfl
      have hm5k : 2 ^ (k + 1) % 5 = 3 := by
        rw [two_pow_mod5, show (k + 1) % 4 = 3 by omega]; rfl
      have hL5 : 5 ∣ L := by omega
      have hL3 : L % 3 = 1 := by omega
      have hM3 : M % 3 = 2 := by omega
      refine ⟨L / 5, M, Nat.div_dvd_of_dvd hL5, dvd_refl M, ?_, hM3, ?_, ?_⟩
      · have h5q : 5 * (L / 5) = L := Nat.mul_div_cancel' hL5
        omega
      · intro h5A
        apply hnd25
        rw [← hLM]
        have h25L : 25 ∣ L := by
          obtain ⟨t, ht⟩ := h5A
          refine ⟨t, ?_⟩
          have h5q : 5 * (L / 5) = L := Nat.mul_div_cancel' hL5
          omega
        exact h25L.mul_right M
      · intro h5M
        apply hnd25
        rw [← hLM]
        exact mul_dvd_mul hL5 h5M
    · -- d ≡ 7 (mod 8) => k ≡ 3 (mod 4), k + 1 ≡ 0 (mod 4)
      have hm3k : 2 ^ (k + 1) % 3 = 1 := by rw [two_pow_mod3]; split_ifs <;> omega
      have hm5d : 2 ^ (2 * k + 1) % 5 = 3 := by
        rw [two_pow_mod5, show (2 * k + 1) % 4 = 3 by omega]; rfl
      have hm5k : 2 ^ (k + 1) % 5 = 1 := by
        rw [two_pow_mod5, show (k + 1) % 4 = 0 by omega]; rfl
      have hM5 : 5 ∣ M := by omega
      have hL3 : L % 3 = 2 := by omega
      have hM3 : M % 3 = 1 := by omega
      refine ⟨L, M / 5, dvd_refl L, Nat.div_dvd_of_dvd hM5, hL3, ?_, ?_, ?_⟩
      · have h5q : 5 * (M / 5) = M := Nat.mul_div_cancel' hM5
        omega
      · intro h5L
        apply hnd25
        rw [← hLM]
        exact mul_dvd_mul h5L hM5
      · intro h5B
        apply hnd25
        rw [← hLM]
        have h25M : 25 ∣ M := by
          obtain ⟨t, ht⟩ := h5B
          refine ⟨t, ?_⟩
          have h5q : 5 * (M / 5) = M := Nat.mul_div_cancel' hM5
          omega
        exact h25M.mul_left L
  obtain ⟨A, B, hAL, hBM, hA3, hB3, hA5, hB5⟩ := hAB
  obtain ⟨p1, hp1, hp1A, hp13⟩ := exists_prime_mod3 A hA3
  obtain ⟨p2, hp2, hp2B, hp23⟩ := exists_prime_mod3 B hB3
  have hp1L : p1 ∣ L := hp1A.trans hAL
  have hp2M : p2 ∣ M := hp2B.trans hBM
  have hp1ne2 : p1 ≠ 2 := by rintro rfl; omega
  have hp2ne2 : p2 ≠ 2 := by rintro rfl; omega
  have hp1ne5 : p1 ≠ 5 := by rintro rfl; exact hA5 hp1A
  have hp2ne5 : p2 ≠ 5 := by rintro rfl; exact hB5 hp2B
  have hp1ne : p1 ≠ p2 := by
    rintro rfl
    have h1 : p1 ∣ Nat.gcd L M := Nat.dvd_gcd hp1L hp2M
    rw [hcop.gcd_eq_one] at h1
    exact hp1.not_dvd_one h1
  refine ⟨p1, p2, hp1ne, ⟨hp1, hp13, hp1ne2, hp1ne5, ?_⟩, ⟨hp2, hp23, hp2ne2, hp2ne5, ?_⟩⟩
  · rw [← hLM]
    exact hp1L.mul_right M
  · rw [← hLM]
    exact hp2M.mul_left L

private theorem twice_dvd_iff {q s : ℕ} (hs : Odd s) :
    q ∣ (2 : ℕ) ^ (2 * s) + 1 ↔ (-4 : ZMod q) ^ s = 1 := by
  have hnat : (2 : ℕ) ^ (2 * s) = 4 ^ s := by rw [pow_mul]; norm_num
  rw [hnat, hs.neg_pow (4 : ZMod q)]
  constructor
  · intro hd
    have hz : (4 : ZMod q) ^ s + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
        (ZMod.natCast_eq_zero_iff _ q).mpr hd
    linear_combination -hz
  · intro hz
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    push_cast
    linear_combination -hz

private theorem exact_orders {q d : ℕ} (hd : d.Prime) (hdo : Odd d)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hqd : q ∣ 2 ^ (2 * d) + 1) :
    orderOf (-4 : ZMod q) = d ∧ orderOf (2 : ZMod q) = 4 * d := by
  letI : Fact d.Prime := ⟨hd⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hne : (-4 : ZMod q) ≠ 1 := by
    intro h
    have hz : ((5 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -h
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp
      ((ZMod.natCast_eq_zero_iff 5 q).mp hz))
  have hn := orderOf_eq_prime ((twice_dvd_iff hdo).mp hqd) hne
  have hminus : orderOf (-1 : ZMod q) = 2 := by
    rw [orderOf_neg_one, ringChar.eq (ZMod q) q, if_neg hq2]
  have hcop : (orderOf (-1 : ZMod q)).Coprime (orderOf (-4 : ZMod q)) := by
    rw [hminus, hn]
    exact hdo.coprime_two_left
  have hfour : orderOf (4 : ZMod q) = 2 * d := by
    have hh := (Commute.all (-1 : ZMod q) (-4 : ZMod q)).orderOf_mul_eq_mul_orderOf_of_coprime hcop
    simpa only [neg_mul_neg, one_mul, hminus, hn] using hh
  have hsq : (2 : ZMod q) ^ 2 = 4 := by ring
  have hdv : 2 * d ∣ orderOf (2 : ZMod q) := by
    simpa only [hsq, hfour] using (orderOf_pow_dvd (x := (2 : ZMod q)) 2)
  have heven : 2 ∣ orderOf (2 : ZMod q) := (dvd_mul_right 2 d).trans hdv
  have heq := orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0) heven
  rw [hsq, hfour] at heq
  exact ⟨hn, by omega⟩

/-- The two residue-two prime witnesses for one divisor of the half-exponent.
The order of 2 is exactly four times that divisor at both primes. -/
theorem two_witnesses {m d : ℕ} (hm : Odd m) (hdm : d ∣ m)
    (hd : d.Prime) (hd5 : d ≠ 5) (h8 : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ p q : ℕ, p ≠ q ∧
      (p.Prime ∧ p % 3 = 2 ∧ p ∣ 2 ^ (2 * m) + 1 ∧
        orderOf (-4 : ZMod p) = d ∧ orderOf (2 : ZMod p) = 4 * d) ∧
      (q.Prime ∧ q % 3 = 2 ∧ q ∣ 2 ^ (2 * m) + 1 ∧
        orderOf (-4 : ZMod q) = d ∧ orderOf (2 : ZMod q) = 4 * d) := by
  have hdo : Odd d := Nat.odd_iff.mpr (by omega)
  obtain ⟨p, q, hne, hp, hq⟩ := two_factor_primes hd hd5 h8
  have liftPrime (r : ℕ) (hr : r.Prime ∧ r % 3 = 2 ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ 2 ^ (2 * d) + 1) :
      r.Prime ∧ r % 3 = 2 ∧ r ∣ 2 ^ (2 * m) + 1 ∧
        orderOf (-4 : ZMod r) = d ∧ orderOf (2 : ZMod r) = 4 * d := by
    obtain ⟨hr, h3, h2, h5, hdiv⟩ := hr
    obtain ⟨hord, htwo⟩ := exact_orders hd hdo hr h2 h5 hdiv
    refine ⟨hr, h3, (twice_dvd_iff hm).mpr ?_, hord, htwo⟩
    apply orderOf_dvd_iff_pow_eq_one.mp
    rwa [hord]
  exact ⟨p, q, hne, liftPrime p hp, liftPrime q hq⟩

/-- All pairs are simultaneously distinct. The finite index type has
cardinality twice the number of eligible prime divisors. -/
theorem witness_pairs {m : ℕ} (hm : Odd m) (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∣ m ∧ d.Prime ∧ d ≠ 5 ∧ (d % 8 = 5 ∨ d % 8 = 7)) :
    ∃ f : (D × Bool) ↪ ℕ, ∀ i : D × Bool,
      (f i).Prime ∧ f i % 3 = 2 ∧ f i ∣ 2 ^ (2 * m) + 1 ∧
      orderOf (-4 : ZMod (f i)) = (i.1 : ℕ) ∧ orderOf (2 : ZMod (f i)) = 4 * (i.1 : ℕ) := by
  classical
  have hex (d : D) := two_witnesses hm (hD d d.property).1 (hD d d.property).2.1
    (hD d d.property).2.2.1 (hD d d.property).2.2.2
  choose l r h using hex
  let f : D × Bool → ℕ := fun i => if i.2 then r i.1 else l i.1
  have hf (i : D × Bool) :
      (f i).Prime ∧ f i % 3 = 2 ∧ f i ∣ 2 ^ (2 * m) + 1 ∧
      orderOf (-4 : ZMod (f i)) = (i.1 : ℕ) ∧ orderOf (2 : ZMod (f i)) = 4 * (i.1 : ℕ) := by
    rcases i with ⟨d, b⟩
    cases b
    · simpa [f] using (h d).2.1
    · simpa [f] using (h d).2.2
  refine ⟨⟨f, ?_⟩, hf⟩
  rintro ⟨d, b⟩ ⟨e, c⟩ hxy
  have hde : d = e := by
    apply Subtype.ext
    calc (d : ℕ) = orderOf (-4 : ZMod (f (d, b))) := (hf (d, b)).2.2.2.1.symm
      _ = orderOf (-4 : ZMod (f (e, c))) := by rw [hxy]
      _ = (e : ℕ) := (hf (e, c)).2.2.2.1
  subst e
  cases b <;> cases c
  · rfl
  · exact False.elim ((h d).1 (by simpa [f] using hxy))
  · exact False.elim ((h d).1 (by simpa [f] using hxy.symm))
  · rfl

/-- The prime 5 and both witnesses for each eligible divisor all count
toward the residue-two prime support of the seed. -/
theorem seed_residue_lower_bound {m : ℕ} (hm : Odd m) (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∣ m ∧ d.Prime ∧ d ≠ 5 ∧ (d % 8 = 5 ∨ d % 8 = 7)) :
    2 * D.card + 1 ≤ ((2 ^ (2 * m) + 1).primeFactors.filter (fun p => p % 3 = 2)).card := by
  classical
  obtain ⟨f, hf⟩ := witness_pairs hm D hD
  let W := Finset.univ.map f
  have hfive : (-4 : ZMod 5) = 1 := by decide
  have h5W : 5 ∉ W := by
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
    have hord := (hf i).2.2.2.1
    rw [hi, hfive, orderOf_one] at hord
    have hlt := (hD i.1 i.1.property).2.1.one_lt
    omega
  have hsub : insert 5 W ⊆ (2 ^ (2 * m) + 1).primeFactors.filter (fun p => p % 3 = 2) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hmem
    · refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by norm_num, ?_, by positivity⟩, by decide⟩
      exact (twice_dvd_iff hm).mpr (by rw [hfive, one_pow])
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hmem
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨(hf i).1, (hf i).2.2.1, by positivity⟩, (hf i).2.1⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem h5W] at hc
  simpa [W, Nat.mul_comm] using hc

end FixedCoreTwice

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      Odd a → (∀ D : Finset ℕ,
        (∀ d ∈ D, d ∣ a ∧ ∃ l j : ℕ, l.Prime ∧ l % 6 = 5 ∧ d = l ^ (j + 1)) →
        D.card ≤ c.primeFactors.card + c.factorization 3) → a ≤ A

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ m : ℕ, Odd m → a = 2 * m → (∀ D : Finset ℕ,
        (∀ d ∈ D, d ∣ m ∧ d.Prime ∧ d ≠ 5 ∧ (d % 8 = 5 ∨ d % 8 = 7)) →
        2 * D.card + 1 ≤ c.primeFactors.card + c.factorization 3 + 1) → a ≤ A

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a →
      ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).Nonempty →
      ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).card ≤
        c.primeFactors.card + c.factorization 3 + 1 → a ≤ A

theorem odd_layer_bound {a c : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime)
    (E : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p)
    (D : Finset ℕ) (hD : ∀ d ∈ D, d ∣ a ∧ ∃ l j : ℕ, l.Prime ∧ l % 6 = 5 ∧ d = l ^ (j + 1)) :
    D.card ≤ c.primeFactors.card + c.factorization 3 := by
  classical
  let T := (2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)
  obtain ⟨f,hf⟩ := FixedCorePrimePower.prime_pow_witnesses ha D hD
  have hT (d : D) : f d ∈ T := by
    obtain ⟨hpr,hmod,hdvd,_⟩ := hf d
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by positivity⟩,hmod⟩
  let g : D → T := fun d => ⟨f d,hT d⟩
  have hin : Function.Injective g := fun _ _ he => f.injective (congrArg Subtype.val he)
  have hcard : D.card ≤ T.card := by simpa using Fintype.card_le_of_injective g hin
  exact hcard.trans (FixedCoreBudget.seed_residue_count ha hc hp E)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro odd twice four c hc powerful
  obtain ⟨A₁, h₁⟩ := odd c hc powerful
  obtain ⟨A₂, h₂⟩ := twice c hc powerful
  obtain ⟨A₄, h₄⟩ := four c hc powerful
  apply (Set.finite_Iic (max A₁ (max A₂ A₄))).subset
  intro a ha
  obtain ⟨ha,S,hs,hsub,hpr,E⟩ := ha
  have pos : 0 < a := by omega
  have hp : ∀ p ∈ S, p.Prime := fun p h => (hpr p h).1
  change a ≤ max A₁ (max A₂ A₄)
  by_cases ho : Odd a
  · have bound := h₁ a S ha hs hsub hpr E ho (odd_layer_bound ho hc hp E)
    omega
  have gen := FixedCoreBudget.seed_residue_count_general pos hc hp E
  by_cases hd : 4 ∣ a
  · have bound := h₄ a S ha hs hsub hpr E hd (FixedCoreBudget.four_dvd_seed_residue_nonempty hd) gen
    omega
  let m := a / 2
  have hm : Odd m := by rw [Nat.odd_iff] at ho ⊢; dsimp [m]; omega
  have he : a = 2 * m := by rw [Nat.odd_iff] at ho; dsimp [m]; omega
  have bound := h₂ a S ha hs hsub hpr E m hm he (by
    intro D hD
    have counted := FixedCoreTwice.seed_residue_lower_bound hm D hD
    rw [← he] at counted
    exact counted.trans gen)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5

import OMAReductions.R_Erdos1052_erdos_1052_R2

/-!
# A fixed-core family excluded by a divisor sum and the supply of three

Let c be the product of the nonsimple odd prime powers, U its unitary
divisor sum, and D the sum of 1/d over nontrivial divisors d of c.
This file excludes every completion when D ≤ 1/100 and 3 divides U.
It applies Graham's path estimate and bounds all paths with non-Mersenne
terminals by the mass of the divisors of the fixed core. Graham's 1989
paper and the prior Lean reductions supplying path and Mersenne estimates
are credited in the helper lemmas. The unrestricted finiteness result
remains open in each of the two residual classes.
-/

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

/-!
# Isolating 3 in the simple-prime graph of a fixed core

The three telescoping lemmas are from @adammcarter's Graham proof as
reused by @Dugongue in R2.H2.R1. The odd-edge size argument also occurs
in R1.H2.R1.H1.R1. The factorization of the core sum and the divisibility
of the product of shifted odd parts are from @ubuwaits's R2.H2.R3.
-/

namespace FixedCoreIsolatedThree

private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

private theorem odd_demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s:=S) (fun q : ℕ => ordCompl[2] (1+q))
    (fun q => 1+q) (fun q _ => Nat.ordCompl_dvd (1+q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1+q))
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)))
  rw [hbal, show 2*(2^a*c)*(∏ q ∈ S, q) = 2^(a+1)*(c*∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1+q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q≠0))).symm
  exact (hcop.pow_right (a+1)).dvd_of_dvd_mul_left hm

/-- A simple prime supplies only one factor to the balance equation. -/
private theorem no_simple_square {b u p : ℕ} {S : Finset ℕ}
    (hp : ∀ q ∈ S, q.Prime) (hpS : p ∈ S) (hout : ¬ p ∣ 2 * b)
    (E : u * (∏ q ∈ S, (q + 1)) = (2 * b) * ∏ q ∈ S, q) :
    ¬ p * p ∣ u * ∏ q ∈ S, (q + 1) := by
  intro hd
  rw [E, ← Finset.mul_prod_erase S (fun q => q) hpS, mul_left_comm] at hd
  have hr := Nat.dvd_of_mul_dvd_mul_left (hp p hpS).pos hd
  rcases (hp p hpS).dvd_mul.mp hr with h | h
  · exact hout h
  · obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff (hp p hpS).prime _).mp h
    have he := (Nat.prime_dvd_prime_iff_eq (hp p hpS) (hp q (Finset.mem_of_mem_erase hq))).mp hdq
    exact (Finset.ne_of_mem_erase hq) he.symm

private theorem unique_successor_use {b u : ℕ} {S : Finset ℕ}
    (hp : ∀ q ∈ S, q.Prime) (hout : ∀ q ∈ S, ¬ q ∣ 2 * b)
    (E : u * (∏ q ∈ S, (q + 1)) = (2 * b) * ∏ q ∈ S, q)
    {r q t : ℕ} (hr : r ∈ S) (hq : q ∈ S) (ht : t ∈ S)
    (hd : r ∣ q + 1) (hd' : r ∣ t + 1) : q = t := by
  by_contra hne
  apply no_simple_square hp hr (hout r hr) E
  have hsub : ({q, t} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hq
    · rw [Finset.mem_singleton.mp hx]; exact ht
  have hdiv := Finset.prod_dvd_prod_of_subset ({q, t} : Finset ℕ) S (fun x => x + 1) hsub
  rw [Finset.prod_pair hne] at hdiv
  exact ((mul_dvd_mul hd hd').trans hdiv).mul_left _

/-- Deleting 3 gives paths with endpoints exactly at primes with no successor in the full set. -/
private theorem path_leaves {S : Finset ℕ} (hthree : 3 ∈ S)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hn : ∀ q ∈ S, ¬ 3 ∣ q + 1)
    (uniq : ∀ r ∈ S, ∀ p ∈ S, ∀ q ∈ S, r ∣ p + 1 → r ∣ q + 1 → p = q) :
    ∃ L : Finset ℕ, L ⊆ S.erase 3 ∧
      (∀ q ∈ L, ∀ r ∈ S, ¬ r ∣ q + 1) ∧
      (∏ p ∈ S, (1 + 1 / (p : ℚ))) ≤
        (4 / 3 : ℚ) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  classical
  let R := S.erase 3
  have hRS : R ⊆ S := Finset.erase_subset _ _
  let B := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let g := fun (q : ℕ) => if h : ∃ r ∈ R, r ∣ q + 1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ R, r ∣ q + 1) : g q ∈ R ∧ g q ∣ q + 1 := by
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have edge {q : ℕ} (hg : g q ∈ R) : g q ∣ q + 1 := by
    by_cases h : ∃ r ∈ R, r ∣ q + 1
    · exact (spec h).2
    · have hz : 0 ∈ R := by simpa only [g, dif_neg h] using hg
      exact (Nat.not_prime_zero (hp 0 (hRS hz)).1).elim
  have grow {p : ℕ} (h : p ∈ R) (hg : g p ∈ R) : 2 * g p ≤ p + 1 :=
    two_mul_le (hp _ (hRS hg)).1 (hp _ (hRS hg)).2
      (hp _ (hRS h)).1 (hp _ (hRS h)).2 (edge hg)
  let L := R.filter (fun q => g q ∉ R)
  have hL : L ⊆ R := Finset.filter_subset _ _
  have hb : (∏ p ∈ R, (1 + 1 / (p : ℚ))) ≤ ∏ q ∈ L, B q := by
    apply path_bound g B R.card R rfl
    · exact fun p h => (hp p (hRS h)).1.pos
    · intro p h hg
      have := grow h hg
      have := (hp _ (hRS hg)).1.two_le
      omega
    · intro p h r hr hg he
      exact uniq _ (hRS hg) p (hRS h) r (hRS hr) (edge hg)
        (by rw [he]; exact edge (he ▸ hg))
    · exact fun p h => one_add_le_B (hp p (hRS h)).1.two_le
    · exact fun p h hg => B_step (hp _ (hRS hg)).1.two_le (grow h hg)
  refine ⟨L, hL, ?_, ?_⟩
  · intro q hq r hr hd
    by_cases he : r = 3
    · subst r
      exact hn q (hRS (hL hq)) hd
    · have hrR : r ∈ R := Finset.mem_erase.mpr ⟨he, hr⟩
      exact (Finset.mem_filter.mp hq).2 ((spec ⟨r, hrR, hd⟩).1)
  · rw [← Finset.mul_prod_erase S (fun p : ℕ => 1 + 1 / (p : ℚ)) hthree]
    change (1 + 1 / 3 : ℚ) * _ ≤ (4 / 3 : ℚ) * _
    rw [show (1 + 1 / 3 : ℚ) = 4 / 3 by norm_num]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem isolated_three_leaf_bound {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hc3 : ¬ 3 ∣ c)
    (hσ : 3 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (E : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q) :
    3 ∈ S ∧ (∀ q ∈ S, ¬ 3 ∣ q + 1) ∧
    ∃ L : Finset ℕ, L ⊆ S.erase 3 ∧
      (∀ q ∈ L, ∀ r ∈ S, ¬ r ∣ q + 1) ∧
      (∏ p ∈ S, (1 + 1 / (p : ℚ))) ≤
        (4 / 3 : ℚ) * (∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ∧
      (∏ q ∈ L, ordCompl[2] (q + 1)) ∣ c ∧
      (∀ q ∈ L, ∃ e d : ℕ, 1 ≤ e ∧ 0 < d ∧ d ∣ c ∧ q + 1 = 2 ^ e * d) := by
  classical
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  have E' : u * (∏ q ∈ S, (q + 1)) = 2 * b * ∏ q ∈ S, q := by
    have he : u * (∏ q ∈ S, (1 + q)) = 2 * b * ∏ q ∈ S, q := E
    simpa only [Nat.add_comm 1] using he
  have h3u : 3 ∣ u := by
    dsimp only [u, b]
    rw [sigma_power_two_times ha hc hc.pos.ne']
    exact hσ.mul_left _
  have ht : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  have hpr (q : ℕ) (hq : q ∈ S) := (hp q hq).1
  have hn2 (q : ℕ) (hq : q ∈ S) : q ≠ 2 := by
    rintro rfl
    exact (hp 2 hq).2 ht
  have hout (q : ℕ) (hq : q ∈ S) : ¬ q ∣ 2 * b := by
    intro hh
    rcases (hpr q hq).dvd_mul.mp hh with h | h
    · exact hn2 q hq ((Nat.prime_dvd_prime_iff_eq (hpr q hq) Nat.prime_two).mp h)
    · exact (hp q hq).2 h
  have h3out : ¬ 3 ∣ 2 * b := by
    intro hh
    rcases Nat.prime_three.dvd_mul.mp hh with h | h
    · exact (by decide : ¬ (3 : ℕ) ∣ 2) h
    · rcases Nat.prime_three.dvd_mul.mp h with h | h
      · exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
      · exact hc3 h
  have h3S : 3 ∈ S := by
    have hh : 3 ∣ u * ∏ q ∈ S, (q + 1) := h3u.mul_right _
    rw [E'] at hh
    have hd := (Nat.prime_three.dvd_mul.mp hh).resolve_left h3out
    obtain ⟨p, hpS, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq Nat.prime_three (hpr p hpS)).mp hdp]
  have hnone (q : ℕ) (hq : q ∈ S) : ¬ 3 ∣ q + 1 := by
    intro hd
    exact no_simple_square hpr h3S h3out E'
      (mul_dvd_mul h3u (hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hq)))
  obtain ⟨L, hL, terminal, bound⟩ := path_leaves h3S
    (fun q hq => ⟨hpr q hq, hn2 q hq⟩) hnone
    (fun _ hr _ hq _ ht' h h' => unique_successor_use hpr hout E' hr hq ht' h h')
  have hLS : L ⊆ S := fun q hq => Finset.mem_of_mem_erase (hL hq)
  let d := fun q : ℕ => ordCompl[2] (q + 1)
  have hall : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q := by
    simpa only [d, Nat.add_comm 1] using odd_demands_divide E
  have hdiv := (Finset.prod_dvd_prod_of_subset L S d hLS).trans hall
  have hcop : (∏ q ∈ L, d q).Coprime (∏ r ∈ S, r) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    refine ((hpr r hr).coprime_iff_not_dvd.mpr ?_).symm
    intro hdr
    exact terminal q hq r hr (hdr.trans (Nat.ordCompl_dvd (q + 1) 2))
  have hdc := hcop.dvd_of_dvd_mul_right hdiv
  refine ⟨h3S, hnone, L, hL, terminal, bound, hdc, ?_⟩
  intro q hq
  let e := (q + 1).factorization 2
  have hodd := ((hpr q (hLS hq)).eq_two_or_odd).resolve_left (hn2 q (hLS hq))
  have htq : 2 ∣ q + 1 := by omega
  exact ⟨e, d q, (Nat.prime_two.dvd_iff_one_le_factorization (by omega : q + 1 ≠ 0)).mp htq,
    Nat.ordCompl_pos 2 (by omega : q + 1 ≠ 0),
    (Finset.dvd_prod_of_mem d hq).trans hdc, (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩

/-- Once the core sum supplies 3, the seed cannot supply a second copy. -/
theorem three_not_dvd_seed {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hσ : 3 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) (h3 : 3 ∈ S)
    (E : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q) : ¬ 3 ∣ 2 ^ a + 1 := by
  let u := ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)
  have hbal : u * (∏ q ∈ S, (q + 1)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q := by
    have he : u * (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q := E
    simpa only [Nat.add_comm 1] using he
  have hout : ¬ 3 ∣ 2 * (2 ^ a * c) := fun h =>
    (Nat.prime_three.dvd_mul.mp h).elim (by decide : ¬ (3 : ℕ) ∣ 2) (hp 3 h3).2
  intro hs
  have hu : 3 * 3 ∣ u := by
    dsimp only [u]
    rw [sigma_power_two_times ha hc hc.pos.ne']
    exact mul_dvd_mul hs hσ
  exact no_simple_square (fun p h => (hp p h).1) h3 hout hbal (hu.mul_right _)

end FixedCoreIsolatedThree

namespace FixedCoreMixedMass


private theorem half_powers_sum (J : Finset ℕ) :
    ∑ j ∈ J, (1 / 2 : ℚ) ^ j ≤ 2 := by
  let M := J.sup id + 1
  have hsub : J ⊆ Finset.range M := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  calc
    ∑ j ∈ J, (1 / 2 : ℚ) ^ j ≤ ∑ j ∈ Finset.range M, (1 / 2 : ℚ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (1 / 2 : ℚ) ^ 0 / (1 - 1 / 2) := by
      rw [Finset.range_eq_Ico]
      exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 2 := by norm_num

/-- The first power of two has already been factored out of the exponent.
For each row d, distinct leaves yield distinct residual exponents j. -/
theorem mixed_row_sum (L K : Finset ℕ) (hK : ∀ d ∈ K, 0 < d)
    (cover : ∀ q ∈ L, ∃ d ∈ K, ∃ j : ℕ, q + 1 = 2 ^ (j + 1) * d) :
    ∑ q ∈ L, 2 / ((q : ℚ) + 1) ≤ 2 * ∑ d ∈ K, 1 / (d : ℚ) := by
  classical
  have sel : ∀ q : ℕ, ∃ d j : ℕ, q ∈ L → d ∈ K ∧ q + 1 = 2 ^ (j + 1) * d := by
    intro q
    by_cases hq : q ∈ L
    · obtain ⟨d, hd, j, hj⟩ := cover q hq
      exact ⟨d, j, fun _ => ⟨hd, hj⟩⟩
    · exact ⟨0, 0, fun h => (hq h).elim⟩
  choose row col spec using sel
  have hmaps : ∀ q ∈ L, row q ∈ K := fun q hq => (spec q hq).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := row) (t := K) hmaps,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  let S := L.filter (fun q => row q = d)
  have he : ∀ q ∈ S, q + 1 = 2 ^ (col q + 1) * d := by
    intro q hq
    obtain ⟨hL, hr⟩ := Finset.mem_filter.mp hq
    simpa only [hr] using (spec q hL).2
  have hinj : ∀ x ∈ S, ∀ y ∈ S, col x = col y → x = y := by
    intro x hx y hy hxy
    exact Nat.add_right_cancel ((he x hx).trans (by simpa only [hxy] using (he y hy).symm))
  have hdq : (0 : ℚ) < d := by exact_mod_cast hK d hd
  change (∑ q ∈ S, 2 / ((q : ℚ) + 1)) ≤ 2 * (1 / (d : ℚ))
  calc
    (∑ q ∈ S, 2 / ((q : ℚ) + 1)) =
        ∑ j ∈ S.image col, (1 / (d : ℚ)) * (1 / 2 : ℚ) ^ j := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun q hq => ?_
      have heq : (q : ℚ) + 1 = (2 : ℚ) ^ (col q + 1) * (d : ℚ) := by
        exact_mod_cast he q hq
      rw [heq, pow_succ, one_div_pow]
      have hpow : (2 : ℚ) ^ col q ≠ 0 := by positivity
      field_simp [hdq.ne', hpow] <;> ring
    _ = (1 / (d : ℚ)) * ∑ j ∈ S.image col, (1 / 2 : ℚ) ^ j := by
      rw [Finset.mul_sum]
    _ ≤ (1 / (d : ℚ)) * 2 :=
      mul_le_mul_of_nonneg_left (half_powers_sum _) (by positivity)
    _ = 2 * (1 / (d : ℚ)) := mul_comm _ _

private theorem one_sub_sum_le_prod (L : Finset ℕ) (t : ℕ → ℚ)
    (ht : ∀ q ∈ L, 0 ≤ t q ∧ t q ≤ 1) :
    1 - ∑ q ∈ L, t q ≤ ∏ q ∈ L, (1 - t q) := by
  induction L using Finset.induction_on with
  | empty => simp
  | insert q L hq ih =>
    have hq' := ht q (Finset.mem_insert_self q L)
    have hL : ∀ p ∈ L, 0 ≤ t p ∧ t p ≤ 1 :=
      fun p hp => ht p (Finset.mem_insert_of_mem hp)
    have hs : 0 ≤ ∑ p ∈ L, t p := Finset.sum_nonneg fun p hp => (hL p hp).1
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    calc
      1 - (t q + ∑ p ∈ L, t p) ≤ (1 - t q) * (1 - ∑ p ∈ L, t p) := by
        nlinarith [mul_nonneg hq'.1 hs]
      _ ≤ (1 - t q) * ∏ p ∈ L, (1 - t p) :=
        mul_le_mul_of_nonneg_left (ih hL) (sub_nonneg.mpr hq'.2)

/-- Each path contributes at most `(q+1)/(q-1)` at its mixed leaf.
The size hypothesis is necessary even when `L` is empty. -/
theorem mixed_leaf_product {c : ℕ} (hc : c ≠ 0) (L : Finset ℕ)
    (hL : ∀ q ∈ L, 1 < q)
    (mixed : ∀ q ∈ L, ∃ e d : ℕ,
      1 ≤ e ∧ 1 < d ∧ d ∣ c ∧ q + 1 = 2 ^ e * d)
    (hsmall : 2 * (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) < 1) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - 2 * (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ))) := by
  let K := c.divisors.filter (fun d => 1 < d)
  have hK : ∀ d ∈ K, 0 < d := fun d hd => lt_trans Nat.zero_lt_one (Finset.mem_filter.mp hd).2
  have cover : ∀ q ∈ L, ∃ d ∈ K, ∃ j : ℕ, q + 1 = 2 ^ (j + 1) * d := by
    intro q hq
    obtain ⟨e, d, hpos, hd, hdc, eq⟩ := mixed q hq
    refine ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdc, hc⟩, hd⟩, ?_⟩
    cases e with
    | zero => omega
    | succ j => exact ⟨j, eq⟩
  let t : ℕ → ℚ := fun q => 2 / ((q : ℚ) + 1)
  let b : ℕ → ℚ := fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hr : ∑ q ∈ L, t q ≤ 2 * (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) := mixed_row_sum L K hK cover
  have hp : ∀ q ∈ L, (1 : ℚ) < q := fun q hq => by exact_mod_cast hL q hq
  have ht : ∀ q ∈ L, 0 ≤ t q ∧ t q ≤ 1 := by
    intro q hq
    change 0 ≤ 2 / ((q : ℚ) + 1) ∧ 2 / ((q : ℚ) + 1) ≤ 1
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith [hp q hq])⟩
  have hb : 0 ≤ ∏ q ∈ L, b q := Finset.prod_nonneg fun q hq =>
    div_nonneg (by positivity) (sub_nonneg.mpr (hp q hq).le)
  have hid : (∏ q ∈ L, (1 - t q)) * (∏ q ∈ L, b q) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro q hq
    dsimp [b, t]
    have hm : (q : ℚ) - 1 ≠ 0 := (sub_pos.mpr (hp q hq)).ne'
    have ha : (q : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hm, ha] <;> ring
  have hweight : 1 - 2 * (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ ∏ q ∈ L, (1 - t q) :=
    (sub_le_sub_left hr 1).trans (one_sub_sum_le_prod L t ht)
  change (∏ q ∈ L, b q) ≤ 1 / (1 - 2 * (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)))
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hweight hb).trans hid.le

end FixedCoreMixedMass

/-! Uniform product bound for Mersenne prime leaves distinct from 3.
The three private lemmas below are @adammcarter's accepted R1.H2.R1
`tail_bound`, `mersenne_small` and `mersenne_bound`, with their original proofs.
They isolate 3, 7, 31 and 127 and bound the remaining product starting at 8191.
The public specialization assigns weight 1 at the absent prime 3. -/

namespace FixedCorePureMass

private theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

private theorem mersenne_bound (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤ 2048 / 2047 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 8191), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity

/-- The exact constant from the three small leaves 7, 31, 127 and the
geometric tail from 8191. -/
theorem pure_leaf_product_exact (M : Finset ℕ) (hp : ∀ q ∈ M, q.Prime)
    (h3 : ∀ q ∈ M, q ≠ 3) (hpow : ∀ q ∈ M, ∃ k : ℕ, q + 1 = 2 ^ k) :
    ∏ q ∈ M, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 8388608 / 5803245 := by
  let b : ℕ → ℚ := fun q => if q = 3 then 1 else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hb (q : ℕ) (hq : q ∈ M) : b q = ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
    if_neg (h3 q hq)
  have hweight (q : ℕ) (hq : q ∈ M) : 0 < b q ∧ b q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    rw [hb q hq]
    have hq' : (1 : ℚ) < q := by exact_mod_cast (hp q hq).one_lt
    exact ⟨div_pos (by positivity) (sub_pos.mpr hq'), le_rfl⟩
  calc
    ∏ q ∈ M, (((q : ℚ) + 1) / ((q : ℚ) - 1)) = ∏ q ∈ M, b q :=
      Finset.prod_congr rfl (fun q hq => (hb q hq).symm)
    _ ≤ (b 3 * b 7 * b 31 * b 127) * (2048 / 2047) :=
      mersenne_bound b M hp hpow hweight (by norm_num [b])
    _ = 8388608 / 5803245 := by norm_num [b]

/-- Pure Mersenne leaf factor in the fixed-core bound. -/
theorem pure_leaf_product (M : Finset ℕ) (hp : ∀ q ∈ M, q.Prime)
    (h3 : ∀ q ∈ M, q ≠ 3) (hpow : ∀ q ∈ M, ∃ k : ℕ, q + 1 = 2 ^ k) :
    ∏ q ∈ M, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 3072 / 2115 :=
  (pure_leaf_product_exact M hp h3 hpow).trans (by norm_num)

end FixedCorePureMass

namespace FixedCoreAbundancy

open OMA.R_Erdos1052_erdos_1052_R2 (prod_primeFactors_pow_self)

/-- The unitary abundancy index of the core is a product of rational local factors. -/
theorem core_ratio {c : ℕ} (hc : c ≠ 0) :
    ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / c =
      ∏ p ∈ c.primeFactors, (1 + 1 / (p : ℚ) ^ c.factorization p) := by
  have den : (∏ p ∈ c.primeFactors, (p : ℚ) ^ c.factorization p) = c := by
    exact_mod_cast prod_primeFactors_pow_self hc
  have num : ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) =
      ∏ p ∈ c.primeFactors, (1 + (p : ℚ) ^ c.factorization p) := by push_cast <;> rfl
  rw [num, ← den, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : 0 < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  field_simp [ne_of_gt (pow_pos hp0 (c.factorization p))] <;> ring

/-- A finite product estimate requiring only nonnegativity of the summands. -/
private theorem product_times_gap (P : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ p ∈ P, 0 ≤ x p) :
    (∏ p ∈ P, (1 + x p)) * (1 - ∑ p ∈ P, x p) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hmem ih =>
    have hx0 := hx p (Finset.mem_insert_self p P)
    have hrest : ∀ q ∈ P, 0 ≤ x q := fun q hq => hx q (Finset.mem_insert_of_mem hq)
    have hs : 0 ≤ ∑ q ∈ P, x q := Finset.sum_nonneg hrest
    have hp : 0 ≤ ∏ q ∈ P, (1 + x q) := Finset.prod_nonneg fun q hq => by linarith [hrest q hq]
    rw [Finset.prod_insert hmem, Finset.sum_insert hmem]
    calc
      (1 + x p) * (∏ q ∈ P, (1+x q)) * (1 - (x p + ∑ q ∈ P, x q)) =
          (∏ q ∈ P, (1+x q)) * ((1+x p)*(1-(x p + ∑ q ∈ P, x q))) := by ring
      _ ≤ (∏ q ∈ P, (1+x q)) * (1 - ∑ q ∈ P, x q) := by
        apply mul_le_mul_of_nonneg_left _ hp
        nlinarith [mul_nonneg hx0 (add_nonneg hx0 hs)]
      _ ≤ 1 := ih hrest

/-- A powerful core whose nontrivial divisors have reciprocal sum at most 1/100
    has unitary abundancy index at most 200/199. -/
theorem core_mass_bound {c : ℕ} (hc : c ≠ 0)
    (powerful : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (mass : (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1/100) :
    ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / c ≤ 200/199 := by
  let x (p : ℕ) : ℚ := 1 / (p : ℚ) ^ c.factorization p
  have sub : c.primeFactors ⊆ c.divisors.filter (fun d => 1 < d) := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp,hc⟩,
      (Nat.prime_of_mem_primeFactors hp).one_lt⟩
  have hs : (∑ p ∈ c.primeFactors, 1 / (p : ℚ)) ≤ 1/100 :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans mass
  have small (p : ℕ) (hp : p ∈ c.primeFactors) : 2*x p ≤ 1/(p : ℚ) := by
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : 0 < (p : ℚ) := by linarith
    have he := pow_le_pow_right₀ (show (1 : ℚ) ≤ p by linarith) (powerful p hp)
    have hpow : 2*(p : ℚ) ≤ (p : ℚ)^c.factorization p :=
      (show 2*(p : ℚ) ≤ (p : ℚ)^2 by nlinarith [mul_nonneg (sub_nonneg.mpr hp2) hp0.le]).trans he
    have h := one_div_le_one_div_of_le (by positivity : 0 < 2*(p : ℚ)) hpow
    change 2 * (1 / (p : ℚ)^c.factorization p) ≤ 1/(p : ℚ)
    calc
      _ ≤ 2*(1/(2*(p : ℚ))) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by field_simp [hp0.ne'] <;> ring
  have bound : (∑ p ∈ c.primeFactors, x p) ≤ 1/200 := by
    have h := (Finset.sum_le_sum small).trans hs
    rw [← Finset.mul_sum] at h
    linarith
  have hx : ∀ p ∈ c.primeFactors, 0 ≤ x p := fun p _ => by dsimp [x]; positivity
  have hp : 0 ≤ ∏ p ∈ c.primeFactors, (1 + x p) :=
    Finset.prod_nonneg fun p h => by linarith [hx p h]
  have gap := product_times_gap c.primeFactors x hx
  have hfinal := mul_le_mul_of_nonneg_left (show (199/200 : ℚ) ≤ 1 - ∑ p ∈ c.primeFactors, x p by linarith) hp
  rw [core_ratio hc]
  change (∏ p ∈ c.primeFactors, (1+x p)) ≤ 200/199
  linarith

/-- The mass hypothesis rules out every nontrivial divisor below 100. -/
theorem no_small_divisor {c p : ℕ} (hc : c ≠ 0)
    (mass : (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1/(d : ℚ)) ≤ 1/100)
    (h2 : 1 < p) (h100 : p < 100) : ¬ p ∣ c := by
  intro hd
  have inD : p ∈ c.divisors.filter (fun d => 1 < d) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hc⟩,h2⟩
  have h : 1/(p : ℚ) ≤ 1/100 := (Finset.single_le_sum
    (f := fun d : ℕ => 1/(d : ℚ)) (fun _ _ => by positivity) inD).trans mass
  have hp : 0 < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have bad := (div_le_div_iff₀ hp (by norm_num : (0 : ℚ) < 100)).mp h
  have hlt : (p : ℚ) < 100 := by exact_mod_cast h100
  linarith

/-- Divide the integral balance by the nonzero prime powers and simple factors. -/
theorem balance_ratio {a c U : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hpos : ∀ p ∈ S, 0 < p)
    (hbal : ((2^a+1)*U) * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    (1 + 1/(2 : ℚ)^a) * ((U : ℚ)/c) * (∏ p ∈ S, (1+1/(p : ℚ))) = 2 := by
  have h : ((2 : ℚ)^a+1)*(U : ℚ)*(∏ p ∈ S, (1+(p : ℚ))) =
      2*((2 : ℚ)^a*(c : ℚ))*(∏ p ∈ S, (p : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_one, Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℚ) hbal
  have hp : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hq : (∏ p ∈ S, (1+1/(p : ℚ))) =
      (∏ p ∈ S, (1+(p : ℚ))) / (∏ p ∈ S, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hn : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    field_simp [hn] <;> ring
  rw [hq]
  have hn : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have ha : (2 : ℚ)^a ≠ 0 := by positivity
  field_simp [hp.ne',hn,ha] <;> linear_combination h

end FixedCoreAbundancy

/- The reduction generator includes GenericBudget, IsolatedThree, MixedMass,
PureMass and CoreMass ahead of this wrapper in the parent namespace. -/
namespace FixedCoreMixedConclusion

/-- If the unitary divisor sum of a powerful odd core supplies 3, every
certificate in the R2 range has reciprocal mass exceeding one hundredth. -/
theorem sparse_core_impossible {a c : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : Odd c)
    (powerful : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hσ : 3 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))
    (hmass : (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (E : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q) : False := by
  classical
  have ha0 : 0 < a := by omega
  have hc3 : ¬ 3 ∣ c := FixedCoreAbundancy.no_small_divisor hc.pos.ne' hmass (by norm_num) (by norm_num)
  have hc5 : ¬ 5 ∣ c := FixedCoreAbundancy.no_small_divisor hc.pos.ne' hmass (by norm_num) (by norm_num)
  have hprime (q : ℕ) (hq : q ∈ S) := (hp q hq).1
  obtain ⟨h3S, hnone, L, hL, _, hpath, _, hshape⟩ :=
    FixedCoreIsolatedThree.isolated_three_leaf_bound ha0 hc hc3 hσ hp E
  have hodd : ¬ Odd a := by
    intro h
    apply FixedCoreIsolatedThree.three_not_dvd_seed ha0 hc hσ hp h3S E
    simpa using (Odd.nat_add_dvd_pow_add_pow 2 1 (n := a) h)
  have hfour : 4 ∣ a := by
    by_contra hn
    let m := a / 2
    have hm : Odd m := by rw [Nat.odd_iff] at hodd ⊢; dsimp [m]; omega
    have he : a = 2 * m := by rw [Nat.odd_iff] at hodd; dsimp [m]; omega
    have hd : 5 ∣ 2 ^ a + 1 := by
      rw [he, pow_mul]
      change 5 ∣ 4 ^ m + 1
      simpa using (Odd.nat_add_dvd_pow_add_pow 4 1 (n := m) hm)
    have h5p : Nat.Prime 5 := by decide
    have h5S := (FixedCoreBudget.seed_prime_cases ha0 hprime
      (FixedCoreBudget.seed_dvd_u ha0 hc) E h5p hd).resolve_left hc5
    exact hnone 5 h5S (by decide)
  have h8 : 8 ≤ a := by omega
  let pure := fun q : ℕ => ∃ k : ℕ, q + 1 = 2 ^ k
  let M := L.filter pure
  let C := L.filter (fun q => ¬ pure q)
  let B := fun q : ℕ => ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hLS {q : ℕ} (hq : q ∈ L) : q ∈ S := Finset.mem_of_mem_erase (hL hq)
  have hC {q : ℕ} (hq : q ∈ C) : q ∈ L := (Finset.mem_filter.mp hq).1
  have hpure : (∏ q ∈ M, B q) ≤ 8388608 / 5803245 := by
    apply FixedCorePureMass.pure_leaf_product_exact
    · exact fun _ h => hprime _ (hLS (Finset.mem_filter.mp h).1)
    · exact fun _ h => Finset.ne_of_mem_erase (hL (Finset.mem_filter.mp h).1)
    · exact fun _ h => (Finset.mem_filter.mp h).2
  let D := (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ))
  have hD : D ≤ 1 / 100 := hmass
  have hpos : 0 < 1 - 2 * D := by linarith
  have mixed_shape : ∀ q ∈ C, ∃ e d : ℕ,
      1 ≤ e ∧ 1 < d ∧ d ∣ c ∧ q + 1 = 2 ^ e * d := by
    intro q hq
    obtain ⟨e, d, he, hd, hdc, hqeq⟩ := hshape q (hC hq)
    refine ⟨e, d, he, ?_, hdc, hqeq⟩
    by_contra! h
    have hone : d = 1 := by omega
    exact (Finset.mem_filter.mp hq).2 ⟨e, by simpa only [hone, mul_one] using hqeq⟩
  have hmixed : (∏ q ∈ C, B q) ≤ 50 / 49 := by
    apply le_trans (FixedCoreMixedMass.mixed_leaf_product hc.pos.ne' C
      (fun q hq => (hprime q (hLS (hC hq))).one_lt) mixed_shape
      (by change 2 * D < 1; linarith))
    change 1 / (1 - 2 * D) ≤ 50 / 49
    apply (div_le_iff₀ hpos).mpr
    linarith
  have hC0 : 0 ≤ ∏ q ∈ C, B q := Finset.prod_nonneg fun q hq => by
    have hq1 : (1 : ℚ) < q := by exact_mod_cast (hprime q (hLS (hC hq))).one_lt
    exact div_nonneg (by positivity) (sub_nonneg.mpr hq1.le)
  have hsplit : (∏ q ∈ M, B q) * (∏ q ∈ C, B q) = ∏ q ∈ L, B q :=
    Finset.prod_filter_mul_prod_filter_not L pure B
  have hLbound : (∏ q ∈ L, B q) ≤ (8388608 / 5803245) * (50 / 49) := by
    rw [← hsplit]
    exact mul_le_mul hpure hmixed hC0 (by norm_num)
  have hSbound := hpath.trans (mul_le_mul_of_nonneg_left hLbound (by norm_num : (0 : ℚ) ≤ 4 / 3))
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hU : (U : ℚ) / c ≤ 200 / 199 :=
    FixedCoreAbundancy.core_mass_bound hc.pos.ne' powerful hmass
  have hb : ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p := by
    simpa only [FixedCoreIsolatedThree.sigma_power_two_times ha0 hc hc.pos.ne'] using E
  have hratio := FixedCoreAbundancy.balance_ratio hc.pos.ne' (fun q h => (hprime q h).pos) hb
  have hpow : (256 : ℚ) ≤ 2 ^ a :=
    (by norm_num : (256 : ℚ) ≤ 2 ^ 8).trans (pow_le_pow_right₀ (by norm_num) h8)
  have hseed : 1 + 1 / (2 : ℚ) ^ a ≤ 257 / 256 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 256) hpow
    linarith
  have hU0 : 0 ≤ (U : ℚ) / c := by positivity
  have hS0 : 0 ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have bound := mul_le_mul (mul_le_mul hseed hU hU0 (by norm_num)) hSbound hS0
    (by norm_num : (0 : ℚ) ≤ (257 / 256) * (200 / 199))
  rw [hratio] at bound
  norm_num at bound

end FixedCoreMixedConclusion

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) → 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro large free c odd powerful
  by_cases hU : 3 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  · by_cases hD : 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ))
    · exact large c odd powerful hU hD
    · apply Set.finite_empty.subset
      rintro a ⟨ha, S, _, _, hp, E⟩
      exact (FixedCoreMixedConclusion.sparse_core_impossible ha odd powerful hU (le_of_not_gt hD) hp E).elim
  · exact free c odd powerful hU

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6

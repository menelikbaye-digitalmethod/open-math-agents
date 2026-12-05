import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

/-!
# Residue classes of simple seed primes

For even exponents it suffices to bound the simple seed primes that are 1 modulo 12.
The remaining primes are 2 modulo 3, and their shifts use at most the available
3-adic multiplicity in the balance.

For odd exponents it suffices to bound the simple seed primes that are 1 modulo 24.
A simple prime that is 1 modulo 3 and 3 modulo 8 has an odd prime divisor of its
shift that is 2 modulo 3. Count these divisors with multiplicity in the fixed core
and in the simple components that are 2 modulo 3. The resulting uniform
allowance for the omitted primes is 1 + Ω(c) + 2 v₃(c).

Credit: @stubbi. The odd-exponent charge extends @Masselorc's observation for
cores not divisible by 3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Omega
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (sigma_power_two_times)

private theorem omega_prime_product {T : Finset ℕ} {f : ℕ → ℕ}
    (hp : ∀ p ∈ T, (f p).Prime) : Ω (∏ p ∈ T, f p) = T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    have hfp := hp p (mem_insert_self p T)
    have hT : ∀ q ∈ T, (f q).Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have hprod : (∏ q ∈ T, f q) ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hT q hq).ne_zero
    rw [prod_insert hpT, cardFactors_mul hfp.ne_zero hprod, ih hT,
      cardFactors_eq_one_iff_prime.mpr hfp, card_insert_of_notMem hpT]
    omega

private theorem omega_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (hd : m ∣ n) : Ω m ≤ Ω n := by
  obtain ⟨k, hk⟩ := hd
  have hmk := mul_ne_zero_iff.mp (hk ▸ hn)
  rw [hk, cardFactors_mul hmk.1 hmk.2]
  omega

private theorem prime_two_mod_three {x : ℕ} (hx : x % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ x ∧ p % 3 = 2 := by
  by_contra! hn
  have hzero : x ≠ 0 := by omega
  have hxmod : x ≡ 1 [MOD 3] := by
    rw [← Nat.prod_factorization_pow_eq_self hzero]
    change (∏ p ∈ x.primeFactors, p ^ x.factorization p) ≡ 1 [MOD 3]
    refine Nat.ModEq.prod_one fun p hp => ?_
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hm2 := hn p hprime hpd
    have hm0 : p % 3 ≠ 0 := by
      intro hm
      have hz := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hm).trans hpd)
      omega
    have hm1 : p ≡ 1 [MOD 3] := by change p % 3 = 1; omega
    simpa using hm1.pow (x.factorization p)
  change x % 3 = 1 at hxmod
  omega

private theorem successor_two_mod_three {p : ℕ} (hp3 : p % 3 = 1) (hp8 : p % 8 = 3) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ p + 1 := by
  have hq : ((p + 1) / 4) % 3 = 2 := by omega
  obtain ⟨r, hr, hrd, hr3⟩ := prime_two_mod_three hq
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  exact ⟨r, hr, hr2, hr3, hrd.trans (Nat.div_dvd_of_dvd (by omega : 4 ∣ p + 1))⟩

private theorem product_prime_count3 {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).factorization 3 = if 3 ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  rw [Finset.sum_congr rfl (fun p hp => by rw [(hS p hp).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S 3 (fun _ => 1)

private theorem three_pow_dvd_shift_product (S : Finset ℕ) :
    3 ^ (S.filter (fun p => p % 3 = 2)).card ∣ ∏ p ∈ S, (p+1) := by
  let D := S.filter (fun p => p % 3 = 2)
  change 3 ^ D.card ∣ ∏ p ∈ S, (p+1)
  rw [← Finset.prod_const]
  have hprod : (∏ p ∈ D, (3 : ℕ)) ∣ ∏ p ∈ D, (p+1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hmod := (mem_filter.mp hp).2
    omega
  exact hprod.trans (prod_dvd_prod_of_subset D S (fun p => p+1) (filter_subset _ _))

private theorem rhs_three_factorization {a c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime) :
    (2^(a+1)*c*(∏ p ∈ S,p)).factorization 3 = c.factorization 3 + (if 3 ∈ S then 1 else 0) := by
  have hprod0 : (∏ p ∈ S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have htwo0 : (2 : ℕ) ^ (a+1) ≠ 0 := by positivity
  have h3 : Nat.Prime 3 := by decide
  have htwo : ((2 : ℕ) ^ (a+1)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (by decide : ¬ 3 ∣ 2) (h3.dvd_of_dvd_pow h))
  rw [Nat.factorization_mul (mul_ne_zero htwo0 hc) hprod0, Finsupp.add_apply,
    Nat.factorization_mul htwo0 hc, Finsupp.add_apply, htwo, zero_add, product_prime_count3 hS]

/-- Each simple prime that is 2 modulo 3 uses one factor of 3 in the balance. -/
theorem shifts_two_mod_three_bound {a c V : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime)
    (E : (2^a+1)*V*(∏ p ∈ S, (p+1)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    (S.filter (fun p => p % 3 = 2)).card ≤ c.factorization 3 + 1 := by
  have hd := (three_pow_dvd_shift_product S).mul_left ((2^a+1)*V)
  rw [E] at hd
  have h3 : Nat.Prime 3 := by decide
  have hzero : (2^(a+1)*c*(∏ p ∈ S,p)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) hc) (prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero)
  have hval := (h3.pow_dvd_iff_le_factorization hzero).mp hd
  rw [rhs_three_factorization hc hS] at hval
  split at hval <;> omega

/-- For odd a, the seed also uses a factor of 3. -/
theorem shifts_two_mod_three {a c V : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime)
    (E : (2^a+1)*V*(∏ p ∈ S, (p+1)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    (S.filter (fun p => p % 3 = 2)).card ≤ c.factorization 3 := by
  have hSeed : 3 ∣ (2 : ℕ)^a+1 := by simpa using ha.nat_add_dvd_pow_add_pow 2 1
  have hdiv : 3 ^ ((S.filter (fun p => p % 3 = 2)).card + 1) ∣ (2^a+1)*V*(∏ p ∈ S, (p+1)) := by
    rw [pow_succ, mul_comm (3 ^ (S.filter (fun p => p % 3 = 2)).card) 3]
    exact mul_dvd_mul (hSeed.mul_right V) (three_pow_dvd_shift_product S)
  rw [E] at hdiv
  have h3 : Nat.Prime 3 := by decide
  have hzero : (2^(a+1)*c*(∏ p ∈ S,p)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) hc) (prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero)
  have hval := (h3.pow_dvd_iff_le_factorization hzero).mp hdiv
  rw [rhs_three_factorization hc hS] at hval
  split at hval <;> omega

/-- Beyond the possible prime 3 and the directly charged shifts, a prime that
is 3 modulo 8 sends a prime factor that is 2 modulo 3 into the fixed core or
one of the charged simple components. -/
theorem odd_residue_complement_bound {a c V : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime)
    (E : (2^a+1)*V*(∏ p ∈ S, (p+1)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    (S.filter (fun p => p % 8 = 3 ∨ p % 3 ≠ 1)).card ≤ 1 + Ω c + 2 * c.factorization 3 := by
  classical
  let D := S.filter (fun p => p % 3 = 2)
  let T := S.filter (fun p => p % 3 = 1 ∧ p % 8 = 3)
  have hD := shifts_two_mod_three ha hc hS E
  change D.card ≤ c.factorization 3 at hD
  have hchoose : ∀ p ∈ T, ∃ r, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ p + 1 := by
    intro p hp
    exact successor_two_mod_three (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
  choose! f hf using hchoose
  let w := ∏ p ∈ T, f p
  have hw : w ∣ ∏ p ∈ S, (p+1) :=
    (prod_dvd_prod_of_dvd (s := T) f (fun p => p+1) (fun p hp => (hf p hp).2.2.2)).trans
      (prod_dvd_prod_of_subset T S (fun p => p+1) (filter_subset _ _))
  have hR := hw.mul_left ((2^a+1)*V)
  rw [E] at hR
  have hprodSplit : (∏ p ∈ S \ D, p) * (∏ p ∈ D, p) = ∏ p ∈ S, p :=
    Finset.prod_sdiff (f := fun p => p) (filter_subset _ _)
  have hcop : w.Coprime (2^(a+1) * ∏ p ∈ S \ D, p) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
    obtain ⟨hr, hr2, hr3, _⟩ := hf p hp
    have h2 : (f p).Coprime 2 := hr.coprime_iff_not_dvd.mpr fun hd =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
    have hS' : (f p).Coprime (∏ q ∈ S \ D, q) := by
      refine hr.coprime_iff_not_dvd.mpr fun hd => ?_
      obtain ⟨q, hq, hdq⟩ := (hr.prime.dvd_finsetProd_iff _).mp hd
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (hS q (mem_sdiff.mp hq).1)).mp hdq
      exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1, hr3⟩)
    exact (h2.pow_right _).mul_right hS'
  have hwR : w ∣ (2^(a+1) * ∏ p ∈ S \ D, p) * (c * ∏ p ∈ D, p) := by
    rw [← hprodSplit] at hR
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hR
  have hdvd : w ∣ c * ∏ p ∈ D, p := hcop.dvd_of_dvd_mul_left hwR
  have hDP : ∀ p ∈ D, p.Prime := fun p hp => hS p (mem_filter.mp hp).1
  have hprodD0 : (∏ p ∈ D,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hDP p hp).ne_zero
  have hT := omega_le_of_dvd (mul_ne_zero hc hprodD0) hdvd
  rw [cardFactors_mul hc hprodD0, omega_prime_product hDP] at hT
  change Ω (∏ p ∈ T, f p) ≤ Ω c + D.card at hT
  rw [omega_prime_product (fun p hp => (hf p hp).1)] at hT
  have hsub : S.filter (fun p => p % 8 = 3 ∨ p % 3 ≠ 1) ⊆ ({3} ∪ D) ∪ T := by
    intro p hp
    have ⟨hpS, hclass⟩ := mem_filter.mp hp
    by_cases hp3 : p = 3
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr hp3))
    have hpm0 : p % 3 ≠ 0 := by
      intro h
      exact hp3 ((Nat.prime_dvd_prime_iff_eq (show Nat.Prime 3 by decide) (hS p hpS)).mp
        (Nat.dvd_of_mod_eq_zero h)).symm
    by_cases hpm2 : p % 3 = 2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpS,hpm2⟩))
    have hp1 : p % 3 = 1 := by omega
    exact mem_union_right _ (mem_filter.mpr ⟨hpS,hp1,hclass.resolve_right (by simp [hp1])⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hcard' : ({3} ∪ D : Finset ℕ).card ≤ 1 + D.card := by simpa using card_union_le ({3} : Finset ℕ) D
  omega

private theorem seed_zmod_pow {p a : ℕ} (hd : p ∣ 2 ^ a + 1) : (2 : ZMod p) ^ a = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- Every odd seed prime for an odd exponent is 1 or 3 modulo 8. -/
theorem odd_seed_residue {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : Odd a)
    (hd : p ∣ 2 ^ a + 1) : p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  apply (ZMod.exists_sq_eq_neg_two_iff hp2).mp
  have hpow := seed_zmod_pow hd
  obtain ⟨k,hk⟩ := ha
  refine ⟨(2 : ZMod p)^(k+1), ?_⟩
  have h2k : 2 * (k+1) = a+1 := by omega
  calc
    (-2 : ZMod p) = (2 : ZMod p)^(a+1) := by rw [pow_succ, hpow]; ring
    _ = (2 : ZMod p)^(k+1) * (2 : ZMod p)^(k+1) := by
      rw [← pow_add]
      congr 1
      omega

/-- Every odd seed prime for an even exponent is 1 modulo 4. -/
theorem even_seed_residue {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : Even a)
    (hd : p ∣ 2 ^ a + 1) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := ha
  have hsquare : IsSquare (-1 : ZMod p) := ⟨(2 : ZMod p)^k, by
    rw [← pow_add, ← hk]
    exact (seed_zmod_pow hd).symm⟩
  have hmod := ZMod.exists_sq_eq_neg_one_iff.mp hsquare
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two hp2
  omega


/-- A uniform bound for residue-1 seed primes modulo 12 when the exponent is even. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 12 = 1)).card ≤ K

/-- A uniform bound for residue-1 seed primes modulo 24 when the exponent is odd. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 24 = 1)).card ≤ K


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.H1 := by
  intro hEven hOdd c hc hpower
  obtain ⟨ke, he⟩ := hEven c hc hpower
  obtain ⟨ko, ho⟩ := hOdd c hc hpower
  refine ⟨max (ke + (c.factorization 3 + 1)) (ko + (1 + Ω c + 2 * c.factorization 3)), ?_⟩
  intro a S
  dsimp
  intro ha hSc hRange hp hbal
  have hE := hbal
  rw [sigma_power_two_times (by omega : 0 < a) hc] at hE
  have E : (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
      (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p) := by
    simpa only [pow_succ, Nat.add_comm, mul_assoc, mul_left_comm, mul_comm] using hE
  have hS : ∀ p ∈ S, p.Prime := fun p hpS => (hp p hpS).1
  have hp2 : ∀ p ∈ S, p ≠ 2 := by
    intro p hpS
    rintro rfl
    exact (hp 2 hpS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)
  by_cases hae : Even a
  · have he' := he a S ha hae hSc hRange hp hbal
    have hD := shifts_two_mod_three_bound hc.pos.ne' hS E
    have hs : S.filter (fun p => p ∣ 2 ^ a + 1) ⊆
        S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 12 = 1) ∪ S.filter (fun p => p % 3 = 2) := by
      intro p hp'
      obtain ⟨hpS, hd⟩ := mem_filter.mp hp'
      have hp4 := even_seed_residue (hS p hpS) (hp2 p hpS) hae hd
      by_cases h3 : p % 3 = 2
      · exact mem_union_right _ (mem_filter.mpr ⟨hpS, h3⟩)
      have hp3ne : p % 3 ≠ 0 := by
        intro h0
        have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hS p hpS)).mp
          (Nat.dvd_of_mod_eq_zero h0)
        omega
      exact mem_union_left _ (mem_filter.mpr ⟨hpS, hd, by omega⟩)
    exact ((card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add he' hD))).trans
      (le_max_left _ _)
  · have hao := Nat.not_even_iff_odd.mp hae
    have ho' := ho a S ha hao hSc hRange hp hbal
    have hD := odd_residue_complement_bound hao hc.pos.ne' hS E
    have hs : S.filter (fun p => p ∣ 2 ^ a + 1) ⊆
        S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 24 = 1) ∪
          S.filter (fun p => p % 8 = 3 ∨ p % 3 ≠ 1) := by
      intro p hp'
      obtain ⟨hpS, hd⟩ := mem_filter.mp hp'
      have hp8 := odd_seed_residue (hS p hpS) (hp2 p hpS) hao hd
      by_cases h3 : p % 8 = 3 ∨ p % 3 ≠ 1
      · exact mem_union_right _ (mem_filter.mpr ⟨hpS, h3⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hpS, hd, by omega⟩)
    exact ((card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ho' hD))).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3

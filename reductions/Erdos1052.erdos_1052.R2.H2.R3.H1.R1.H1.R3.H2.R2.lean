import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3

/-!
# Even 2-adic valuation bound and 2-step clean-factorization reduction for 1 mod 24 seeds

Reduction `R2` of `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H2` (uniform bound on simple seed
primes `p in S` with `p | 2^a + 1` and `p = 1 (mod 24)` for odd `a >= 5`).

1. General even 2-adic valuation bound (`even_v2_complement_bound`):
   For any odd `a >= 5` and balance solution, every prime `q in S` with `q = 1 (mod 3)` and
   even `v2(q + 1)` has odd part `(q + 1) / 2^v2(q + 1) = 2 (mod 3)`, so `q + 1` has an odd
   prime factor `r = 2 (mod 3)`. Charging these prime factors against `c` and the simple primes
   `= 2 (mod 3)` bounds the entire bad set
   `B = {q in S : q % 3 != 1 or Even ((q + 1).factorization 2)}` by `1 + Omega c + 2 * v3(c)`.
2. First-step and second-step clean-factorization charging (`charged_subset_bound`):
   At most `1 + 2 * Omega c + 2 * v3(c)` primes `p in S` with `p = 1 (mod 24)` can have a prime
   factor of `(p + 1) / 2` outside `S \ B`. Among unary seeds where `q = (p + 1) / 2` is prime
   and lies in `S`, the map `p |-> (p + 1) / 2` is injective into `S`, so at most
   `1 + 2 * Omega c + 2 * v3(c)` can have a prime factor of `(q + 1) / 2 = (p + 3) / 4`
   outside `S \ B`.
3. Structural split:
   - `H1`: clean 2-step unary seeds (`(p + 1) / 2` prime in `S`, and every prime factor `r` of
     `(p + 3) / 4` lies in `S` with `r = 1 (mod 3)` and odd `v2(r + 1)`).
   - `H2`: clean composite-shift seeds (`(p + 1) / 2` composite, and every prime factor `q` of
     `(p + 1) / 2` lies in `S` with `q = 1 (mod 3)` and odd `v2(q + 1)`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R2

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Omega
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (sigma_power_two_times)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3 (shifts_two_mod_three)

/-- Uniform bound for clean 2-step unary seeds: `p | 2^a + 1`, `p = 1 (mod 24)`,
`(p + 1) / 2` is a prime in `S`, and every prime factor `r` of `(p + 3) / 4` lies in `S`
with `r = 1 (mod 3)` and odd `v2(r + 1)`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 24 = 1 ∧
        ((p + 1) / 2).Prime ∧ (p + 1) / 2 ∈ S ∧
        (∀ r ∈ ((p + 3) / 4).primeFactors, r ∈ S ∧ r % 3 = 1 ∧
          ∃ k ≤ r, 2 ^ (2 * k + 1) ∣ r + 1 ∧ ¬ 2 ^ (2 * k + 2) ∣ r + 1))).card ≤ K

/-- Uniform bound for clean composite-shift seeds: `p | 2^a + 1`, `p = 1 (mod 24)`,
`(p + 1) / 2` is composite, and every prime factor `q` of `(p + 1) / 2` lies in `S`
with `q = 1 (mod 3)` and odd `v2(q + 1)`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 24 = 1 ∧
        ¬ ((p + 1) / 2).Prime ∧
        (∀ q ∈ ((p + 1) / 2).primeFactors, q ∈ S ∧ q % 3 = 1 ∧
          ∃ k ≤ q, 2 ^ (2 * k + 1) ∣ q + 1 ∧ ¬ 2 ^ (2 * k + 2) ∣ q + 1))).card ≤ K

theorem omega_prime_product {T : Finset ℕ} {f : ℕ → ℕ}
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

theorem omega_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (hd : m ∣ n) : Ω m ≤ Ω n := by
  obtain ⟨k, hk⟩ := hd
  have hmk := mul_ne_zero_iff.mp (hk ▸ hn)
  rw [hk, cardFactors_mul hmk.1 hmk.2]
  omega

theorem prime_two_mod_three {x : ℕ} (hx : x % 3 = 2) :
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

theorem two_pow_even_mod_three (t : ℕ) : (2 ^ (2 * t)) % 3 = 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h : 2 ^ (2 * (t + 1)) = 2 ^ (2 * t) * 4 := by
      rw [Nat.mul_add, pow_add]
      norm_num
    rw [h, Nat.mul_mod, ih]

/-- If `p = 1 (mod 3)` and `v2(p + 1)` is even, then `p + 1` has an odd prime divisor `= 2 (mod 3)`. -/
theorem successor_two_mod_three_of_even_v2 {p : ℕ} (hp3 : p % 3 = 1)
    (heven : Even ((p + 1).factorization 2)) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ p + 1 := by
  obtain ⟨t, ht⟩ := heven
  have he : (p + 1).factorization 2 = 2 * t := by omega
  have hpow_dvd : 2 ^ (2 * t) ∣ p + 1 := by
    rw [← he]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p + 1 ≠ 0)).mpr le_rfl
  let m := (p + 1) / 2 ^ (2 * t)
  have hmul : 2 ^ (2 * t) * m = p + 1 := Nat.mul_div_cancel' hpow_dvd
  have hm3 : m % 3 = 2 := by
    have h1 : (2 ^ (2 * t) * m) % 3 = (p + 1) % 3 := congrArg (· % 3) hmul
    rw [Nat.mul_mod, two_pow_even_mod_three t] at h1
    omega
  have hnot2 : ¬ 2 ∣ m := by
    intro h2m
    have h2next : 2 ^ (2 * t + 1) ∣ p + 1 := by
      rw [pow_succ, ← hmul]
      exact mul_dvd_mul_left (2 ^ (2 * t)) h2m
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p + 1 ≠ 0)).mp h2next
    omega
  obtain ⟨r, hr, hrm, hr3⟩ := prime_two_mod_three hm3
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact hnot2 hrm
  exact ⟨r, hr, hr2, hr3, hrm.trans ⟨2 ^ (2 * t), by rw [mul_comm, hmul]⟩⟩

/-- Odd 2-adic valuation of `r + 1` expressed as a bounded decidable predicate. -/
theorem odd_v2_iff_exists_le (r : ℕ) :
    Odd ((r + 1).factorization 2) ↔
      ∃ k ≤ r, 2 ^ (2 * k + 1) ∣ r + 1 ∧ ¬ 2 ^ (2 * k + 2) ∣ r + 1 := by
  constructor
  · intro ⟨k, hk⟩
    have h1 : 2 ^ (2 * k + 1) ∣ r + 1 := by
      rw [← hk]
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r + 1 ≠ 0)).mpr le_rfl
    have h2 : ¬ 2 ^ (2 * k + 2) ∣ r + 1 := by
      intro hd
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r + 1 ≠ 0)).mp hd
      omega
    have hle_pow : 2 ^ (2 * k + 1) ≤ r + 1 := Nat.le_of_dvd (by omega : 0 < r + 1) h1
    have hlt : 2 * k + 1 < 2 ^ (2 * k + 1) := Nat.lt_two_pow_self
    exact ⟨k, by omega, h1, h2⟩
  · rintro ⟨k, _, h1, h2⟩
    have hge := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r + 1 ≠ 0)).mp h1
    have hlt : (r + 1).factorization 2 < 2 * k + 2 := by
      by_contra hnot
      have hge2 : 2 * k + 2 ≤ (r + 1).factorization 2 := by omega
      exact h2 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r + 1 ≠ 0)).mpr hge2)
    exact ⟨k, by omega⟩

/-- General charging bound: any subset `T ⊆ S` whose elements each send an odd prime factor
of `q + 1` outside `S \ B` has cardinality at most `Ω c + B.card`. -/
theorem charged_subset_bound {a c V : ℕ} {S B T : Finset ℕ} (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime)
    (E : (2 ^ a + 1) * V * (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p))
    (hBS : B ⊆ S) (hTS : T ⊆ S)
    (hcharge : ∀ q ∈ T, ∃ r, r.Prime ∧ r ≠ 2 ∧ r ∣ q + 1 ∧ (r ∉ S ∨ r ∈ B)) :
    T.card ≤ Ω c + B.card := by
  classical
  choose! f hf using hcharge
  let w := ∏ q ∈ T, f q
  have hw : w ∣ ∏ p ∈ S, (p + 1) :=
    (prod_dvd_prod_of_dvd (s := T) f (fun q => q + 1) (fun q hq => (hf q hq).2.2.1)).trans
      (prod_dvd_prod_of_subset T S (fun p => p + 1) hTS)
  have hR := hw.mul_left ((2 ^ a + 1) * V)
  rw [E] at hR
  have hprodSplit : (∏ p ∈ S \ B, p) * (∏ p ∈ B, p) = ∏ p ∈ S, p :=
    Finset.prod_sdiff (f := fun p => p) hBS
  have hcop : w.Coprime (2 ^ (a + 1) * ∏ p ∈ S \ B, p) := by
    refine Nat.coprime_prod_left_iff.mpr fun q hq => ?_
    obtain ⟨hr, hr2, _, hnot⟩ := hf q hq
    have h2 : (f q).Coprime 2 := hr.coprime_iff_not_dvd.mpr fun hd =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
    have hS' : (f q).Coprime (∏ p ∈ S \ B, p) := by
      refine hr.coprime_iff_not_dvd.mpr fun hd => ?_
      obtain ⟨p, hp, hdp⟩ := (hr.prime.dvd_finsetProd_iff _).mp hd
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (hS p (mem_sdiff.mp hp).1)).mp hdp
      rcases hnot with hnout | hinB
      · exact hnout (mem_sdiff.mp hp).1
      · exact (mem_sdiff.mp hp).2 hinB
    exact (h2.pow_right _).mul_right hS'
  have hwR : w ∣ (2 ^ (a + 1) * ∏ p ∈ S \ B, p) * (c * ∏ p ∈ B, p) := by
    rw [← hprodSplit] at hR
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hR
  have hdvd : w ∣ c * ∏ p ∈ B, p := hcop.dvd_of_dvd_mul_left hwR
  have hBP : ∀ p ∈ B, p.Prime := fun p hp => hS p (hBS hp)
  have hprodB0 : (∏ p ∈ B, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hBP p hp).ne_zero
  have hT := omega_le_of_dvd (mul_ne_zero hc hprodB0) hdvd
  rw [cardFactors_mul hc hprodB0, omega_prime_product hBP] at hT
  change Ω (∏ q ∈ T, f q) ≤ Ω c + B.card at hT
  rw [omega_prime_product (fun q hq => (hf q hq).1)] at hT
  exact hT

/-- For odd `a`, the set of all primes `q ∈ S` with `q % 3 ≠ 1` or even `v2(q + 1)` has
cardinality at most `1 + Ω c + 2 * c.factorization 3`. -/
theorem even_v2_complement_bound {a c V : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime)
    (E : (2 ^ a + 1) * V * (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p)) :
    (S.filter (fun q => q % 3 ≠ 1 ∨ Even ((q + 1).factorization 2))).card ≤
      1 + Ω c + 2 * c.factorization 3 := by
  classical
  let D := S.filter (fun q => q % 3 = 2)
  let T := S.filter (fun q => q % 3 = 1 ∧ Even ((q + 1).factorization 2))
  have hD : D.card ≤ c.factorization 3 := shifts_two_mod_three ha hc hS E
  have hT : T.card ≤ Ω c + D.card := by
    refine charged_subset_bound hc hS E (filter_subset _ _) (filter_subset _ _) ?_
    intro q hq
    obtain ⟨_, hq3, hqeven⟩ := mem_filter.mp hq
    obtain ⟨r, hr, hr2, hr3, hrd⟩ := successor_two_mod_three_of_even_v2 hq3 hqeven
    refine ⟨r, hr, hr2, hrd, ?_⟩
    by_cases hrS : r ∈ S
    · exact Or.inr (mem_filter.mpr ⟨hrS, hr3⟩)
    · exact Or.inl hrS
  have hsub : S.filter (fun q => q % 3 ≠ 1 ∨ Even ((q + 1).factorization 2)) ⊆ ({3} ∪ D) ∪ T := by
    intro q hq
    obtain ⟨hqS, hclass⟩ := mem_filter.mp hq
    by_cases hq3 : q = 3
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr hq3))
    have hqm0 : q % 3 ≠ 0 := by
      intro h
      exact hq3 ((Nat.prime_dvd_prime_iff_eq (show Nat.Prime 3 by decide) (hS q hqS)).mp
        (Nat.dvd_of_mod_eq_zero h)).symm
    by_cases hqm2 : q % 3 = 2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hqS, hqm2⟩))
    have hq1 : q % 3 = 1 := by omega
    exact mem_union_right _ (mem_filter.mpr ⟨hqS, hq1, hclass.resolve_left (by simp [hq1])⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hcard' : ({3} ∪ D : Finset ℕ).card ≤ 1 + D.card := by
    simpa using card_union_le ({3} : Finset ℕ) D
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3.H2 := by
  classical
  intro h1 h2 c hc hpower
  obtain ⟨k1, hk1⟩ := h1 c hc hpower
  obtain ⟨k2, hk2⟩ := h2 c hc hpower
  refine ⟨k1 + k2 + 2 * (1 + 2 * Ω c + 2 * c.factorization 3), ?_⟩
  intro a S
  dsimp
  intro ha haodd hSc hRange hp hbal
  have hE := hbal
  rw [sigma_power_two_times (by omega : 0 < a) hc] at hE
  have E : (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
      (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p) := by
    simpa only [pow_succ, Nat.add_comm, mul_assoc, mul_left_comm, mul_comm] using hE
  have hS : ∀ p ∈ S, p.Prime := fun p hpS => (hp p hpS).1
  let B := S.filter (fun q => q % 3 ≠ 1 ∨ Even ((q + 1).factorization 2))
  have hB : B.card ≤ 1 + Ω c + 2 * c.factorization 3 :=
    even_v2_complement_bound haodd hc.pos.ne' hS E
  let T1 := S.filter (fun p => p % 24 = 1 ∧
    ∃ q ∈ ((p + 1) / 2).primeFactors,
      ¬ (q ∈ S ∧ q % 3 = 1 ∧ ∃ k ≤ q, 2 ^ (2 * k + 1) ∣ q + 1 ∧ ¬ 2 ^ (2 * k + 2) ∣ q + 1))
  have hT1 : T1.card ≤ Ω c + B.card := by
    refine charged_subset_bound hc.pos.ne' hS E (filter_subset _ _) (filter_subset _ _) ?_
    intro p hpT1
    obtain ⟨_, hp24, q, hqpf, hqbad⟩ := mem_filter.mp hpT1
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hqdvd : q ∣ (p + 1) / 2 := Nat.dvd_of_mem_primeFactors hqpf
    have hqne2 : q ≠ 2 := by
      rintro rfl
      have hmod := Nat.mod_eq_zero_of_dvd hqdvd
      omega
    have hqp1 : q ∣ p + 1 := hqdvd.trans ⟨2, by omega⟩
    refine ⟨q, hqP, hqne2, hqp1, ?_⟩
    by_cases hqS : q ∈ S
    · right
      refine mem_filter.mpr ⟨hqS, ?_⟩
      by_cases hq3 : q % 3 = 1
      · right
        rw [← Nat.not_odd_iff_even, odd_v2_iff_exists_le]
        intro hodd
        exact hqbad ⟨hqS, hq3, hodd⟩
      · exact Or.inl hq3
    · exact Or.inl hqS
  let U := S.filter (fun p => p % 24 = 1 ∧ ((p + 1) / 2).Prime ∧ (p + 1) / 2 ∈ S ∧
    ∃ r ∈ ((p + 3) / 4).primeFactors,
      ¬ (r ∈ S ∧ r % 3 = 1 ∧ ∃ k ≤ r, 2 ^ (2 * k + 1) ∣ r + 1 ∧ ¬ 2 ^ (2 * k + 2) ∣ r + 1))
  have hU : U.card ≤ Ω c + B.card := by
    let φ : ℕ → ℕ := fun p => (p + 1) / 2
    have hinj : Set.InjOn φ U := by
      intro p1 hp1 p2 hp2 heq
      have h1_24 := (mem_filter.mp hp1).2.1
      have h2_24 := (mem_filter.mp hp2).2.1
      dsimp [φ] at heq
      omega
    rw [← Finset.card_image_of_injOn hinj]
    have himgS : U.image φ ⊆ S := by
      intro q hq
      obtain ⟨p, hpU, rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp hpU).2.2.2.1
    refine charged_subset_bound hc.pos.ne' hS E (filter_subset _ _) himgS ?_
    intro q hq
    obtain ⟨p, hpU, rfl⟩ := mem_image.mp hq
    obtain ⟨_, hp24, _, _, r, hrpf, hrbad⟩ := mem_filter.mp hpU
    have hrP : r.Prime := Nat.prime_of_mem_primeFactors hrpf
    have hrdvd : r ∣ (p + 3) / 4 := Nat.dvd_of_mem_primeFactors hrpf
    have hrne2 : r ≠ 2 := by
      rintro rfl
      have hmod := Nat.mod_eq_zero_of_dvd hrdvd
      omega
    have hrq1 : r ∣ φ p + 1 := hrdvd.trans ⟨2, by dsimp [φ]; omega⟩
    refine ⟨r, hrP, hrne2, hrq1, ?_⟩
    by_cases hrS : r ∈ S
    · right
      refine mem_filter.mpr ⟨hrS, ?_⟩
      by_cases hr3 : r % 3 = 1
      · right
        rw [← Nat.not_odd_iff_even, odd_v2_iff_exists_le]
        intro hodd
        exact hrbad ⟨hrS, hr3, hodd⟩
      · exact Or.inl hr3
    · exact Or.inl hrS
  let A1 := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 24 = 1 ∧
    ((p + 1) / 2).Prime ∧ (p + 1) / 2 ∈ S ∧
    (∀ r ∈ ((p + 3) / 4).primeFactors, r ∈ S ∧ r % 3 = 1 ∧
      ∃ k ≤ r, 2 ^ (2 * k + 1) ∣ r + 1 ∧ ¬ 2 ^ (2 * k + 2) ∣ r + 1))
  let A2 := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 24 = 1 ∧
    ¬ ((p + 1) / 2).Prime ∧
    (∀ q ∈ ((p + 1) / 2).primeFactors, q ∈ S ∧ q % 3 = 1 ∧
      ∃ k ≤ q, 2 ^ (2 * k + 1) ∣ q + 1 ∧ ¬ 2 ^ (2 * k + 2) ∣ q + 1))
  have hA1 : A1.card ≤ k1 := hk1 a S ha haodd hSc hRange hp hbal
  have hA2 : A2.card ≤ k2 := hk2 a S ha haodd hSc hRange hp hbal
  have hsub : S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 24 = 1) ⊆ (A1 ∪ A2) ∪ (T1 ∪ U) := by
    intro p hp0
    obtain ⟨hpS, hdvd, hp24⟩ := mem_filter.mp hp0
    by_cases hpT1 : p ∈ T1
    · exact mem_union_right _ (mem_union_left _ hpT1)
    have hclean1 : ∀ q ∈ ((p + 1) / 2).primeFactors, q ∈ S ∧ q % 3 = 1 ∧
        ∃ k ≤ q, 2 ^ (2 * k + 1) ∣ q + 1 ∧ ¬ 2 ^ (2 * k + 2) ∣ q + 1 := by
      intro q hqpf
      by_contra hbad
      exact hpT1 (mem_filter.mpr ⟨hpS, hp24, q, hqpf, hbad⟩)
    by_cases hhalfP : ((p + 1) / 2).Prime
    · have hhalf_mem : (p + 1) / 2 ∈ ((p + 1) / 2).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hhalfP, dvd_rfl, hhalfP.ne_zero⟩
      have hhalfS : (p + 1) / 2 ∈ S := (hclean1 _ hhalf_mem).1
      by_cases hpU : p ∈ U
      · exact mem_union_right _ (mem_union_right _ hpU)
      have hclean2 : ∀ r ∈ ((p + 3) / 4).primeFactors, r ∈ S ∧ r % 3 = 1 ∧
          ∃ k ≤ r, 2 ^ (2 * k + 1) ∣ r + 1 ∧ ¬ 2 ^ (2 * k + 2) ∣ r + 1 := by
        intro r hrpf
        by_contra hbad
        exact hpU (mem_filter.mpr ⟨hpS, hp24, hhalfP, hhalfS, r, hrpf, hbad⟩)
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hpS, hdvd, hp24, hhalfP, hhalfS, hclean2⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpS, hdvd, hp24, hhalfP, hclean1⟩))
  have hc0 := card_le_card hsub
  have hu1 := card_union_le (A1 ∪ A2) (T1 ∪ U)
  have hu2 := card_union_le A1 A2
  have hu3 := card_union_le T1 U
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R2

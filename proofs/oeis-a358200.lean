import OMAStatements.S_oeis_a358200
import Mathlib

namespace OeisA358200Proof

open Finset Real Nat ArithmeticFunction Filter
open scoped ArithmeticFunction.Moebius

/-! The Selberg sieve estimates adapt the merged proof oeis-a187011.
The primes dividing the fixed modulus `2 * h` are omitted from the sieve,
so the resulting constants apply uniformly to every shift supported on those primes. -/

private def sievePrimeSet (h z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter fun p => p.Prime ∧ ¬ p ∣ 2 * h

private def sieveProd (h z : ℕ) : ℕ :=
  ∏ p ∈ sievePrimeSet h z, p

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : Squarefree (∏ q ∈ s, q) := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Nat.squarefree_mul_iff]
    refine ⟨?_, hp.squarefree, hs⟩
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hqp : q.Prime := hS q (Finset.mem_insert_of_mem hq)
    exact (Nat.coprime_primes hp hqp).mpr (fun heq => hps (heq ▸ hq))

private lemma sieveProd_squarefree (h z : ℕ) : Squarefree (sieveProd h z) :=
  squarefree_prod_primes _ fun _ hp => (Finset.mem_filter.mp hp).2.1

private lemma prime_dvd_sieveProd_iff {h z p : ℕ} (hp : p.Prime) :
    p ∣ sieveProd h z ↔ p ∈ sievePrimeSet h z := by
  rw [sieveProd, Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hdvd⟩
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hdvd
    rwa [this]
  · intro hpS
    exact ⟨p, hpS, dvd_rfl⟩

private lemma prime_ge_three_of_mem_sievePrimeSet {h z p : ℕ} (hp : p ∈ sievePrimeSet h z) :
    3 ≤ p := by
  have h1 := (Finset.mem_filter.mp hp).2
  have h2 : p ≠ 2 := by
    intro heq; subst heq
    exact h1.2 (dvd_mul_right 2 h)
  have h3 := h1.1.two_le
  omega

private noncomputable def twinNu (h : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors fun p =>
    if p.Prime ∧ ¬ p ∣ 2 * h then (2 : ℝ) / (p : ℝ) else 0

private lemma twinNu_apply_prime {h p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ 2 * h) :
    twinNu h p = (2 : ℝ) / (p : ℝ) := by
  rw [twinNu, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
    Finset.prod_singleton, if_pos ⟨hp, hnd⟩]

private noncomputable def twinSieve (h b X z : ℕ) : BoundingSieve where
  support := (Finset.Icc 1 X).image fun m => m * (m + b)
  prodPrimes := sieveProd h z
  prodPrimes_squarefree := sieveProd_squarefree h z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (X : ℝ)
  nu := twinNu h
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro p hp hdvd
    have hmem := (prime_dvd_sieveProd_iff hp).mp hdvd
    have hnd := (Finset.mem_filter.mp hmem).2.2
    rw [twinNu_apply_prime hp hnd]
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    positivity
  nu_lt_one_of_prime := by
    intro p hp hdvd
    have hmem := (prime_dvd_sieveProd_iff hp).mp hdvd
    have hnd := (Finset.mem_filter.mp hmem).2.2
    have hp3 : 3 ≤ p := prime_ge_three_of_mem_sievePrimeSet hmem
    rw [twinNu_apply_prime hp hnd, div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast (by omega : 2 < p)

private lemma twin_inj (b : ℕ) : Function.Injective (fun m : ℕ => m * (m + b)) :=
  (show StrictMono (fun m : ℕ => m * (m + b)) by
    intro m n hmn
    dsimp
    nlinarith).injective

private lemma twinSieve_multSum (h b X z d : ℕ) :
    (twinSieve h b X z).multSum d =
      (((Finset.Icc 1 X).filter fun m => d ∣ m * (m + b)).card : ℝ) := by
  simp only [BoundingSieve.multSum, twinSieve, Finset.sum_boole, Finset.filter_image]
  congr 1
  rw [Finset.card_image_of_injective _ (twin_inj b)]

private lemma card_quad_roots_prime {b p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ b) :
    ((Finset.range p).filter fun m => p ∣ m * (m + b)).card = 2 := by
  set r := (p - (b) % p) % p
  have hmod_ne : (b) % p ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : (b) % p < p := Nat.mod_lt _ hp.pos
  have hr_eq : r = p - (b) % p := Nat.mod_eq_of_lt (by omega)
  have hr_pos : 0 < r := by omega
  have hr_lt : r < p := by omega
  have hset : ((Finset.range p).filter fun m => p ∣ m * (m + b)) = {0, r} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hdvd⟩
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · left
        exact Nat.eq_zero_of_dvd_of_lt h1 hm
      · right
        have hmod0 : (m + b) % p = 0 := Nat.mod_eq_zero_of_dvd h2
        have hadd : (m + (b) % p) % p = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hmod0]
        have hsum : m + (b) % p < 2 * p := by omega
        have hpos : 0 < m + (b) % p := by omega
        have heq : m + (b) % p = p := by
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hadd
          have : q = 1 := by nlinarith
          nlinarith
        omega
    · rintro (rfl | rfl)
      · exact ⟨hp.pos, by simp⟩
      · refine ⟨hr_lt, ?_⟩
        apply dvd_mul_of_dvd_right
        rw [Nat.dvd_iff_mod_eq_zero, hr_eq, Nat.add_mod]
        have : p - (b) % p + (b) % p = p := by omega
        rw [Nat.mod_eq_of_lt (by omega : p - (b) % p < p), this, Nat.mod_self]
  rw [hset, Finset.card_pair (Nat.ne_of_lt hr_pos)]

private lemma dvd_quad_of_modEq {c d a b : ℕ} (hab : a % d = b % d) (hb : d ∣ b * (b + c)) :
    d ∣ a * (a + c) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, hab, Nat.add_mod, hab, ← Nat.add_mod, ← Nat.mul_mod]
  exact Nat.mod_eq_zero_of_dvd hb

private lemma card_quad_roots_sqfree (b : ℕ) :
    ∀ d : ℕ, Squarefree d → (∀ p ∈ d.primeFactors, ¬ p ∣ b) →
      ((Finset.range d).filter fun m => d ∣ m * (m + b)).card = 2 ^ d.primeFactors.card := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hsq hnd
    have hd0 : d ≠ 0 := hsq.ne_zero
    by_cases hd1 : d = 1
    · subst hd1; simp
    · have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      obtain ⟨p, hp_mem⟩ := hne
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
      obtain ⟨d', rfl⟩ := hpd
      have hcop : p.Coprime d' ∧ Squarefree p ∧ Squarefree d' :=
        Nat.squarefree_mul_iff.mp hsq
      have hd'lt : d' < p * d' := by
        have hd'pos : 0 < d' := Nat.pos_of_ne_zero hcop.2.2.ne_zero
        have := hp.two_le
        nlinarith
      have hnd_p : ¬ p ∣ b := hnd p hp_mem
      have hnd_d' : ∀ q ∈ d'.primeFactors, ¬ q ∣ b := fun q hq => by
        apply hnd q
        rw [Nat.primeFactors_mul hp.ne_zero hcop.2.2.ne_zero]
        exact Finset.mem_union_right _ hq
      have ih_d' := ih d' hd'lt hcop.2.2 hnd_d'
      have hcard_pf : (p * d').primeFactors.card = d'.primeFactors.card + 1 := by
        rw [Nat.primeFactors_mul hp.ne_zero hcop.2.2.ne_zero, hp.primeFactors,
          Finset.card_union_of_disjoint]
        · simp [add_comm]
        · rw [Finset.disjoint_singleton_left]
          intro hmem
          have hpd' : p ∣ d' := Nat.dvd_of_mem_primeFactors hmem
          have := hcop.1.gcd_eq_one
          have h1 : p ∣ Nat.gcd p d' := Nat.dvd_gcd dvd_rfl hpd'
          rw [this] at h1
          exact hp.not_dvd_one h1
      have h2 := card_quad_roots_prime hp hnd_p
      have hprod_card : 2 ^ (p * d').primeFactors.card =
          (((Finset.range p).filter fun m => p ∣ m * (m + b)) ×ˢ
           ((Finset.range d').filter fun m => d' ∣ m * (m + b))).card := by
        rw [Finset.card_product, h2, ih_d', hcard_pf, pow_succ, mul_comm]
      rw [hprod_card]
      -- Bijection between roots mod (p * d') and roots mod p × roots mod d' via CRT
      refine Finset.card_bij (fun m _ => (m % p, m % d')) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hm ⊢
        refine ⟨⟨Nat.mod_lt m hp.pos, ?_⟩, ⟨Nat.mod_lt m (Nat.pos_of_ne_zero hcop.2.2.ne_zero), ?_⟩⟩
        · exact dvd_quad_of_modEq (Nat.mod_mod m p) ((dvd_mul_right p d').trans hm.2)
        · exact dvd_quad_of_modEq (Nat.mod_mod m d') ((dvd_mul_left d' p).trans hm.2)
      · intro m1 hm1 m2 hm2 heq
        simp only [Prod.mk.injEq] at heq
        simp only [Finset.mem_filter, Finset.mem_range] at hm1 hm2
        have hc1 : m1 ≡ m2 [MOD p] := heq.1
        have hc2 : m1 ≡ m2 [MOD d'] := heq.2
        have hc : m1 ≡ m2 [MOD p * d'] := (Nat.modEq_and_modEq_iff_modEq_mul hcop.1).mp ⟨hc1, hc2⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt hm1.1, Nat.mod_eq_of_lt hm2.1] at hc
        exact hc
      · rintro ⟨a, e⟩ hab
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hab
        let crt := Nat.chineseRemainder hcop.1 a e
        let m := crt.val % (p * d')
        have hm_lt : m < p * d' := Nat.mod_lt _ (mul_pos hp.pos (Nat.pos_of_ne_zero hcop.2.2.ne_zero))
        have hmp : m % p = a := by
          have h1 : m ≡ crt.val [MOD p] := Nat.ModEq.of_dvd (dvd_mul_right p d') (Nat.mod_modEq crt.val (p * d'))
          have h2 : m ≡ a [MOD p] := h1.trans crt.property.1
          rw [Nat.ModEq, Nat.mod_eq_of_lt hab.1.1] at h2
          exact h2
        have hmd' : m % d' = e := by
          have h1 : m ≡ crt.val [MOD d'] := Nat.ModEq.of_dvd (dvd_mul_left d' p) (Nat.mod_modEq crt.val (p * d'))
          have h2 : m ≡ e [MOD d'] := h1.trans crt.property.2
          rw [Nat.ModEq, Nat.mod_eq_of_lt hab.2.1] at h2
          exact h2
        refine ⟨m, ?_, Prod.ext hmp hmd'⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨hm_lt, hcop.1.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
        · exact dvd_quad_of_modEq (hmp.trans (Nat.mod_eq_of_lt hab.1.1).symm) hab.1.2
        · exact dvd_quad_of_modEq (hmd'.trans (Nat.mod_eq_of_lt hab.2.1).symm) hab.2.2

private lemma card_quad_block (b d a : ℕ) (hd : 0 < d) :
    ((Finset.Icc (a + 1) (a + d)).filter fun m => d ∣ m * (m + b)).card =
      ((Finset.range d).filter fun m => d ∣ m * (m + b)).card := by
  refine Finset.card_bij (fun m _ => m % d) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
    exact ⟨Nat.mod_lt m hd, dvd_quad_of_modEq (Nat.mod_mod m d) hm.2⟩
  · intro m1 hm1 m2 hm2 heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm1 hm2
    have hdiff : (m1 : ℤ) % (d : ℤ) = (m2 : ℤ) % (d : ℤ) := by exact_mod_cast heq
    have hlt1 : (a : ℤ) + 1 ≤ (m1 : ℤ) ∧ (m1 : ℤ) ≤ (a : ℤ) + (d : ℤ) := by omega
    have hlt2 : (a : ℤ) + 1 ≤ (m2 : ℤ) ∧ (m2 : ℤ) ≤ (a : ℤ) + (d : ℤ) := by omega
    have hdvd : (d : ℤ) ∣ ((m1 : ℤ) - (m2 : ℤ)) := Int.dvd_iff_emod_eq_zero.mpr (by
      rw [Int.sub_emod, hdiff, sub_self, Int.zero_emod])
    obtain ⟨t, ht⟩ := hdvd
    have ht0 : t = 0 := by nlinarith
    rw [ht0, mul_zero] at ht
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    -- Unique m in [a+1, a+d] with m % d = r
    let q := (a + d - r) / d
    let m := q * d + r
    have hbounds : a + 1 ≤ m ∧ m ≤ a + d := by
      have h1 : q * d + (a + d - r) % d = a + d - r := by
        rw [mul_comm]; exact Nat.div_add_mod _ _
      have h2 : (a + d - r) % d < d := Nat.mod_lt _ hd
      omega
    have hmod : m % d = r := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
    refine ⟨m, ?_, hmod⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨hbounds, dvd_quad_of_modEq (hmod.trans (Nat.mod_eq_of_lt hr.1).symm) hr.2⟩

private lemma card_quad_mul (b d q : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 (q * d)).filter fun m => d ∣ m * (m + b)).card =
      q * ((Finset.range d).filter fun m => d ∣ m * (m + b)).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Icc 1 ((q + 1) * d) = Finset.Icc 1 (q * d) ∪ Finset.Icc (q * d + 1) (q * d + d) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Nat.add_mul, one_mul]; omega
    have hdisj : Disjoint (Finset.Icc 1 (q * d)) (Finset.Icc (q * d + 1) (q * d + d)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2; omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ih, card_quad_block b d (q * d) hd, Nat.add_mul, one_mul]

private lemma twinSieve_nu_eq {h b X z d : ℕ} (hd : d ∣ sieveProd h z) :
    (twinSieve h b X z).nu d = ((2 : ℝ) ^ d.primeFactors.card) / (d : ℝ) := by
  have hsq := (sieveProd_squarefree h z).squarefree_of_dvd hd
  have hd0 : d ≠ 0 := hsq.ne_zero
  rw [← BoundingSieve.prod_primeFactors_nu (s := twinSieve h b X z) hd]
  have hprod : ∏ p ∈ d.primeFactors, (twinSieve h b X z).nu p =
      ∏ p ∈ d.primeFactors, ((2 : ℝ) / (p : ℝ)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hd
    have hmem := (prime_dvd_sieveProd_iff hpp).mp hpd
    exact twinNu_apply_prime hpp (Finset.mem_filter.mp hmem).2.2
  rw [hprod, Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hsq]

private lemma twinSieve_abs_rem_le (h b X z d : ℕ)
    (hb : ∀ p : ℕ, p.Prime → p ∣ b → p ∣ 2 * h) (hd : d ∣ sieveProd h z) :
    |(twinSieve h b X z).rem d| ≤ (2 : ℝ) ^ d.primeFactors.card := by
  have hsq := (sieveProd_squarefree h z).squarefree_of_dvd hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  have hnd : ∀ p ∈ d.primeFactors, ¬ p ∣ b := fun p hp hpb => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hmem := (prime_dvd_sieveProd_iff hpp).mp ((Nat.dvd_of_mem_primeFactors hp).trans hd)
    exact (Finset.mem_filter.mp hmem).2.2 (hb p hpp hpb)
  have hroots := card_quad_roots_sqfree b d hsq hnd
  set q := X / d
  have hq1 : q * d ≤ X := Nat.div_mul_le_self X d
  have hq2 : X ≤ (q + 1) * d := by
    have h := Nat.lt_div_mul_add (a := X) hd_pos
    dsimp only [q]
    rw [Nat.add_mul, one_mul]
    omega
  have hlo : q * 2 ^ d.primeFactors.card ≤
      ((Finset.Icc 1 X).filter fun m => d ∣ m * (m + b)).card := by
    rw [← hroots, ← card_quad_mul b d q hd_pos]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hq1))
  have hhi : ((Finset.Icc 1 X).filter fun m => d ∣ m * (m + b)).card ≤
      (q + 1) * 2 ^ d.primeFactors.card := by
    rw [← hroots, ← card_quad_mul b d (q + 1) hd_pos]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hq2))
  rw [BoundingSieve.rem, twinSieve_multSum, twinSieve_nu_eq hd]
  dsimp only [twinSieve]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hloR : (q : ℝ) * (2 : ℝ) ^ d.primeFactors.card ≤
      (((Finset.Icc 1 X).filter fun m => d ∣ m * (m + b)).card : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (((Finset.Icc 1 X).filter fun m => d ∣ m * (m + b)).card : ℝ) ≤
      ((q : ℝ) + 1) * (2 : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast hhi
  have hmlo : (q : ℝ) * (2 : ℝ) ^ d.primeFactors.card ≤
      ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (X : ℝ) := by
    have h1 : (q : ℝ) * (d : ℝ) ≤ (X : ℝ) := by exact_mod_cast hq1
    rw [div_mul_eq_mul_div, le_div_iff₀ hdR]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d.primeFactors.card]
  have hmhi : ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (X : ℝ) ≤
      ((q : ℝ) + 1) * (2 : ℝ) ^ d.primeFactors.card := by
    have h2 : (X : ℝ) ≤ ((q : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hq2
    rw [div_mul_eq_mul_div, div_le_iff₀ hdR]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d.primeFactors.card]
  rw [abs_le]
  constructor <;> linarith

/-! ### Part 3: Optimal Selberg weights, main term `1/S`, error term `≤ z^4` -/

private noncomputable def selbergDenom (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l

private lemma selbergDenom_pos (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    0 < selbergDenom s z := by
  have h1 : 1 ∈ s.prodPrimes.divisors.filter (· ≤ z) := by
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd _, s.prodPrimes_ne_zero⟩, hz⟩
  have hterm : 0 < s.selbergTerms 1 := s.selbergTerms_pos (one_dvd _)
  have hle := Finset.single_le_sum (f := fun l => s.selbergTerms l)
    (fun l hl => le_of_lt (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1))) h1
  dsimp only [selbergDenom]
  linarith

private noncomputable def optWeights (s : BoundingSieve) (z : ℕ) (d : ℕ) : ℝ :=
  if d ≤ z ∧ d ∣ s.prodPrimes then
    ((μ d : ℝ) / (selbergDenom s z * s.nu d)) *
      ∑ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ d ∣ r), s.selbergTerms r
  else 0

private lemma optWeights_one (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    optWeights s z 1 = 1 := by
  have hS : selbergDenom s z ≠ 0 := (selbergDenom_pos s z hz).ne'
  simp only [optWeights, hz, one_dvd, and_self, ↓reduceIte, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, s.nu_mult.map_one, mul_one, one_div, and_true]
  exact inv_mul_cancel₀ hS

private lemma moebius_sum_between_sqfree {l r : ℕ} (hlr : l ∣ r) (hsq : Squarefree r) :
    ∑ d ∈ r.divisors.filter (fun d => l ∣ d), (μ d : ℝ) =
      if r = l then (μ l : ℝ) else 0 := by
  obtain ⟨k, rfl⟩ := hlr
  have hr0 : l * k ≠ 0 := hsq.ne_zero
  have hl0 : l ≠ 0 := left_ne_zero_of_mul hr0
  have hk0 : k ≠ 0 := right_ne_zero_of_mul hr0
  have hbij : ∑ d ∈ (l * k).divisors.filter (fun d => l ∣ d), (μ d : ℝ) =
      ∑ t ∈ k.divisors, (μ (l * t) : ℝ) := by
    refine Finset.sum_bij (fun d _ => d / l) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      refine ⟨?_, hk0⟩
      obtain ⟨t, rfl⟩ := hd.2
      rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hl0)]
      exact (mul_dvd_mul_iff_left hl0).mp hd.1.1
    · intro d1 hd1 d2 hd2 heq
      simp only [Finset.mem_filter] at hd1 hd2
      rw [← Nat.mul_div_cancel' hd1.2, ← Nat.mul_div_cancel' hd2.2, heq]
    · intro t ht
      simp only [Nat.mem_divisors] at ht
      refine ⟨l * t, ?_, Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hl0)⟩
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨mul_dvd_mul_left l ht.1, hr0⟩, dvd_mul_right l t⟩
    · intro d hd
      simp only [Finset.mem_filter] at hd
      rw [Nat.mul_div_cancel' hd.2]
  rw [hbij]
  have hcop : l.Coprime k := (Nat.squarefree_mul_iff.mp hsq).1
  have hmul : ∀ t ∈ k.divisors, (μ (l * t) : ℝ) = (μ l : ℝ) * (μ t : ℝ) := by
    intro t ht
    have ht_cop : l.Coprime t := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors ht)
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime ht_cop
  rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]
  have hmz : ∑ t ∈ k.divisors, (μ t : ℤ) = if k = 1 then 1 else 0 := by
    have := congrArg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at this
    exact this
  have hmzR : ∑ t ∈ k.divisors, (μ t : ℝ) = if k = 1 then 1 else 0 := by
    have : ((∑ t ∈ k.divisors, (μ t : ℤ) : ℤ) : ℝ) = ((if k = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) :=
      congrArg Int.cast hmz
    simpa only [Int.cast_sum, apply_ite Int.cast, Int.cast_one, Int.cast_zero] using this
  rw [hmzR]
  by_cases hk1 : k = 1
  · subst hk1; simp
  · have hne : l * k ≠ l := by
      intro heq
      have : l * k = l * 1 := by simpa using heq
      exact hk1 (mul_left_cancel₀ hl0 this)
    simp [hk1, hne]

private lemma mainSum_optWeights (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optWeights s z)) = (selbergDenom s z)⁻¹ := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hS_pos : 0 < selbergDenom s z := selbergDenom_pos s z hz
  have hS_ne : selbergDenom s z ≠ 0 := hS_pos.ne'
  have hinner : ∀ l ∈ s.prodPrimes.divisors,
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * optWeights s z d else 0) =
        if l ≤ z then (μ l : ℝ) * s.selbergTerms l / selbergDenom s z else 0 := by
    intro l hl
    have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
    have hstep1 : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * optWeights s z d else 0) =
        (selbergDenom s z)⁻¹ *
          ∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ z ∧ l ∣ d),
            ∑ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ d ∣ r),
              (μ d : ℝ) * s.selbergTerms r := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
      have hdnu : s.nu d ≠ 0 := s.nu_ne_zero hdP
      by_cases hld : l ∣ d
      · by_cases hdz : d ≤ z
        · simp only [hld, hdz, hdP, and_self, ↓reduceIte, optWeights]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          field_simp [hdnu, hS_ne]
        · simp [optWeights, hld, hdz]
      · simp [hld]
    rw [hstep1]
    -- Swap sums over d and r
    have hswap :
        (∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ z ∧ l ∣ d),
          ∑ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ d ∣ r),
            (μ d : ℝ) * s.selbergTerms r) =
        ∑ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ l ∣ r),
          s.selbergTerms r * ∑ d ∈ r.divisors.filter (fun d => l ∣ d), (μ d : ℝ) := by
      calc
        _ = ∑ d ∈ s.prodPrimes.divisors,
              ∑ r ∈ s.prodPrimes.divisors,
                if (d ≤ z ∧ l ∣ d) ∧ (r ≤ z ∧ d ∣ r) then (μ d : ℝ) * s.selbergTerms r else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun d _ => ?_
              by_cases hd : d ≤ z ∧ l ∣ d
              · rw [if_pos hd, Finset.sum_filter]
                refine Finset.sum_congr rfl fun r _ => by simp [hd]
              · rw [if_neg hd]
                symm
                exact Finset.sum_eq_zero fun r _ => by simp [hd]
        _ = ∑ r ∈ s.prodPrimes.divisors,
              ∑ d ∈ s.prodPrimes.divisors,
                if (d ≤ z ∧ l ∣ d) ∧ (r ≤ z ∧ d ∣ r) then (μ d : ℝ) * s.selbergTerms r else 0 :=
              Finset.sum_comm
        _ = ∑ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ l ∣ r),
              s.selbergTerms r * ∑ d ∈ r.divisors.filter (fun d => l ∣ d), (μ d : ℝ) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun r hr => ?_
              have hrP : r ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hr
              by_cases hrl : r ≤ z ∧ l ∣ r
              · rw [if_pos hrl, Finset.mul_sum, ← Finset.sum_filter]
                have hset : s.prodPrimes.divisors.filter (fun d => (d ≤ z ∧ l ∣ d) ∧ (r ≤ z ∧ d ∣ r)) =
                    r.divisors.filter (fun d => l ∣ d) := by
                  ext d
                  simp only [Finset.mem_filter, Nat.mem_divisors]
                  constructor
                  · rintro ⟨⟨_, _⟩, ⟨_, hld⟩, _, hdr⟩
                    exact ⟨⟨hdr, ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hrP⟩, hld⟩
                  · rintro ⟨⟨hdr, hr0⟩, hld⟩
                    exact ⟨⟨hdr.trans hrP, s.prodPrimes_ne_zero⟩,
                      ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hdr).trans hrl.1, hld⟩, hrl.1, hdr⟩
                rw [hset]
                refine Finset.sum_congr rfl fun d _ => mul_comm _ _
              · rw [if_neg hrl]
                refine Finset.sum_eq_zero fun d _ => ?_
                rw [if_neg fun h => hrl ⟨h.2.1, h.1.2.trans h.2.2⟩]
    rw [hswap]
    have hsimp : ∀ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ l ∣ r),
        s.selbergTerms r * ∑ d ∈ r.divisors.filter (fun d => l ∣ d), (μ d : ℝ) =
          if r = l then s.selbergTerms l * (μ l : ℝ) else 0 := by
      intro r hr
      simp only [Finset.mem_filter, Nat.mem_divisors] at hr
      rw [moebius_sum_between_sqfree hr.2.2 (s.squarefree_of_dvd_prodPrimes hr.1.1)]
      split_ifs with heq
      · subst heq; rfl
      · ring
    rw [Finset.sum_congr rfl hsimp, Finset.sum_ite_eq']
    by_cases hlz : l ≤ z
    · have hmem : l ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ l ∣ r) := by
        simp only [Finset.mem_filter]
        exact ⟨hl, hlz, dvd_rfl⟩
      rw [if_pos hmem, if_pos hlz]
      ring
    · have hnot : l ∉ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ l ∣ r) := by
        simp [hlz]
      rw [if_neg hnot, if_neg hlz, mul_zero]
  have hmain :
      (∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * optWeights s z d else 0) ^ 2) =
      ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l / (selbergDenom s z) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hinner l hl]
    split_ifs with hlz
    · have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
      have hsq := s.squarefree_of_dvd_prodPrimes hlP
      have hμ2 : ((μ l : ℝ)) ^ 2 = 1 := by
        have h1 : (μ l) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        exact_mod_cast h1
      have hgne : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
      rw [div_pow, mul_pow, hμ2, one_mul]
      field_simp [hgne, hS_ne]
    · ring
  rw [hmain, ← Finset.sum_div, show (∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l) =
      selbergDenom s z from rfl]
  field_simp [hS_ne]

private lemma abs_optWeights_le_one_clean (s : BoundingSieve) (z d : ℕ) (hz : 1 ≤ z) :
    |optWeights s z d| ≤ 1 := by
  by_cases hd : d ≤ z ∧ d ∣ s.prodPrimes
  · rcases hd with ⟨hdz, hdP⟩
    have hS_pos : 0 < selbergDenom s z := selbergDenom_pos s z hz
    have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
    have hsq := s.squarefree_of_dvd_prodPrimes hdP
    have hd0 : d ≠ 0 := hsq.ne_zero
    simp only [optWeights, hdz, hdP, and_self, ↓reduceIte]
    have hμ_abs : |(μ d : ℝ)| = 1 := by
      have : |μ d| = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
      exact_mod_cast this
    have hsum_nn : 0 ≤ ∑ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ d ∣ r), s.selbergTerms r :=
      Finset.sum_nonneg fun r hr =>
        le_of_lt (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1))
    rw [abs_mul, abs_div, hμ_abs, abs_of_pos (mul_pos hS_pos hnu_pos), abs_of_nonneg hsum_nn]
    rw [div_mul_eq_mul_div, one_mul, div_le_one (mul_pos hS_pos hnu_pos)]
    have hfact :
        (∑ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ d ∣ r), s.selbergTerms r) =
          s.selbergTerms d *
            ∑ t ∈ s.prodPrimes.divisors.filter (fun t => d * t ≤ z ∧ d.Coprime t),
              s.selbergTerms t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => r / d) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Nat.mem_divisors] at hr ⊢
        obtain ⟨t, rfl⟩ := hr.2.2
        rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hd0)]
        have hcop : d.Coprime t := (Nat.squarefree_mul_iff.mp (s.squarefree_of_dvd_prodPrimes hr.1.1)).1
        exact ⟨⟨(dvd_mul_left t d).trans hr.1.1, s.prodPrimes_ne_zero⟩, hr.2.1, hcop⟩
      · intro r1 hr1 r2 hr2 heq
        simp only [Finset.mem_filter] at hr1 hr2
        rw [← Nat.mul_div_cancel' hr1.2.2, ← Nat.mul_div_cancel' hr2.2.2, heq]
      · intro t ht
        simp only [Finset.mem_filter, Nat.mem_divisors] at ht
        refine ⟨d * t, ?_, Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hd0)⟩
        simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨ht.2.2.mul_dvd_of_dvd_of_dvd hdP ht.1.1, s.prodPrimes_ne_zero⟩, ht.2.1, dvd_mul_right d t⟩
      · intro r hr
        simp only [Finset.mem_filter, Nat.mem_divisors] at hr
        obtain ⟨t, rfl⟩ := hr.2.2
        have hcop : d.Coprime t := (Nat.squarefree_mul_iff.mp (s.squarefree_of_dvd_prodPrimes hr.1.1)).1
        rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hd0),
          s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop]
    rw [hfact, ← div_le_iff₀ hnu_pos, mul_div_right_comm, div_eq_mul_inv]
    rw [← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
    rw [← Finset.sum_filter, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    set E := s.prodPrimes.divisors.filter (fun e => e ∣ d)
    set T := s.prodPrimes.divisors.filter (fun t => d * t ≤ z ∧ d.Coprime t)
    have hmul_eq :
        ∑ p ∈ E ×ˢ T, s.selbergTerms p.1 * s.selbergTerms p.2 =
          ∑ p ∈ E ×ˢ T, s.selbergTerms (p.1 * p.2) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_product, E, T, Finset.mem_filter] at hp
      exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime
        (hp.2.2.2.coprime_dvd_left hp.1.2)).symm
    rw [hmul_eq]
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((E ×ˢ T : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, E, T, Finset.mem_filter] at hp1 hp2
      have hc1 : p1.1.Coprime p2.2 := hp2.2.2.2.coprime_dvd_left hp1.1.2
      have hc2 : p2.1.Coprime p1.2 := hp1.2.2.2.coprime_dvd_left hp2.1.2
      have h1 : p1.1 ∣ p2.1 := hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p1.1 p1.2)
      have h2 : p2.1 ∣ p1.1 := hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p2.1 p2.2)
      have hf : p1.1 = p2.1 := Nat.dvd_antisymm h1 h2
      have hp10 : p1.1 ≠ 0 := ne_zero_of_dvd_ne_zero hd0 hp1.1.2
      have hs : p1.2 = p2.2 := mul_left_cancel₀ hp10 (hf ▸ heq)
      exact Prod.ext hf hs
    rw [← Finset.sum_image (f := s.selbergTerms) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r hr _ =>
      le_of_lt (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1)))
    intro r hr
    simp only [Finset.mem_image, Finset.mem_product, E, T, Finset.mem_filter, Nat.mem_divisors] at hr ⊢
    rcases hr with ⟨⟨e, t⟩, ⟨⟨⟨heP, _⟩, hed⟩, ⟨⟨htP, _⟩, hdtz, hcop⟩⟩, rfl⟩
    refine ⟨⟨(hcop.coprime_dvd_left hed).mul_dvd_of_dvd_of_dvd heP htP, s.prodPrimes_ne_zero⟩, ?_⟩
    exact le_trans (Nat.mul_le_mul_right t (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hed)) hdtz
  · simp [optWeights, hd]

private lemma two_pow_primeFactors_le (d : ℕ) (hd : 0 < d) :
    2 ^ d.primeFactors.card ≤ d := by
  have h1 : 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by simp
  rw [h1]
  calc
    ∏ _p ∈ d.primeFactors, 2 ≤ ∏ p ∈ d.primeFactors, p :=
      Finset.prod_le_prod (fun _ _ => by norm_num) fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ d := by
      have hdvd : (∏ p ∈ d.primeFactors, p) ∣ d := Nat.prod_primeFactors_dvd d
      exact Nat.le_of_dvd hd hdvd

private lemma twinSieve_errSum_le (h b X z : ℕ)
    (hb : ∀ p : ℕ, p.Prime → p ∣ b → p ∣ 2 * h) (hz : 1 ≤ z) :
    (twinSieve h b X z).errSum (BoundingSieve.lambdaSquared (optWeights (twinSieve h b X z) z)) ≤
      (z : ℝ) ^ 4 := by
  set s := twinSieve h b X z
  set w := optWeights s z
  have hbound_d : ∀ d ∈ s.prodPrimes.divisors,
      |BoundingSieve.lambdaSquared w d| * |s.rem d| ≤
        ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
          ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
            if d = Nat.lcm d1 d2 then (d1 : ℝ) * (d2 : ℝ) else 0 := by
    intro d hd
    have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
    have hrem : |s.rem d| ≤ (d : ℝ) := by
      have h1 := twinSieve_abs_rem_le h b X z d hb hdP
      have h2 : (2 : ℝ) ^ d.primeFactors.card ≤ (d : ℝ) := by
        exact_mod_cast two_pow_primeFactors_le d (Nat.pos_of_ne_zero (s.squarefree_of_dvd_prodPrimes hdP).ne_zero)
      exact h1.trans h2
    have hl_abs : |BoundingSieve.lambdaSquared w d| ≤
        ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
          ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
            if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
      rw [BoundingSieve.lambdaSquared]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub : d.divisors ⊆ s.prodPrimes.divisors :=
        Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero hdP
      calc
        ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then w d1 * w d2 else 0|
          ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
              |if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| :=
            Finset.sum_le_sum fun d1 _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
              ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
                if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
            have hstep1 :
                ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                    |if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| =
                ∑ d1 ∈ d.divisors.filter (· ≤ z), ∑ d2 ∈ d.divisors.filter (· ≤ z),
                    |if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun d1 _ => ?_
              by_cases h1 : d1 ≤ z
              · rw [if_pos h1, Finset.sum_filter]
                refine Finset.sum_congr rfl fun d2 _ => ?_
                by_cases h2 : d2 ≤ z
                · rw [if_pos h2]
                · rw [if_neg h2]; simp [w, optWeights, h2]
              · rw [if_neg h1]
                refine Finset.sum_eq_zero fun d2 _ => ?_
                simp [w, optWeights, h1]
            rw [hstep1]
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) |>.trans' ?_
            refine Finset.sum_le_sum fun d1 _ => ?_
            refine (Finset.sum_le_sum fun d2 _ => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
                (fun _ _ _ => by split_ifs <;> norm_num))
            split_ifs
            · rw [abs_mul]
              have hw1 := abs_optWeights_le_one_clean s z d1 hz
              have hw2 := abs_optWeights_le_one_clean s z d2 hz
              nlinarith [abs_nonneg (w d1), abs_nonneg (w d2)]
            · simp
    calc
      |BoundingSieve.lambdaSquared w d| * |s.rem d|
        ≤ (∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
            ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
              if d = Nat.lcm d1 d2 then (1 : ℝ) else 0) * (d : ℝ) :=
          mul_le_mul hl_abs hrem (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      _ = ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
            ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
              if d = Nat.lcm d1 d2 then (d : ℝ) else 0 := by
          simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      _ ≤ ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
            ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
              if d = Nat.lcm d1 d2 then (d1 : ℝ) * (d2 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun d1 _ => Finset.sum_le_sum fun d2 _ => ?_
          split_ifs with heq
          · subst heq
            have hle : Nat.lcm d1 d2 ≤ d1 * d2 := by
              by_cases h1 : d1 = 0
              · simp [h1]
              · by_cases h2 : d2 = 0
                · simp [h2]
                · exact Nat.le_of_dvd (mul_pos (Nat.pos_of_ne_zero h1) (Nat.pos_of_ne_zero h2))
                    (Nat.lcm_dvd_mul d1 d2)
            exact_mod_cast hle
          · rfl
  calc
    s.errSum (BoundingSieve.lambdaSquared w)
      = ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared w d| * |s.rem d| := rfl
    _ ≤ ∑ d ∈ s.prodPrimes.divisors,
          ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
            ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
              if d = Nat.lcm d1 d2 then (d1 : ℝ) * (d2 : ℝ) else 0 :=
        Finset.sum_le_sum hbound_d
    _ = ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
          ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
            ∑ d ∈ s.prodPrimes.divisors,
              if d = Nat.lcm d1 d2 then (d1 : ℝ) * (d2 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d1 _ => Finset.sum_comm
    _ = ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
          ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z), (d1 : ℝ) * (d2 : ℝ) := by
        refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
        have hlcm : Nat.lcm d1 d2 ∈ s.prodPrimes.divisors := by
          rw [Nat.mem_divisors]
          exact ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1)
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1), s.prodPrimes_ne_zero⟩
        rw [Finset.sum_ite_eq' _ _ _]
        exact if_pos hlcm
    _ = (∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), (d : ℝ)) ^ 2 := by
        rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    _ ≤ ((z : ℝ) ^ 2) ^ 2 := by
        have h1 : ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), (d : ℝ) ≤ (z : ℝ) ^ 2 := by
          have hsub : s.prodPrimes.divisors.filter (· ≤ z) ⊆ Finset.Icc 1 z := by
            intro d hd
            simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
            exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd.1.1), hd.2⟩
          calc
            ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), (d : ℝ)
              ≤ ∑ d ∈ Finset.Icc 1 z, (d : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
            _ ≤ ∑ _d ∈ Finset.Icc 1 z, (z : ℝ) :=
                Finset.sum_le_sum fun d hd => by exact_mod_cast (Finset.mem_Icc.mp hd).2
            _ = (z : ℝ) ^ 2 := by
                simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, sq]
        have hnn : 0 ≤ ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), (d : ℝ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        nlinarith
    _ = (z : ℝ) ^ 4 := by ring

/-! ### Part 4: Lower bound on `selbergDenom` via finite divisor-sum identity -/

private lemma finite_geom_deriv_le (p N : ℕ) (hp : 3 ≤ p) :
    ∑ e ∈ Finset.Icc 1 N, ((e + 1 : ℕ) : ℝ) / ((p : ℝ) ^ e) ≤ (2 : ℝ) / ((p : ℝ) - 2) := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  -- Exact closed form by induction on N:
  have hid : ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ N *
      (∑ e ∈ Finset.Icc 1 N, ((e + 1 : ℕ) : ℝ) / ((p : ℝ) ^ e)) =
      (2 * (p : ℝ) - 1) * (p : ℝ) ^ N - (((N : ℝ) + 2) * (p : ℝ) - ((N : ℝ) + 1)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) from by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      rw [mul_add, pow_succ (p : ℝ) N]
      have hterm : ((p : ℝ) - 1) ^ 2 * ((p : ℝ) ^ N * (p : ℝ)) *
          (((N + 1 + 1 : ℕ) : ℝ) / ((p : ℝ) ^ N * (p : ℝ))) =
          ((p : ℝ) - 1) ^ 2 * ((N : ℝ) + 2) := by
        have hpn : (p : ℝ) ^ N * (p : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hpn]
        ring
      have hrest : ((p : ℝ) - 1) ^ 2 * ((p : ℝ) ^ N * (p : ℝ)) *
          (∑ e ∈ Finset.Icc 1 N, ((e + 1 : ℕ) : ℝ) / ((p : ℝ) ^ e)) =
          (p : ℝ) * (((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ N *
            (∑ e ∈ Finset.Icc 1 N, ((e + 1 : ℕ) : ℝ) / ((p : ℝ) ^ e))) := by ring
      rw [hterm, hrest, ih]
      push_cast
      ring
  have hstep1 : ∑ e ∈ Finset.Icc 1 N, ((e + 1 : ℕ) : ℝ) / ((p : ℝ) ^ e) ≤
      (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
    have hden : 0 < ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ N := by positivity
    refine le_of_mul_le_mul_left ?_ hden
    rw [hid]
    have hrem : 0 ≤ ((N : ℝ) + 2) * (p : ℝ) - ((N : ℝ) + 1) := by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp
      nlinarith
    have hcancel : (((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ N) * ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) =
        (2 * (p : ℝ) - 1) * (p : ℝ) ^ N := by
      field_simp [hp1.ne']
    rw [hcancel]
    linarith
  have hstep2 : (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 ≤ (2 : ℝ) / ((p : ℝ) - 2) := by
    rw [div_le_div_iff₀ (by positivity) hp2]
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  exact hstep1.trans hstep2

private lemma twinSieve_selbergTerms_eq {h b X z r : ℕ} (hr : r ∣ sieveProd h z) :
    (twinSieve h b X z).selbergTerms r = ∏ p ∈ r.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) := by
  rw [BoundingSieve.selbergTerms_apply, ← BoundingSieve.prod_primeFactors_nu (s := twinSieve h b X z) hr,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hr
  have hmem := (prime_dvd_sieveProd_iff hpp).mp hpd
  have hnd := (Finset.mem_filter.mp hmem).2.2
  have hp3 : 3 ≤ p := prime_ge_three_of_mem_sievePrimeSet hmem
  rw [show (twinSieve h b X z).nu p = twinNu h p from rfl, twinNu_apply_prime hpp hnd]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hp2 : (p : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  field_simp [hp0, hp2]

private lemma sum_tau_over_rad_le (N : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors = S),
      ((m.divisors.card : ℝ) / (m : ℝ)) ≤
      ∏ p ∈ S, (2 : ℝ) / ((p : ℝ) - 2) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have hset : (Finset.Icc 1 N).filter (fun m => m.primeFactors = ∅) ⊆ {1} := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hm ⊢
      by_contra hne
      have hne' : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      rw [hm.2] at hne'
      exact Finset.not_nonempty_empty hne'
    calc
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors = ∅), ((m.divisors.card : ℝ) / (m : ℝ))
        ≤ ∑ m ∈ ({1} : Finset ℕ), ((m.divisors.card : ℝ) / (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hset fun _ _ _ => by positivity
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (2 : ℝ) / ((p : ℝ) - 2) := by simp
  | @insert p s hps ih =>
    have hp : p.Prime := (hS p (Finset.mem_insert_self p s)).1
    have hp3 : 3 ≤ p := (hS p (Finset.mem_insert_self p s)).2
    have hs_ih := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    set A := Finset.Icc 1 N
    set B := (Finset.Icc 1 N).filter (fun m' => m'.primeFactors = s)
    -- Map (e, m') ↦ p^e * m' from A × B onto a superset of `{m ∈ Icc 1 N | m.primeFactors = insert p s}`
    have hsub : (Finset.Icc 1 N).filter (fun m => m.primeFactors = insert p s) ⊆
        (A ×ˢ B).image (fun x : ℕ × ℕ => p ^ x.1 * x.2) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_product, A, B] at hm ⊢
      have hm0 : m ≠ 0 := by omega
      let e := m.factorization p
      let m' := m / p ^ e
      have hp_mem : p ∈ m.primeFactors := by rw [hm.2]; exact Finset.mem_insert_self p s
      have he_pos : 1 ≤ e := by
        have := (Nat.mem_primeFactors.mp hp_mem).2.1
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      have hdvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      have hmul : p ^ e * m' = m := Nat.mul_div_cancel' hdvd
      have hm'_pos : 1 ≤ m' := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hmul.symm ▸ hm0))
      have hm'_le : m' ≤ N := le_trans (Nat.div_le_self m _) hm.1.2
      have he_le : e ≤ N := by
        have h1 : e < 2 ^ e := Nat.lt_two_pow_self
        have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        have h3 : p ^ e ≤ m := Nat.le_of_dvd (by omega) hdvd
        omega
      have hp_ndvd : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp hm0
      have hm'_pf : m'.primeFactors = s := by
        ext q
        constructor
        · intro hq
          have hqm : q ∈ m.primeFactors := by
            rw [← hmul, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) (by omega)]
            exact Finset.mem_union_right _ hq
          rw [hm.2, Finset.mem_insert] at hqm
          rcases hqm with rfl | hqs
          · exact absurd (Nat.dvd_of_mem_primeFactors hq) hp_ndvd
          · exact hqs
        · intro hqs
          have hqp : q.Prime := (hS q (Finset.mem_insert_of_mem hqs)).1
          have hqne : q ≠ p := fun heq => hps (heq ▸ hqs)
          have hqm : q ∈ m.primeFactors := by
            rw [hm.2]; exact Finset.mem_insert_of_mem hqs
          have hqd : q ∣ p ^ e * m' := hmul.symm ▸ Nat.dvd_of_mem_primeFactors hqm
          have hcop : q.Coprime (p ^ e) := ((Nat.coprime_primes hqp hp).mpr hqne).pow_right e
          exact Nat.mem_primeFactors.mpr ⟨hqp, hcop.dvd_of_dvd_mul_left hqd, by omega⟩
      exact ⟨(e, m'), ⟨⟨he_pos, he_le⟩, ⟨⟨hm'_pos, hm'_le⟩, hm'_pf⟩⟩, hmul⟩
    -- Notice: for (e, m') ∈ A × B, `p ∤ m'`, so `p^e` and `m'` are coprime, hence `τ(p^e * m') = (e+1)*τ(m')`!
    have hcop_all : ∀ x ∈ A ×ˢ B, (p ^ x.1).Coprime x.2 := by
      rintro ⟨e, m'⟩ hx
      simp only [Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_Icc] at hx
      refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr fun hdvd => ?_)
      have hpm : p ∈ m'.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
      rw [hx.2.2] at hpm
      exact hps hpm
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    calc
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors = insert p s),
          ((m.divisors.card : ℝ) / (m : ℝ))
        ≤ ∑ m ∈ (A ×ˢ B).image (fun x : ℕ × ℕ => p ^ x.1 * x.2),
            ((m.divisors.card : ℝ) / (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ x ∈ A ×ˢ B, (((p ^ x.1 * x.2).divisors.card : ℝ) / ((p ^ x.1 * x.2 : ℕ) : ℝ)) :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ = ∑ x ∈ A ×ˢ B, (((x.1 + 1 : ℕ) : ℝ) / (p : ℝ) ^ x.1) *
            ((x.2.divisors.card : ℝ) / (x.2 : ℝ)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hc := hcop_all x hx
          have hdiv : (p ^ x.1 * x.2).divisors.card = (x.1 + 1) * x.2.divisors.card := by
            rw [hc.card_divisors_mul, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
          rw [hdiv]
          push_cast
          ring
      _ = (∑ e ∈ A, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e) *
            (∑ m' ∈ B, ((m'.divisors.card : ℝ) / (m' : ℝ))) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          dsimp only
          rw [← Finset.mul_sum]
      _ ≤ ((2 : ℝ) / ((p : ℝ) - 2)) * ∏ q ∈ s, (2 : ℝ) / ((q : ℝ) - 2) := by
          refine mul_le_mul (finite_geom_deriv_le p N hp3) hs_ih
            (Finset.sum_nonneg fun _ _ => by positivity)
            (div_nonneg (by norm_num) (by linarith))

private lemma harmonic_coprime_lower (h M : ℕ) (hh : 1 ≤ h) :
    (1 / (2 * (h : ℝ))) * Real.log ((((M - 1) / (2 * h) : ℕ) : ℝ) + 1) ≤
      ∑ a ∈ (Finset.Icc 1 M).filter (fun a => a.Coprime (2 * h)), (1 : ℝ) / (a : ℝ) := by
  set K := (M - 1) / (2 * h)
  -- Harmonic sum lower bound: ∑_{k < K} 1/(k+1) ≥ log(K + 1)
  have hharm : Real.log ((K : ℝ) + 1) ≤ ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hpos1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
      have hlog : Real.log (((K + 1 : ℕ) : ℝ) + 1) - Real.log ((K : ℝ) + 1) ≤
          (1 : ℝ) / ((K : ℝ) + 1) := by
        have heq : (((K + 1 : ℕ) : ℝ) + 1) / ((K : ℝ) + 1) = 1 + 1 / ((K : ℝ) + 1) := by
          push_cast; field_simp [hpos1.ne']
        rw [← Real.log_div (by push_cast; linarith) hpos1.ne', heq]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((K : ℝ) + 1) by positivity)
        linarith
      linarith
  have h2h : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  -- Embed k ∈ range K ↦ 2*h*k + 1 ∈ (Icc 1 M).filter (Coprime (2*h))
  have hinj : Set.InjOn (fun k : ℕ => 2 * h * k + 1) (Finset.range K : Set ℕ) := by
    intro a _ b _ heq
    dsimp only at heq
    have h2h0 : 2 * h ≠ 0 := by omega
    exact mul_left_cancel₀ h2h0 (by omega)
  have hsub : (Finset.range K).image (fun k => 2 * h * k + 1) ⊆
      (Finset.Icc 1 M).filter (fun a => a.Coprime (2 * h)) := by
    intro a ha
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    rcases ha with ⟨k, hk, rfl⟩
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h1 : (K : ℕ) * (2 * h) ≤ M - 1 := Nat.div_mul_le_self (M - 1) (2 * h)
      have h2 : k + 1 ≤ K := hk
      have h3 : 2 * h * k + 1 ≤ K * (2 * h) := by nlinarith
      by_cases hM : M = 0
      · subst hM; simp [K] at hk
      · omega
    · rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd (2 * h * k + 1) (2 * h) ∣ 2 * h * k + 1 := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (2 * h * k + 1) (2 * h) ∣ 2 * h * k :=
        (Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)
      have hd3 : Nat.gcd (2 * h * k + 1) (2 * h) ∣ 1 := (Nat.dvd_add_right hd2).mp hd1
      exact Nat.eq_one_of_dvd_one hd3
  calc
    (1 / (2 * (h : ℝ))) * Real.log ((K : ℝ) + 1)
      ≤ (1 / (2 * (h : ℝ))) * ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = ∑ k ∈ Finset.range K, (1 : ℝ) / (2 * (h : ℝ) * ((k : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        field_simp [h2h.ne', hk1.ne']
    _ ≤ ∑ k ∈ Finset.range K, (1 : ℝ) / ((2 * h * k + 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        have : (1 : ℝ) ≤ 2 * (h : ℝ) := by
          have : (1 : ℝ) ≤ h := by exact_mod_cast hh
          linarith
        linarith
    _ = ∑ a ∈ (Finset.range K).image (fun k => 2 * h * k + 1), (1 : ℝ) / (a : ℝ) :=
        (Finset.sum_image (f := fun a : ℕ => (1 : ℝ) / (a : ℝ)) hinj).symm
    _ ≤ ∑ a ∈ (Finset.Icc 1 M).filter (fun a => a.Coprime (2 * h)), (1 : ℝ) / (a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

private lemma selbergDenom_ge_log_sq (h b X z : ℕ) (hh : 1 ≤ h) :
    ((1 / (2 * (h : ℝ))) * Real.log ((((Nat.sqrt z - 1) / (2 * h) : ℕ) : ℝ) + 1)) ^ 2 ≤
      selbergDenom (twinSieve h b X z) z := by
  set M := Nat.sqrt z
  set A := (Finset.Icc 1 M).filter (fun a => a.Coprime (2 * h))
  set GoodM := (Finset.Icc 1 z).filter (fun m => m.Coprime (2 * h))
  -- Step 1: (∑_{a ∈ A} 1/a)^2 ≤ ∑_{m ∈ GoodM} τ(m)/m
  have h1 : (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 2 ≤
      ∑ m ∈ GoodM, ((m.divisors.card : ℝ) / (m : ℝ)) := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hfiber :
        ∑ p ∈ A ×ˢ A, ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) =
          ∑ m ∈ GoodM, ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 * p.2 = m), (1 : ℝ) / (m : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := A ×ˢ A) (t := GoodM) (g := fun p => p.1 * p.2)]
      · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p hp => ?_
        have hpm := (Finset.mem_filter.mp hp).2
        rw [← hpm]; push_cast; ring
      · rintro ⟨a, b⟩ hab
        simp only [Finset.mem_product, A, GoodM, Finset.mem_filter, Finset.mem_Icc] at hab ⊢
        refine ⟨⟨Nat.mul_pos hab.1.1.1 hab.2.1.1, ?_⟩, hab.1.2.mul_left hab.2.2⟩
        exact le_trans (Nat.mul_le_mul hab.1.1.2 hab.2.1.2) (Nat.sqrt_le z)
    rw [hfiber]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
    have hcard : ((A ×ˢ A).filter (fun p => p.1 * p.2 = m)).card ≤ m.divisors.card := by
      have hinj : Set.InjOn Prod.fst (((A ×ˢ A).filter (fun p => p.1 * p.2 = m)) : Set (ℕ × ℕ)) := by
        intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, A, Finset.mem_Icc] at hp1 hp2
        have h10 : p1.1 ≠ 0 := by omega
        have hs : p1.2 = p2.2 := mul_left_cancel₀ h10 (by rw [hp1.2, ← hp2.2, heq])
        exact Prod.ext heq hs
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun a ha => ?_
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, A, Finset.mem_Icc,
        Nat.mem_divisors] at ha ⊢
      rcases ha with ⟨⟨a', b'⟩, ⟨⟨⟨⟨ha1, _⟩, _⟩, ⟨⟨hb1, _⟩, _⟩⟩, hmul⟩, rfl⟩
      exact ⟨⟨b', hmul.symm⟩, by nlinarith⟩
    exact_mod_cast hcard
  -- Step 2: Fiber GoodM by rad(m) ∈ (sieveProd h z).divisors.filter (· ≤ z)
  have h2 : ∑ m ∈ GoodM, ((m.divisors.card : ℝ) / (m : ℝ)) ≤
      selbergDenom (twinSieve h b X z) z := by
    let rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
    have hmaps : ∀ m ∈ GoodM, rad m ∈ (sieveProd h z).divisors.filter (· ≤ z) := by
      intro m hm
      simp only [GoodM, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hm ⊢
      have hm0 : m ≠ 0 := by omega
      have hrad_le : rad m ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
      have hrad_dvd : rad m ∣ sieveProd h z := by
        rw [sieveProd]
        refine Finset.prod_dvd_prod_of_subset m.primeFactors (sievePrimeSet h z) id ?_
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpm := Nat.dvd_of_mem_primeFactors hp
        simp only [sievePrimeSet, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hpp.one_le, (Nat.le_of_dvd (by omega) hpm).trans hm.1.2⟩, hpp, fun hpd => ?_⟩
        have h1 : p ∣ Nat.gcd m (2 * h) := Nat.dvd_gcd hpm hpd
        rw [hm.2.gcd_eq_one] at h1
        exact hpp.not_dvd_one h1
      exact ⟨⟨hrad_dvd, (sieveProd_squarefree h z).ne_zero⟩, hrad_le.trans hm.1.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun r hr => ?_
    have hrP : r ∣ sieveProd h z := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
    have hsq := (sieveProd_squarefree h z).squarefree_of_dvd hrP
    have hsub : GoodM.filter (fun m => rad m = r) ⊆
        (Finset.Icc 1 z).filter (fun m => m.primeFactors = r.primeFactors) := by
      intro m hm
      simp only [GoodM, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨hm.1.1, ?_⟩
      rw [← hm.2]
      symm
      -- primeFactors (∏ p ∈ m.primeFactors, p) = m.primeFactors
      ext q
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hdvd, _⟩
        rw [Prime.dvd_finsetProd_iff hq.prime] at hdvd
        rcases hdvd with ⟨p, hp, hqp⟩
        have := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hp)).mp hqp
        rwa [this]
      · intro hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        refine ⟨hqp, Finset.dvd_prod_of_mem _ hq, ?_⟩
        exact (squarefree_prod_primes _ (fun p hp => Nat.prime_of_mem_primeFactors hp)).ne_zero
    calc
      ∑ m ∈ GoodM.filter (fun m => rad m = r), ((m.divisors.card : ℝ) / (m : ℝ))
        ≤ ∑ m ∈ (Finset.Icc 1 z).filter (fun m => m.primeFactors = r.primeFactors),
            ((m.divisors.card : ℝ) / (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∏ p ∈ r.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) := by
          refine sum_tau_over_rad_le z r.primeFactors fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hmem := (prime_dvd_sieveProd_iff hpp).mp ((Nat.dvd_of_mem_primeFactors hp).trans hrP)
          exact ⟨hpp, prime_ge_three_of_mem_sievePrimeSet hmem⟩
      _ = (twinSieve h b X z).selbergTerms r := (twinSieve_selbergTerms_eq hrP).symm
  have h0 := harmonic_coprime_lower h M hh
  have hlog_nn : 0 ≤ (1 / (2 * (h : ℝ))) * Real.log ((((M - 1) / (2 * h) : ℕ) : ℝ) + 1) := by
    apply mul_nonneg (by positivity)
    exact Real.log_nonneg (by
      have : (0 : ℝ) ≤ (((M - 1) / (2 * h) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
  exact (pow_le_pow_left₀ hlog_nn h0 2).trans (h1.trans h2)

private lemma twin_count_le_sifted (h b X z : ℕ) :
    (((Finset.Icc 1 X).filter fun m => m.Prime ∧ (m + b).Prime).card : ℝ) ≤
      (z : ℝ) + (twinSieve h b X z).siftedSum := by
  have hsplit : ((Finset.Icc 1 X).filter fun m => m.Prime ∧ (m + b).Prime) ⊆
      Finset.Icc 1 z ∪ ((Finset.Icc 1 X).filter fun m => (sieveProd h z).Coprime (m * (m + b))) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hm ⊢
    by_cases hmz : m ≤ z
    · exact Or.inl ⟨hm.1.1, hmz⟩
    · right
      refine ⟨hm.1, ?_⟩
      refine Nat.Coprime.symm (Nat.Coprime.mul_left ?_ ?_)
      · exact (hm.2.1.coprime_iff_not_dvd).mpr fun hdvd => by
          have hmem := (prime_dvd_sieveProd_iff hm.2.1).mp hdvd
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
          omega
      · exact (hm.2.2.coprime_iff_not_dvd).mpr fun hdvd => by
          have hmem := (prime_dvd_sieveProd_iff hm.2.2).mp hdvd
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
          omega
  have hsifted : (twinSieve h b X z).siftedSum =
      (((Finset.Icc 1 X).filter fun m => (sieveProd h z).Coprime (m * (m + b))).card : ℝ) := by
    change ∑ d ∈ (Finset.Icc 1 X).image (fun m => m * (m + b)),
      (if (sieveProd h z).Coprime d then (1 : ℝ) else 0) = _
    rw [Finset.sum_boole, Finset.filter_image, Finset.card_image_of_injective _ (twin_inj b)]
  rw [hsifted]
  have hcard := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  have hcardR : (((Finset.Icc 1 X).filter fun m => m.Prime ∧ (m + b).Prime).card : ℝ) ≤
      ((Finset.Icc 1 z).card : ℝ) +
        (((Finset.Icc 1 X).filter fun m => (sieveProd h z).Coprime (m * (m + b))).card : ℝ) := by
    exact_mod_cast hcard
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcardR

private lemma twin_sieve_asymptotic (h : ℕ) (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      ∀ b : ℕ, (∀ p : ℕ, p.Prime → p ∣ b → p ∣ 2 * h) →
      (((Finset.Icc 1 X).filter fun m => m.Prime ∧ (m + b).Prime).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  -- Use z = ⌊X^(1/5)⌋₊; then z^4 ≤ X^(4/5) = o(X/(log X)^2) and log((√z-1)/(2h)+1) ≥ (1/20) log X.
  have hlog_o : (fun x : ℝ => (Real.log x) ^ 2) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 5)) := by
    simpa [Real.rpow_two] using isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 / 5 by norm_num)
  have hev_err : ∀ᶠ X : ℕ in atTop, (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 5) := by
    have h2 : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [h2.eventually (hlog_o.bound (show (0 : ℝ) < 1 by norm_num)),
      eventually_ge_atTop 2] with X hX hX2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _), one_mul] at hX
    exact hX
  have hev_z : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ ((1 : ℝ) / 20) ≤ ((((Nat.sqrt ⌊(X : ℝ) ^ ((1 : ℝ) / 5)⌋₊ - 1) / (2 * h) : ℕ) : ℝ) + 1) := by
    have hgrow : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 20)) atTop atTop :=
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hgrow.eventually (eventually_ge_atTop (4 * (2 * (h : ℝ)) + 4)),
      eventually_ge_atTop 100] with X hX hX100
    set x : ℝ := (X : ℝ)
    set t : ℝ := x ^ ((1 : ℝ) / 20)
    have ht_ge : 4 * (2 * (h : ℝ)) + 4 ≤ t := hX
    have hx_pos : 0 < x := by positivity
    have ht_pos : 0 < t := by positivity
    have hx15 : x ^ ((1 : ℝ) / 5) = t ^ 4 := by
      rw [show t = x ^ ((1 : ℝ) / 20) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      norm_num
    set z := ⌊x ^ ((1 : ℝ) / 5)⌋₊
    have hz_ge : t ^ 4 - 1 ≤ (z : ℝ) := by
      rw [← hx15]; exact (Nat.sub_one_lt_floor _).le
    have hdiv_ge : t ≤ ((((Nat.sqrt z - 1) / (2 * h) : ℕ) : ℝ) + 1) := by
      have h2h : (0 : ℝ) < 2 * (h : ℝ) := by positivity
      have ht4 : 4 ≤ t := by
        have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        linarith
      have hK : (Nat.sqrt z : ℝ) - 1 - 2 * (h : ℝ) ≤ (2 * (h : ℝ)) * (((Nat.sqrt z - 1) / (2 * h) : ℕ) : ℝ) := by
        have hdm : (2 * h) * ((Nat.sqrt z - 1) / (2 * h)) + ((Nat.sqrt z - 1) % (2 * h)) = Nat.sqrt z - 1 :=
          Nat.div_add_mod _ _
        have hmod : (Nat.sqrt z - 1) % (2 * h) < 2 * h := Nat.mod_lt _ (by omega)
        have hsqrt1 : 1 ≤ Nat.sqrt z := by
          have hz1_nat : 1 ≤ z := by
            have hge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := by
              rw [hx15]
              have ht2 : 16 ≤ t ^ 2 := by nlinarith
              have ht4' : 256 ≤ t ^ 4 := by nlinarith
              linarith
            exact (Nat.one_le_floor_iff _).mpr hge1
          exact Nat.sqrt_pos.mpr hz1_nat
        have hle1 : Nat.sqrt z - 1 ≤ (2 * h) * ((Nat.sqrt z - 1) / (2 * h)) + 2 * h := by omega
        have hleR : ((Nat.sqrt z : ℝ) - 1) ≤
            (2 * (h : ℝ)) * (((Nat.sqrt z - 1) / (2 * h) : ℕ) : ℝ) + 2 * (h : ℝ) := by
          have hcast : ((Nat.sqrt z - 1 : ℕ) : ℝ) = (Nat.sqrt z : ℝ) - 1 := by
            rw [Nat.cast_sub hsqrt1, Nat.cast_one]
          rw [← hcast]
          exact_mod_cast hle1
        linarith
      have hsq_bound : (2 * (h : ℝ) * t + 2) ^ 2 ≤ t ^ 4 - 1 := by
        have h1 : 2 * (h : ℝ) ≤ t / 4 - 1 := by linarith
        have h2 : 2 * (h : ℝ) * t + 2 ≤ t ^ 2 / 2 := by nlinarith
        have hnn : 0 ≤ 2 * (h : ℝ) * t + 2 := by positivity
        have h3 : (2 * (h : ℝ) * t + 2) ^ 2 ≤ (t ^ 2 / 2) ^ 2 := by nlinarith
        have h4 : (t ^ 2 / 2) ^ 2 = t ^ 4 / 4 := by ring
        have h5 : 1 ≤ 3 * t ^ 4 / 4 := by
          have ht2 : 16 ≤ t ^ 2 := by nlinarith
          have ht4' : 256 ≤ t ^ 4 := by nlinarith
          linarith
        linarith
      have hsqrt_big : 2 * (h : ℝ) * t + 1 ≤ (Nat.sqrt z : ℝ) := by
        have hlt_nat : z < (Nat.sqrt z + 1) * (Nat.sqrt z + 1) := by
          simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt z
        have hlt : (z : ℝ) < ((Nat.sqrt z : ℝ) + 1) ^ 2 := by
          have hcast : (z : ℝ) < (((Nat.sqrt z + 1) * (Nat.sqrt z + 1) : ℕ) : ℝ) := by
            exact_mod_cast hlt_nat
          push_cast at hcast
          linarith [show ((Nat.sqrt z : ℝ) + 1) ^ 2 = ((Nat.sqrt z : ℝ) + 1) * ((Nat.sqrt z : ℝ) + 1) by ring]
        have h1 : (2 * (h : ℝ) * t + 2) ^ 2 < ((Nat.sqrt z : ℝ) + 1) ^ 2 :=
          lt_of_le_of_lt (hsq_bound.trans hz_ge) hlt
        nlinarith
      nlinarith
    exact hdiv_ge
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (hev_err.and (hev_z.and (eventually_ge_atTop 100)))
  refine ⟨1600 * (h : ℝ) ^ 2 + 2, by positivity, X0, fun X hX b hb => ?_⟩
  rcases hX0 X hX with ⟨herr_log, hlog_arg, hX100⟩
  set x : ℝ := (X : ℝ)
  set z := ⌊x ^ ((1 : ℝ) / 5)⌋₊
  have hx1 : (1 : ℝ) < x := by
    have : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
    linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hz_pos : 1 ≤ z := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hx1.le (by norm_num))
  have hz_le : (z : ℝ) ≤ x ^ ((1 : ℝ) / 5) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)
  -- Step A: Apply Selberg sieve bound
  set s := twinSieve h b X z
  set w := optWeights s z
  have hsift : s.siftedSum ≤ x * (selbergDenom s z)⁻¹ + (z : ℝ) ^ 4 := by
    have h1 := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w)
      (BoundingSieve.upperMoebius_lambdaSquared w (optWeights_one s z hz_pos))
    rw [mainSum_optWeights s z hz_pos] at h1
    have h2 := twinSieve_errSum_le h b X z hb hz_pos
    have htm : s.totalMass = x := rfl
    rw [htm] at h1
    linarith
  -- Step B: Lower bound selbergDenom s z ≥ ((log x) / (40 * h))^2
  have hS_lb : (Real.log x / (40 * (h : ℝ))) ^ 2 ≤ selbergDenom s z := by
    have hlog_le : Real.log x / 20 ≤ Real.log ((((Nat.sqrt z - 1) / (2 * h) : ℕ) : ℝ) + 1) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hlog_arg
      rw [Real.log_rpow (by positivity)] at h1
      linarith
    have hmul : Real.log x / (40 * (h : ℝ)) ≤
        (1 / (2 * (h : ℝ))) * Real.log ((((Nat.sqrt z - 1) / (2 * h) : ℕ) : ℝ) + 1) := by
      have h2h : (0 : ℝ) < 2 * (h : ℝ) := by positivity
      have : Real.log x / (40 * (h : ℝ)) = (1 / (2 * (h : ℝ))) * (Real.log x / 20) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
    exact (pow_le_pow_left₀ (by positivity) hmul 2).trans (selbergDenom_ge_log_sq h b X z hh)
  have hmain_ub : x * (selbergDenom s z)⁻¹ ≤ 1600 * (h : ℝ) ^ 2 * x / (Real.log x) ^ 2 := by
    have hlb_pos : 0 < (Real.log x / (40 * (h : ℝ))) ^ 2 := by positivity
    have hinv : (selbergDenom s z)⁻¹ ≤ ((Real.log x / (40 * (h : ℝ))) ^ 2)⁻¹ :=
      inv_anti₀ hlb_pos hS_lb
    have heq : x * ((Real.log x / (40 * (h : ℝ))) ^ 2)⁻¹ =
        1600 * (h : ℝ) ^ 2 * x / (Real.log x) ^ 2 := by
      field_simp [hlogx_pos.ne']
      ring
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg X)
  have herr_ub : (z : ℝ) + (z : ℝ) ^ 4 ≤ 2 * x / (Real.log x) ^ 2 := by
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_pos
    have hz_le_z4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by
      calc
        (z : ℝ) = (z : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (z : ℝ) ^ 4 := pow_le_pow_right₀ hz1 (by norm_num)
    have hx_nn : 0 ≤ x := Nat.cast_nonneg X
    have hz4 : (z : ℝ) ^ 4 ≤ x ^ ((4 : ℝ) / 5) := by
      calc
        (z : ℝ) ^ 4 ≤ (x ^ ((1 : ℝ) / 5)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le 4
        _ = x ^ ((4 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_nn]; norm_num
    have hx45 : x ^ ((4 : ℝ) / 5) ≤ x / (Real.log x) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlogx_pos)]
      calc
        x ^ ((4 : ℝ) / 5) * (Real.log x) ^ 2 ≤ x ^ ((4 : ℝ) / 5) * x ^ ((1 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left herr_log (Real.rpow_nonneg hx_nn _)
        _ = x := by
          rw [← Real.rpow_add (by positivity)]; norm_num
    have h2x : 2 * x / (Real.log x) ^ 2 = x / (Real.log x) ^ 2 + x / (Real.log x) ^ 2 := by ring
    linarith
  have hcnt := twin_count_le_sifted h b X z
  have hcomb : (z : ℝ) + (x * (selbergDenom s z)⁻¹ + (z : ℝ) ^ 4) ≤
      (1600 * (h : ℝ) ^ 2 + 2) * x / (Real.log x) ^ 2 := by
    have heq : (1600 * (h : ℝ) ^ 2 + 2) * x / (Real.log x) ^ 2 =
        1600 * (h : ℝ) ^ 2 * x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 2 := by ring
    rw [heq]
    linarith
  linarith

/-! ### Part 5: Combining Chebyshev + Selberg to prove `|a(n)|^(1/n) → ∞` -/

noncomputable section

private abbrev p := Nat.nth Nat.Prime

private def gap (i : ℕ) : ℕ := p (i + 1) - p i

private lemma prime_mono : StrictMono p :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma gap_pos (i : ℕ) : 0 < gap i :=
  Nat.sub_pos_of_lt (prime_mono (Nat.lt_succ_self _))

private lemma ratio_eq_gap_div (i : ℕ) :
    OMA.S_oeis_a358200.r (i + 3) = (gap (i + 1) : ℚ) / (gap i : ℚ) := by
  unfold OMA.S_oeis_a358200.r OMA.S_oeis_a358200.prime gap
  simp only [show i + 3 - 1 = i + 2 by omega, show i + 3 - 2 = i + 1 by omega,
    show i + 2 - 1 = i + 1 by omega, Nat.add_sub_cancel]
  rw [Nat.cast_sub (prime_mono.monotone (by omega : i + 1 ≤ i + 2)),
    Nat.cast_sub (prime_mono.monotone (by omega : i ≤ i + 1))]

/-- At every new ratio the rank equals its index. -/
private lemma ratios_finite_of_bounded {N : ℕ}
    (hN : ∀ n : ℕ, 4 ≤ n → OMA.S_oeis_a358200.a n ≤ N) :
    ∃ S : Finset ℚ, ∀ n : ℕ, 3 ≤ n → OMA.S_oeis_a358200.r n ∈ S := by
  open OMA.S_oeis_a358200 in
  refine ⟨prevRatios (max N 3 + 1), ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n ≤ max N 3
    · exact Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn, by omega⟩, rfl⟩
    have h4 : 4 ≤ n := by omega
    have hmem : r n ∈ prevRatios n := by
      by_contra hm
      have ha := hN n h4
      rw [a, if_neg hm] at ha
      omega
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hmem
    obtain ⟨hi3, hil⟩ := Finset.mem_Icc.mp hi
    rw [← he]
    exact ih i (by omega) hi3

/-- A new prime factor of a gap must divide the numerator of its ratio with the preceding gap. -/
private lemma gap_smooth_of_finite_ratios (S : Finset ℚ)
    (hS : ∀ n : ℕ, 3 ≤ n → OMA.S_oeis_a358200.r n ∈ S) :
    ∃ K : ℕ, ∀ i : ℕ, gap i ∈ Nat.smoothNumbers K := by
  let K := S.sup (fun v => v.num.natAbs) + gap 0 + 1
  refine ⟨K, ?_⟩
  intro i
  induction i with
  | zero =>
    exact Nat.mem_smoothNumbers_of_lt (gap_pos 0) (by unfold K; omega)
  | succ i ih =>
    let v := OMA.S_oeis_a358200.r (i + 3)
    have hv : v ∈ S := hS _ (by omega)
    have heq : v = (gap (i + 1) : ℚ) / (gap i : ℚ) := ratio_eq_gap_div i
    have hvpos : 0 < v := by
      rw [heq]
      exact div_pos (by exact_mod_cast gap_pos (i + 1)) (by exact_mod_cast gap_pos i)
    have hnumpos : 0 < v.num := Rat.num_pos.mpr hvpos
    have hnum : ((v.num.natAbs : ℕ) : ℚ) = (v.num : ℚ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg hnumpos.le)
    have hmul : gap (i + 1) * v.den = v.num.natAbs * gap i := by
      have hv' := v.num_div_den.trans heq
      rw [← hnum] at hv'
      apply Nat.cast_injective (R := ℚ)
      push_cast
      exact ((div_eq_div_iff (Nat.cast_ne_zero.mpr v.den_ne_zero)
        (Nat.cast_ne_zero.mpr (gap_pos i).ne')).mp hv').symm
    rw [Nat.mem_smoothNumbers']
    intro q hq hqd
    have hdiv : q ∣ v.num.natAbs * gap i :=
      hmul ▸ dvd_mul_of_dvd_left hqd v.den
    rcases hq.dvd_mul.mp hdiv with hnumdiv | hgapdiv
    · have hqnum := Nat.le_of_dvd (Int.natAbs_pos.mpr hnumpos.ne') hnumdiv
      have hsup := Finset.le_sup (f := fun v : ℚ => v.num.natAbs) hv
      unfold K
      omega
    · exact Nat.mem_smoothNumbers'.mp ih q hq hgapdiv

private lemma nth_le_of_lt_pi {i X : ℕ} (hi : i < X.primeCounting) : p i ≤ X :=
  Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hi)

private lemma gap_index_lower :
    ∀ᶠ X : ℕ in atTop,
      (X : ℝ) / 4 ≤ ((X.primeCounting - 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
  have ht : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 16 by norm_num)
  filter_upwards [ht.eventually hlog, ht.eventually (eventually_ge_atTop (16 * Real.log 2)),
    eventually_ge_atTop (2 : ℕ)] with X hlogX hXbig hX
  have hXreal : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlogsmall : Real.log (X : ℝ) ≤ (X : ℝ) / 16 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hlogpos.le, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X),
      div_eq_mul_inv, mul_comm] using hlogX
  have hlogsucc : Real.log ((X : ℝ) + 1) ≤ Real.log 2 + Real.log (X : ℝ) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (X : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have hCheb := (div_le_iff₀ hlogpos).mp (Chebyshev.pi_ge X)
  have hpi : 1 ≤ X.primeCounting := by
    have hn0 : X.primeCounting ≠ 0 := by
      intro he
      have := Nat.primeCounting_eq_zero_iff.mp he
      omega
    omega
  rw [Nat.cast_sub hpi, Nat.cast_one, sub_mul, one_mul]
  have hmain := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) X)
  linarith

private lemma small_gap_count {X L K : ℕ}
    (hs : ∀ i : ℕ, gap i ∈ Nat.smoothNumbers K) :
    ((Finset.range (X.primeCounting - 1)).filter (fun i => gap i ≤ L)).card ≤
      ∑ b ∈ Nat.smoothNumbersUpTo L K,
        ((Finset.Icc 1 X).filter (fun m => m.Prime ∧ (m + b).Prime)).card := by
  let T := (Finset.range (X.primeCounting - 1)).filter (fun i => gap i ≤ L)
  let pairs (b : ℕ) := (Finset.Icc 1 X).filter (fun m => m.Prime ∧ (m + b).Prime)
  have hsub : T.image p ⊆ (Nat.smoothNumbersUpTo L K).biUnion pairs := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hg := (Finset.mem_filter.mp hi).2
    refine Finset.mem_biUnion.mpr ⟨gap i, Nat.mem_smoothNumbersUpTo.mpr ⟨hg, hs i⟩, ?_⟩
    have he : p i + gap i = p (i + 1) :=
      Nat.add_sub_of_le (prime_mono.monotone (Nat.le_succ i))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_nth_prime _).one_le, nth_le_of_lt_pi (by omega)⟩,
        Nat.prime_nth_prime _, he ▸ Nat.prime_nth_prime _⟩
  rw [← Finset.card_image_of_injective T prime_mono.injective]
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private lemma large_gap_count {X L : ℕ} (hX : 2 ≤ X) :
    ((Finset.range (X.primeCounting - 1)).filter (fun i => ¬ gap i ≤ L)).card * (L + 1) ≤ X := by
  let T := Finset.range (X.primeCounting - 1)
  let B := T.filter (fun i => ¬ gap i ≤ L)
  have hπ : X.primeCounting ≠ 0 := by
    intro he
    have := Nat.primeCounting_eq_zero_iff.mp he
    omega
  calc
    B.card * (L + 1) = ∑ i ∈ B, (L + 1) := by simp
    _ ≤ ∑ i ∈ B, gap i := Finset.sum_le_sum fun i hi => by
      have hh := (Finset.mem_filter.mp hi).2
      omega
    _ ≤ ∑ i ∈ T, gap i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
    _ = p (X.primeCounting - 1) - p 0 :=
      Finset.sum_range_tsub prime_mono.monotone _
    _ ≤ X := (Nat.sub_le ..).trans (nth_le_of_lt_pi (by omega))

/-- Short smooth gaps are sparse by the prime-pair sieve, while long gaps are limited by
the sum of the gaps. Together their counts fall short of Chebyshev's lower bound. -/
private lemma gaps_not_all_smooth
    (K : ℕ) (hK : ∀ i : ℕ, gap i ∈ Nat.smoothNumbers K) : False := by
  let h := K.factorial
  obtain ⟨C, hC, X0, hbound⟩ := twin_sieve_asymptotic h (Nat.factorial_pos K)
  let D : ℝ := ((2 ^ K.primesBelow.card : ℕ) : ℝ) * C
  have hD : 0 ≤ D := by positivity
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X, hX2, hX0, hXlo, hlogbig⟩ :=
    ((eventually_ge_atTop (2 : ℕ)).and ((eventually_ge_atTop X0).and
      (gap_index_lower.and (ht.eventually (eventually_ge_atTop (8 * (16 * D) ^ 2)))))).exists
  let ℓ := Real.log (X : ℝ)
  let L := ⌊8 * ℓ⌋₊
  let I := Finset.range (X.primeCounting - 1)
  let A := I.filter (fun i => gap i ≤ L)
  let B := I.filter (fun i => ¬ gap i ≤ L)
  have hℓ : 0 < ℓ := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hL : (L : ℝ) ≤ 8 * ℓ := Nat.floor_le (by positivity)
  have hbig : (B.card : ℝ) * ℓ ≤ (X : ℝ) / 8 := by
    have hh := large_gap_count (L := L) hX2
    have hh' : (B.card : ℝ) * ((L : ℝ) + 1) ≤ (X : ℝ) := by exact_mod_cast hh
    have hL' : 8 * ℓ ≤ (L : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hm := mul_le_mul_of_nonneg_left hL' (Nat.cast_nonneg (α := ℝ) B.card)
    linarith
  have hsmall' : (A.card : ℝ) ≤ D * (L.sqrt : ℝ) * (X : ℝ) / ℓ ^ 2 := by
    let T := Nat.smoothNumbersUpTo L K
    have hpr : ∀ b ∈ T, ∀ q : ℕ, q.Prime → q ∣ b → q ∣ 2 * h := by
      intro b hb q hq hqb
      have hqK := Nat.mem_smoothNumbers'.mp (Nat.mem_smoothNumbersUpTo.mp hb).2 q hq hqb
      exact dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos hqK.le) _
    have hs := small_gap_count (X := X) (L := L) hK
    calc
      (A.card : ℝ) ≤ ∑ b ∈ T,
          (((Finset.Icc 1 X).filter fun m => m.Prime ∧ (m + b).Prime).card : ℝ) := by
        exact_mod_cast hs
      _ ≤ ∑ _b ∈ T, C * (X : ℝ) / ℓ ^ 2 :=
        Finset.sum_le_sum fun b hb => hbound X hX0 b (hpr b hb)
      _ = (T.card : ℝ) * (C * (X : ℝ) / ℓ ^ 2) := by simp
      _ ≤ (((2 ^ K.primesBelow.card : ℕ) : ℝ) * (L.sqrt : ℝ)) *
          (C * (X : ℝ) / ℓ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.smoothNumbersUpTo_card_le L K
      _ = D * (L.sqrt : ℝ) * (X : ℝ) / ℓ ^ 2 := by unfold D; ring
  have hsqrt : (16 * D * (L.sqrt : ℝ)) ≤ ℓ := by
    have hsq : ((L.sqrt : ℝ) ^ 2) ≤ 8 * ℓ :=
      (show ((L.sqrt : ℝ) ^ 2) ≤ (L : ℝ) by exact_mod_cast Nat.sqrt_le' L).trans hL
    apply nonneg_le_nonneg_of_sq_le_sq hℓ.le
    rw [← sq, ← sq]
    calc
      (16 * D * (L.sqrt : ℝ)) ^ 2 = (16 * D) ^ 2 * (L.sqrt : ℝ) ^ 2 := by ring
      _ ≤ (16 * D) ^ 2 * (8 * ℓ) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = (8 * (16 * D) ^ 2) * ℓ := by ring
      _ ≤ ℓ ^ 2 := by
        simpa [pow_two] using mul_le_mul_of_nonneg_right hlogbig hℓ.le
  have hsmall : (A.card : ℝ) * ℓ ≤ (X : ℝ) / 16 := by
    calc
      (A.card : ℝ) * ℓ ≤ (D * (L.sqrt : ℝ) * (X : ℝ) / ℓ ^ 2) * ℓ :=
        mul_le_mul_of_nonneg_right hsmall' hℓ.le
      _ = (16 * D * (L.sqrt : ℝ)) * (X : ℝ) / (16 * ℓ) := by
        field_simp [hℓ.ne']
      _ ≤ ℓ * (X : ℝ) / (16 * ℓ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt (Nat.cast_nonneg X)) (by positivity)
      _ = (X : ℝ) / 16 := by field_simp [hℓ.ne']
  have hcard : A.card + B.card = X.primeCounting - 1 := by
    simpa [A, B, I] using Finset.card_filter_add_card_filter_not
      (s := I) (fun i => gap i ≤ L)
  have hcardR : (A.card : ℝ) + (B.card : ℝ) = ((X.primeCounting - 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  change (X : ℝ) / 4 ≤ ((X.primeCounting - 1 : ℕ) : ℝ) * ℓ at hXlo
  rw [← hcardR, add_mul] at hXlo
  linarith [show (0 : ℝ) < X by positivity]

end

end OeisA358200Proof

open OeisA358200Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a358200.main := by
  intro N
  by_contra! h
  obtain ⟨S, hS⟩ := ratios_finite_of_bounded h
  obtain ⟨K, hK⟩ := gap_smooth_of_finite_ratios S hS
  exact gaps_not_all_smooth K hK

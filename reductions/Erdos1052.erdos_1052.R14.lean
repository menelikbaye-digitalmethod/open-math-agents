import FormalConjectures.ErdosProblems.«1052»
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity

/-!
# Residual prime factors of a unitary perfect number

Write n = 2^a (2^a+1) T, where a is the exponent of two. The odd integer T
is the product of the odd parts of 1+p^e over the odd prime powers dividing n exactly.
Write R for the prime divisors of T. The product of the odd parts contributed by primes
outside R is at most the product of the dyadic parts contributed by primes in R.
Every odd prime outside R except possibly 3 contributes an odd part greater than one.
Consequently the number of distinct prime factors of n is at most
2 + |R| + the sum of the dyadic valuations of 1+r^e for r in R.
Each external prime divides 2^a+1, so its component sum has dyadic valuation
at most two. This gives a+1 at most two plus three times that same sum over R.

The two remaining questions bound |R| and, for r in R occurring to odd exponent in n,
the dyadic valuation of r + 1. Finiteness holds unconditionally for each fixed pair of bounds.
In particular each fixed bound on the prime divisors of T gives a finite class.

Credit for the classical product and fixed-rank finiteness proofs goes to
M. V. Subbarao and L. J. Warren and the Lean formalization by @adammcarter in R1.
The evenness argument follows @adammcarter in R1.H2.R1.H1.R1. The quadratic
reciprocity argument for primes congruent to seven modulo eight follows
R2.H2.R1.H3.R2.H1.R1. The two valuation formulas follow the proofs in
R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R3. The residual product and rank estimates
in this reduction are due to @peters.
-/

namespace OMA.R_Erdos1052_erdos_1052_R14

-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

-- For every k and every real r there are only finitely many k-element sets T of positive
-- naturals with prod over q in T of (1 + 1/q) equal to r.
theorem finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne with hm
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q hq => by positivity) (fun q hq => ?_)
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hpos q hq
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset (Set.finite_empty) ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q hq => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

-- Subbarao-Warren 1966, Theorem 4: for each fixed k, only finitely many unitary perfect
-- numbers have exactly k distinct prime factors.
theorem finite_card_primeFactors (k : ℕ) :
    {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  refine ((finite_finsets_prod_one_add_inv k 2).image (fun T => ∏ q ∈ T, q)).subset ?_
  rintro n ⟨h, hk⟩
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  have hn0 : n ≠ 0 := hpos.ne'
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
    intro p hp p' hp' heq
    have e1 := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    have e2 := Nat.primeFactors_prime_pow (hexp p' hp').ne' (Nat.prime_of_mem_primeFactors hp')
    simp only at heq
    rw [heq, e2] at e1
    exact (Finset.singleton_inj.mp e1).symm
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := prod_primeFactors_pow_self hn0
  have hR : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) = n := by exact_mod_cast hself
  have hS : ∏ p ∈ n.primeFactors, ((1 : ℝ) + (p : ℝ) ^ n.factorization p) = 2 * n := by
    rw [sum_udiv_eq_prod hn0] at hs
    exact_mod_cast hs
  have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hk]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    have : ∀ p ∈ n.primeFactors, (1 + (((p ^ n.factorization p : ℕ)) : ℝ)⁻¹) =
        ((1 : ℝ) + (p : ℝ) ^ n.factorization p) / ((p : ℝ) ^ n.factorization p) := by
      intro p hp
      have : (0 : ℝ) < (p : ℝ) ^ n.factorization p := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl this, Finset.prod_div_distrib, hS, hR]
    field_simp
  · show ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n
    rw [Finset.prod_image hinj, hself]

-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs


theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun e => h2 (e ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    have := (hpo.pow (n := n.factorization p)).add_one
    rw [add_comm]
    exact even_iff_two_dvd.mp this
  have h2k : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans h2k
    norm_num at h4
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with hc | hc
  · have h0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hself := prod_primeFactors_pow_self hn0
    rw [h0, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hprod hself
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp

theorem not_seed_of_seven {r : ℕ} (hr : r.Prime) (h7 : r % 8 = 7) (a : ℕ) :
    ¬ r ∣ 2^a + 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p := r) (by omega)).2 (Or.inr h7)
  intro hd
  have hz : (2 : ZMod r)^a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ r).mpr hd
  have he : (2 : ZMod r)^a = -1 := by linear_combination hz
  have hn := hs.pow a
  rw [he] at hn
  have := ZMod.exists_sq_eq_neg_one_iff.mp hn
  omega

theorem odd_power_valuation {p e : ℕ} (hp : Odd p) (he : Odd e) :
    padicValNat 2 (p ^ e + 1) = padicValNat 2 (p + 1) := by
  have hpn : ¬ (2 : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast hp.not_two_dvd_nat
  have hen : ¬ (2 : ℤ) ∣ (e : ℤ) := by
    exact_mod_cast he.not_two_dvd_nat
  have hsum : (2 : ℤ) ∣ (p : ℤ) - (-1) := by
    simpa using (show (2 : ℤ) ∣ ((p + 1 : ℕ) : ℤ) by
      exact_mod_cast hp.add_one.two_dvd)
  have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two hsum hpn hen
  have hcast : emultiplicity (2 : ℕ) (p ^ e + 1) =
      emultiplicity (2 : ℕ) (p + 1) := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
    simpa [he.neg_pow] using h
  have hleft : p ^ e + 1 ≠ 0 := by omega
  have hright : p + 1 ≠ 0 := by omega
  rw [← padicValNat_eq_emultiplicity hleft,
    ← padicValNat_eq_emultiplicity hright] at hcast
  exact_mod_cast hcast

theorem even_power_valuation {p e : ℕ} (hp : Odd p) (he : Even e) :
    padicValNat 2 (p ^ e + 1) = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hsq : (p ^ k) ^ 2 % 4 = 1 := by
    exact_mod_cast Int.sq_mod_four_eq_one_of_odd
      (show Odd ((p ^ k : ℕ) : ℤ) by exact_mod_cast hp.pow)
  have hmod : (p ^ (k + k) + 1) % 4 = 2 := by
    rw [show k + k = k * 2 by omega, pow_mul, Nat.add_mod, hsq]
  have h0 : p ^ (k + k) + 1 ≠ 0 := by omega
  have hlo : 1 ≤ padicValNat 2 (p ^ (k + k) + 1) :=
    (padicValNat_dvd_iff_le h0).mp (by simpa using hp.pow.add_one.two_dvd)
  have hhi : ¬ 2 ≤ padicValNat 2 (p ^ (k + k) + 1) := by
    intro h
    have hd : 4 ∣ p ^ (k + k) + 1 := (padicValNat_dvd_iff_le h0).mpr h
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  omega

private lemma shifted_pos (n p : ℕ) : 0 < ordCompl[2] (1 + p ^ n.factorization p) :=
  Nat.ordCompl_pos 2 (by omega)

private lemma residual_pos (n : ℕ) : 0 < (∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p ^ n.factorization p)) :=
  Finset.prod_pos (fun p _ => shifted_pos n p)

private lemma oddpart_prod (P : Finset ℕ) (f : ℕ → ℕ) :
    ordCompl[2] (∏ p ∈ P, f p) = ∏ p ∈ P, ordCompl[2] (f p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih => rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.ordCompl_mul, ih]

private lemma two_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩

private lemma exp_pos {n p : ℕ} (h : p ∈ n.primeFactors) : 0 < n.factorization p := by
  have hm : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)

lemma oddpart_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (2 ^ n.factorization 2 + 1) *
      (∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p ^ n.factorization p)) = ordCompl[2] n := by
  have h := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ (two_mem hn)] at h
  have hh := congrArg (fun x : ℕ => ordCompl[2] x) h
  change ordCompl[2] ((1 + 2 ^ n.factorization 2) * _) = ordCompl[2] (2 * n) at hh
  rw [Nat.ordCompl_mul, Nat.ordCompl_mul, oddpart_prod] at hh
  have hpow2 : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (exp_pos (two_mem hn)).ne'
  have hseed : ordCompl[2] (1 + 2 ^ n.factorization 2) = 1 + 2 ^ n.factorization 2 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by omega))
  have h2 : ordCompl[2] 2 = 1 := by
    simpa only [pow_one] using Nat.ordCompl_self_pow Nat.prime_two (k := 1)
  rw [hseed, h2, one_mul] at hh
  simpa only [Nat.add_comm] using hh

lemma quotient_identity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p ^ n.factorization p)) =
      ordCompl[2] n / (2 ^ n.factorization 2 + 1) := by
  rw [← oddpart_balance hn, Nat.mul_div_cancel_left]
  exact Nat.succ_pos _

private lemma residual_balance {n T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : (∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p ^ n.factorization p)) = T) :
    (2 ^ n.factorization 2 + 1) * T = ordCompl[2] n := ht ▸ oddpart_balance hn

lemma residual_dvd_oddpart {n T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : (∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p ^ n.factorization p)) = T) : T ∣ ordCompl[2] n :=
  (residual_balance hn ht) ▸ dvd_mul_left _ _

/-- All primes of the residual occur in the odd part of the original number. -/
lemma residual_subset {n T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : (∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p ^ n.factorization p)) = T) :
    T.primeFactors ⊆ n.primeFactors.erase 2 := by
  have htm : T ∣ ordCompl[2] n := residual_dvd_oddpart hn ht
  intro p hp
  have hpd := (Nat.dvd_of_mem_primeFactors hp).trans htm
  have hp2 : p ≠ 2 := fun h => (Nat.not_dvd_ordCompl Nat.prime_two hn.2.ne') (h ▸ hpd)
  exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    hpd.trans (Nat.ordCompl_dvd n 2), hn.2.ne'⟩⟩

/-- An external prime must divide the factor supplied by the power of two. -/
lemma seed_of_external {n T p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : (∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p ^ n.factorization p)) = T)
    (hp : p ∈ n.primeFactors.erase 2) (hout : p ∉ T.primeFactors) :
    p ∣ 2 ^ n.factorization 2 + 1 := by
  obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hpn
  have hpd := Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_of_mem_primeFactors hpn)
    (hpr.odd_of_ne_two hp2).not_two_dvd_nat
  rw [← residual_balance hn ht] at hpd
  apply (hpr.dvd_mul.mp hpd).resolve_right
  intro h
  exact hout (Nat.mem_primeFactors.mpr ⟨hpr, h, ht ▸ (residual_pos n).ne'⟩)

/-- Each external component contributes at most two to the binary valuation. -/
theorem external_two_valuation {n T p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : (∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p ^ n.factorization p)) = T)
    (hp : p ∈ n.primeFactors.erase 2) (hout : p ∉ T.primeFactors) :
    (1 + p ^ n.factorization p).factorization 2 ≤ 2 := by
  have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hodd := hpr.odd_of_ne_two (Finset.mem_erase.mp hp).1
  rw [Nat.factorization_def _ Nat.prime_two, Nat.add_comm]
  rcases Nat.even_or_odd (n.factorization p) with he | he
  · rw [even_power_valuation hodd he]
    decide
  · rw [odd_power_valuation hodd he]
    by_contra! h
    have hd : 2 ^ 3 ∣ p + 1 := (padicValNat_dvd_iff_le (by omega : p + 1 ≠ 0)).mpr (by omega)
    have hz := Nat.mod_eq_zero_of_dvd hd
    exact not_seed_of_seven hpr (by omega) _ (seed_of_external hn ht hp hout)

/-- A prime outside the residual whose component sum is a power of two must be three. -/
lemma external_shift_ne_one {n T p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : (∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p ^ n.factorization p)) = T)
    (hp : p ∈ n.primeFactors.erase 2) (hout : p ∉ T.primeFactors) (h3 : p ≠ 3) :
    ordCompl[2] (1 + p ^ n.factorization p) ≠ 1 := by
  intro h
  have hs := Nat.ordProj_mul_ordCompl_eq_self (1 + p ^ n.factorization p) 2
  change 2 ^ (1+p^n.factorization p).factorization 2 * ordCompl[2] (1+p^n.factorization p) = _ at hs
  rw [h, mul_one] at hs
  have hsmall := Nat.pow_le_pow_right (by decide : 0 < 2) (external_two_valuation hn ht hp hout)
  have hpn := (Finset.mem_erase.mp hp).2
  have hp2 := (Finset.mem_erase.mp hp).1
  have hlo := (Nat.prime_of_mem_primeFactors hpn).two_le
  have hpow := Nat.le_self_pow (exp_pos hpn).ne' p
  omega


/-- The odd parts supplied from outside the residual support fit in the powers of two
supplied by primes inside it. This uses the full multiplicities of the residual. -/
theorem external_product_bound {n T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : (∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p ^ n.factorization p)) = T) :
    (∏ p ∈ (n.primeFactors.erase 2) \ T.primeFactors, ordCompl[2] (1 + p ^ n.factorization p)) ≤
      2 ^ (∑ r ∈ T.primeFactors, (1 + r ^ n.factorization r).factorization 2) := by
  let R := T.primeFactors
  let P := n.primeFactors.erase 2
  let k := fun r : ℕ => (1 + r ^ n.factorization r).factorization 2
  let s := fun p : ℕ => ordCompl[2] (1 + p ^ n.factorization p)
  have htn := (residual_dvd_oddpart hn ht).trans (Nat.ordCompl_dvd n 2)
  have ht0 : T ≠ 0 := by simpa only [ht] using (residual_pos n).ne'
  have hval := (Nat.factorization_le_iff_dvd ht0 hn.2.ne').mpr htn
  have hle : T ≤ ∏ r ∈ R, r ^ n.factorization r := calc
    _ = ∏ r ∈ R, r ^ T.factorization r :=
      Nat.prod_primeFactors_pow_factorization ht0
    _ ≤ _ := Finset.prod_le_prod (by intros; positivity) (fun r hr =>
      Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr).pos (hval r))
  have hmore : (∏ r ∈ R, r ^ n.factorization r) ≤ ∏ r ∈ R, (1 + r ^ n.factorization r) :=
    Finset.prod_le_prod (by intros; positivity) (fun r _ => by omega)
  have hsplit : (∏ r ∈ R, (1 + r ^ n.factorization r)) =
      (2 ^ ∑ r ∈ R, k r) * ∏ r ∈ R, s r := calc
    _ = ∏ r ∈ R, (2 ^ k r * s r) := Finset.prod_congr rfl
      (fun r _ => (Nat.ordProj_mul_ordCompl_eq_self (1 + r ^ n.factorization r) 2).symm)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hfactor : (∏ p ∈ P \ R, s p) * ∏ r ∈ R, s r = T :=
    (Finset.prod_sdiff (f := s) (residual_subset hn ht)).trans ht
  have hpos : 0 < ∏ r ∈ R, s r := Finset.prod_pos (fun r _ => shifted_pos n r)
  exact Nat.le_of_mul_le_mul_right (hfactor.le.trans (hle.trans (hmore.trans hsplit.le))) hpos

/-- Only three can contribute a trivial odd part outside the residual support. -/
theorem residual_rank_bound {n T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : (∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p ^ n.factorization p)) = T) :
    n.primeFactors.card ≤ 2 + T.primeFactors.card +
      ∑ r ∈ T.primeFactors, (1 + r ^ n.factorization r).factorization 2 := by
  let R := T.primeFactors
  let E := n.primeFactors.erase 2 \ R
  have hlower : 2 ^ (E.erase 3).card ≤ ∏ p ∈ E, ordCompl[2] (1 + p ^ n.factorization p) := calc
    _ = ∏ _p ∈ E.erase 3, (2 : ℕ) := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ E.erase 3, ordCompl[2] (1 + p ^ n.factorization p) := by
      apply Finset.prod_le_prod (by intros; decide)
      intro p hp
      obtain ⟨h3, hE⟩ := Finset.mem_erase.mp hp
      obtain ⟨hP, hR⟩ := Finset.mem_sdiff.mp hE
      have hne := external_shift_ne_one hn ht hP hR h3
      have hpos := shifted_pos n p
      omega
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' (Finset.erase_subset 3 E)
      (fun p _ _ => shifted_pos n p)
  have hsize := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hlower.trans (external_product_bound hn ht))
  have hrest : E.card + R.card = (n.primeFactors.erase 2).card :=
    Finset.card_sdiff_add_card_eq_card (residual_subset hn ht)
  have hfull : (n.primeFactors.erase 2).card + 1 = n.primeFactors.card :=
    Finset.card_erase_add_one (two_mem hn)
  have hEc : E.card ≤ (E.erase 3).card + 1 := by
    by_cases h : 3 ∈ E
    · exact (Finset.card_erase_add_one h).symm.le
    · simp [Finset.erase_eq_of_notMem h]
  change n.primeFactors.card ≤ 2 + R.card +
    ∑ r ∈ R, (1 + r ^ n.factorization r).factorization 2
  rw [← hfull, ← hrest]
  change (E.erase 3).card ≤ ∑ r ∈ R, (1 + r ^ n.factorization r).factorization 2 at hsize
  omega

/-- Additivity of the binary valuation in the unitary divisor identity. -/
lemma dyadic_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      n.factorization 2 + 1 := by
  have h := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ (two_mem hn)] at h
  have hv := congrArg (fun x : ℕ => x.factorization 2) h
  have hprod : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hpow := dvd_pow_self 2 (exp_pos (two_mem hn)).ne'
  have hzero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  simp only [Nat.factorization_mul (by positivity : 1 + 2 ^ n.factorization 2 ≠ 0) hprod,
    Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply, hzero, zero_add,
    Nat.factorization_prod (fun p _ => by positivity : ∀ p ∈ n.primeFactors.erase 2, 1 + p ^ n.factorization p ≠ 0),
    Finsupp.finsetSum_apply, Nat.prime_two.factorization_self] at hv
  omega

/-- At least one third of the binary valuation, up to an additive constant,
comes from components indexed by residual primes. -/
theorem residual_dyadic_bound {n T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : (∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p ^ n.factorization p)) = T) :
    n.factorization 2 + 1 ≤ 2 + 3 *
      ∑ r ∈ T.primeFactors, (1 + r ^ n.factorization r).factorization 2 := by
  let R := T.primeFactors
  let E := n.primeFactors.erase 2 \ R
  let k := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  have hrest : E.card + R.card = (n.primeFactors.erase 2).card :=
    Finset.card_sdiff_add_card_eq_card (residual_subset hn ht)
  have hfull : (n.primeFactors.erase 2).card + 1 = n.primeFactors.card :=
    Finset.card_erase_add_one (two_mem hn)
  have hrank : n.primeFactors.card ≤ 2 + R.card + ∑ r ∈ R, k r := residual_rank_bound hn ht
  have hEk : (∑ p ∈ E, k p) ≤ E.card * 2 := calc
    _ ≤ ∑ _p ∈ E, 2 := Finset.sum_le_sum (fun p hp =>
      external_two_valuation hn ht (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2)
    _ = _ := by simp
  have hbudget : (∑ p ∈ E, k p) + ∑ r ∈ R, k r = n.factorization 2 + 1 :=
    (Finset.sum_sdiff (f := k) (residual_subset hn ht)).trans (dyadic_balance hn)
  change n.factorization 2 + 1 ≤ 2 + 3 * ∑ r ∈ R, k r
  omega


private lemma rank_of_bounds {n T K L : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : (∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p ^ n.factorization p)) = T)
    (hK : T.primeFactors.card ≤ K)
    (hL : ∀ r ∈ T.primeFactors, Odd (n.factorization r) → padicValNat 2 (r + 1) ≤ L) :
    n.primeFactors.card ≤ 2 + K + K * max 1 L := by
  have hsum : (∑ r ∈ T.primeFactors, (1 + r ^ n.factorization r).factorization 2) ≤
      ∑ _r ∈ T.primeFactors, max 1 L := by
    apply Finset.sum_le_sum
    intro r hr
    have hrr := Nat.prime_of_mem_primeFactors hr
    have hro := hrr.odd_of_ne_two (Finset.mem_erase.mp (residual_subset hn ht hr)).1
    rw [Nat.factorization_def _ Nat.prime_two, Nat.add_comm]
    rcases Nat.even_or_odd (n.factorization r) with he | he
    · rw [even_power_valuation hro he]
      exact le_max_left _ _
    · rw [odd_power_valuation hro he]
      exact (hL r hr he).trans (le_max_right _ _)
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  exact (residual_rank_bound hn ht).trans (Nat.add_le_add (by omega)
    (hsum.trans (Nat.mul_le_mul_right (max 1 L) hK)))

/-- Fixed bounds on the number of residual primes and their indicated valuations give a finite class. -/
theorem finite_of_residual_bounds (K L : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
      (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors.card ≤ K ∧
      ∀ r ∈ (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors,
        Odd (n.factorization r) → padicValNat 2 (r + 1) ≤ L}.Finite := by
  apply ((Set.finite_Iic (2 + K + K * max 1 L)).biUnion
    (fun k _ => finite_card_primeFactors k)).subset
  rintro n ⟨hn, hK, hL⟩
  have hrank := rank_of_bounds hn (quotient_identity hn) hK hL
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, Set.mem_Iic.mpr hrank, hn, rfl⟩

/-- Fixing an upper bound on the residual primes alone gives a finite class. -/
theorem finite_smooth_residual (B : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
      ∀ r ∈ (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors, r ≤ B}.Finite := by
  apply (finite_of_residual_bounds (B + 1) (B + 1)).subset
  rintro n ⟨hn, hB⟩
  have hsub : (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors ⊆ Finset.range (B + 1) :=
    fun r hr => Finset.mem_range.mpr (Nat.lt_succ_of_le (hB r hr))
  refine ⟨hn, by simpa using Finset.card_le_card hsub, ?_⟩
  intro r hr _
  have hp : 2 ^ padicValNat 2 (r + 1) ≤ r + 1 := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (r + 1) 2)
  exact (Nat.le_of_lt (Nat.lt_two_pow_self)).trans (hp.trans (Nat.add_le_add_right (hB r hr) 1))

/-- The number of distinct prime divisors of the residual is uniformly bounded. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors.card ≤ K

/-- The dyadic valuation of r + 1 is uniformly bounded at residual primes
whose exponent in the full number is odd. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ r ∈ (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors,
      Odd (n.factorization r) → padicValNat 2 (r + 1) ≤ L

theorem main : H1 → H2 → type_of% @Erdos1052.erdos_1052 := by
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  apply (finite_of_residual_bounds K L).subset
  intro n hn
  exact ⟨hn, hK n hn, hL n hn⟩

end OMA.R_Erdos1052_erdos_1052_R14

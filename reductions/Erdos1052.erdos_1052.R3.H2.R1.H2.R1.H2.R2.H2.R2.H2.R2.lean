import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2

/-!
# Odd prime factors occurring exactly once

For an odd prime occurring exactly once, let its gain be the ratio of
`1 + 1/p` to `1 + 1/p²`. The product of the square factors over any finite
set of odd primes is at most `5/4`. To see this, include the factors at
3, 5 and 7 and telescope the remaining odd integers starting at 11.

If the exponent of 2 is at least six, the product formula for unitary
perfect numbers then forces the combined gain to exceed `63/40`. A tail
of at most `126/125` leaves gain greater than `25/16` among primes up
to the cutoff. There are finitely many such sets. The two open steps
ask for the uniform tail estimate and a bound for each fixed set with
gain greater than `25/16`.
-/

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R2

-- Unitary divisor product formula from the project reduction by @adammcarter.
-- Membership in the set of all unitary divisors of n (n itself included).
private theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private theorem proper_eq_erase (n : ℕ) :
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

private theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
private theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

private theorem factorization_of_mem_udiv {n d : ℕ}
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

private theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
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

private theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
private theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

private theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm


open Finset

private theorem envelope_anti {k j : ℕ} (hk : 3 ≤ k) (hkj : k ≤ j) :
    (1 + 1 / (2*(j : ℚ)-3)) ≤ (1 + 1 / (2*(k : ℚ)-3)) := by
  have hk' : (3:ℚ) ≤ k := by exact_mod_cast hk
  have hkj' : (k:ℚ) ≤ j := by exact_mod_cast hkj
  gcongr; linarith

private theorem envelope_step {k : ℕ} (hk : 3 ≤ k) :
    (1 + 1 / (k : ℚ)^2) * (1 + 1 / (2*((k+2 : ℕ) : ℚ)-3)) ≤ (1 + 1 / (2*(k : ℚ)-3)) := by
  have h : (3:ℚ) ≤ k := by exact_mod_cast hk
  push_cast
  have h1 : (0:ℚ) < k := by linarith
  have h2 : 0 < 2*((k:ℚ)+2)-3 := by linarith
  have h3 : 0 < 2*(k:ℚ)-3 := by linarith
  have h4 : 0 < (k:ℚ)*2-3 := by linarith
  field_simp [h4.ne', h3.ne']
  nlinarith

private theorem tail_squares (s : Finset ℕ) : ∀ k : ℕ, 3 ≤ k →
    (∀ p ∈ s, k ≤ p ∧ Odd p) → ∏ p ∈ s, (1 + 1 / (p : ℚ)^2) ≤ (1 + 1 / (2*(k : ℚ)-3)) := by
  induction s using Finset.induction_on_min with
  | empty =>
    intro k hk _
    have h : (3:ℚ) ≤ k := by exact_mod_cast hk
    simp only [Finset.prod_empty, le_add_iff_nonneg_right]
    exact div_nonneg (by norm_num) (by linarith)
  | insert a s hmin ih =>
    intro k hk hs
    obtain ⟨hka, ha⟩ := hs a (mem_insert_self ..)
    have htail := ih (a+2) (by omega) (by
      intro p hp
      obtain ⟨_, hpo⟩ := hs p (mem_insert_of_mem hp)
      refine ⟨?_, hpo⟩
      have hlt := hmin p hp
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hpo
      omega)
    rw [prod_insert (fun h => (lt_irrefl a) (hmin a h))]
    exact (mul_le_mul_of_nonneg_left htail (by positivity)).trans
      ((envelope_step (by omega)).trans (envelope_anti hk hka))

/-- A uniform rational majorant for the square contributions of all odd primes. -/
theorem square_product_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2) :
    ∏ p ∈ s, (1 + 1 / (p : ℚ)^2) ≤ 5/4 := by
  let t := s.filter fun p => 11 ≤ p
  let u : Finset ℕ := {3,5,7}
  have hsub : s ⊆ u ∪ t := by
    intro p hp
    obtain ⟨hpr, hn⟩ := hs p hp
    by_cases h : 11 ≤ p
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
    · apply mem_union_left
      have : p ≤ 10 := by omega
      interval_cases p <;> norm_num [u] at *
  have hdis : Disjoint u t := by
    apply Finset.disjoint_left.mpr
    intro p hp ht
    have h := (mem_filter.mp ht).2
    simp [u] at hp
    rcases hp with rfl | rfl | rfl <;> omega
  have htail := tail_squares t 11 (by decide) (by
    intro p hp
    obtain ⟨hm,hl⟩ := mem_filter.mp hp
    exact ⟨hl,(hs p hm).1.odd_of_ne_two (hs p hm).2⟩)
  calc
    _ ≤ ∏ p ∈ u ∪ t, (1 + 1 / (p : ℚ)^2) := by
      apply prod_le_prod_of_subset_of_one_le hsub
      · intro p _; positivity
      · intro p _ _
        exact le_add_of_nonneg_right (by positivity)
    _ = (∏ p ∈ u, (1 + 1 / (p : ℚ)^2)) * ∏ p ∈ t, (1 + 1 / (p : ℚ)^2) := prod_union hdis
    _ ≤ (∏ p ∈ u, (1 + 1 / (p : ℚ)^2)) * (1 + 1 / (2*(11 : ℚ)-3)) := by
      apply mul_le_mul_of_nonneg_left htail
      apply prod_nonneg; intro p _; positivity
    _ ≤ 5/4 := by norm_num [u]

private theorem component_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)^n.factorization p) = 2 := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hS : ∏ p ∈ n.primeFactors, (1 + (p : ℚ)^n.factorization p) = 2 * n := by
    exact_mod_cast hsum
  have hR : ∏ p ∈ n.primeFactors, (p : ℚ)^n.factorization p = n := by
    exact_mod_cast prod_primeFactors_pow_self hpos.ne'
  have h0 : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ)^n.factorization p) / (p : ℚ)^n.factorization p) := by
      apply prod_congr rfl
      intro p hp
      have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      field_simp
      ring
    _ = 2 := by rw [prod_div_distrib, hS, hR]; field_simp

private theorem component_bound {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (1 + 1 / (p : ℚ)^n.factorization p) ≤ (1 + 1 / (p : ℚ)^2) * (if n.factorization p = 1 then ((1 + 1 / (p : ℚ)) / (1 + 1 / (p : ℚ)^2)) else 1) := by
  have hp1 : (1:ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  have hs : 0 < (1 + 1 / (p : ℚ)^2) := by positivity
  by_cases he : n.factorization p = 1
  · simp only [he, if_true, pow_one]
    rw [mul_comm ((1 + 1 / (p : ℚ)^2)), div_mul_cancel₀ _ hs.ne']
  · have hpos : 0 < n.factorization p := by
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
    simp only [if_neg he, mul_one, add_le_add_iff_left]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ hp1 (by omega)

theorem simple_gain_lower {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 6 ≤ padicValNat 2 n) :
    (63/40 : ℚ) < ∏ p ∈ ((n.primeFactors.erase 2).filter fun p => n.factorization p = 1),
      (1 + 1 / (p : ℚ)) / (1 + 1 / (p : ℚ)^2) := by
  let squareFactor (p : ℕ) := (1 + 1 / (p : ℚ)^2)
  let gain (p : ℕ) := (1 + 1 / (p : ℚ)) / squareFactor p
  let component (n p : ℕ) := (1 + 1 / (p : ℚ)^n.factorization p)
  let simplePrimes (n : ℕ) := ((n.primeFactors.erase 2).filter fun p => n.factorization p = 1)
  let s := n.primeFactors.erase 2
  have he : 6 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have hmem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h2 : component n 2 ≤ 65/64 := by
    have hx : (2:ℚ)^6 ≤ 2^n.factorization 2 := pow_le_pow_right₀ (by norm_num) he
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 2^6) hx
    dsimp [component]
    norm_num at h ⊢; linarith
  have hprod : ∏ p ∈ s, component n p ≤ (∏ p ∈ s, squareFactor p) * ∏ p ∈ simplePrimes n, gain p := by
    dsimp only [simplePrimes]
    rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
    exact prod_le_prod (fun p _ => by dsimp [component]; positivity)
      (fun p hp => component_bound (mem_of_mem_erase hp))
  have hsq : (∏ p ∈ s, squareFactor p) ≤ 5/4 := square_product_bound s (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp), (mem_erase.mp hp).1⟩)
  have hg : 0 ≤ ∏ p ∈ simplePrimes n, gain p := by
    apply prod_nonneg; intro p _; dsimp [gain, squareFactor]; positivity
  have hc : 0 ≤ component n 2 := by dsimp [component]; positivity
  have hbal : component n 2 * (∏ p ∈ s, component n p) = 2 :=
    (mul_prod_erase _ _ hmem).trans (component_product hn)
  have hle := calc
    (2:ℚ) = component n 2 * (∏ p ∈ s, component n p) := hbal.symm
    _ ≤ component n 2 * ((5/4) * ∏ p ∈ simplePrimes n, gain p) :=
      mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul_of_nonneg_right hsq hg)) hc
    _ ≤ (65/64) * ((5/4) * ∏ p ∈ simplePrimes n, gain p) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
  change (63/40 : ℚ) < ∏ p ∈ simplePrimes n, gain p
  linarith

/-- The contribution from large simple primes is uniformly small at one fixed cutoff. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ≤ n.primeFactors.card →
    6 ≤ padicValNat 2 n →
    (∏ p ∈ ((n.primeFactors.erase 2).filter fun p => n.factorization p = 1).filter (B < ·),
      (1 + 1 / (p : ℚ)) / (1 + 1 / (p : ℚ)^2)) ≤ 126/125

/-- For each fixed set of simple primes with sufficiently large combined gain,
the exponents of two are bounded on its extensions. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, (25/16 : ℚ) < ∏ p ∈ S, ((1 + 1 / (p : ℚ)) / (1 + 1 / (p : ℚ)^2)) → ∃ A : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ≤ n.primeFactors.card →
      (∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  rintro ⟨B,hB⟩ h
  classical
  let gain (p : ℕ) := ((1 + 1 / (p : ℚ)) / (1 + 1 / (p : ℚ)^2))
  let simplePrimes (n : ℕ) := ((n.primeFactors.erase 2).filter fun p => n.factorization p = 1)
  let bound (S : Finset ℕ) := if hg : (25/16 : ℚ) < ∏ p ∈ S, gain p then (h S hg).choose else 0
  let candidates := (range (B+1)).powerset
  refine ⟨max 5 (candidates.sup bound), ?_⟩
  intro n hn hc
  by_cases ha : 6 ≤ padicValNat 2 n
  · let S := (simplePrimes n).filter (· ≤ B)
    have hsplit : (∏ p ∈ S, gain p) * (∏ p ∈ (simplePrimes n).filter (B < ·), gain p) =
        ∏ p ∈ simplePrimes n, gain p := by
      simpa [S, not_le] using prod_filter_mul_prod_filter_not (simplePrimes n) (· ≤ B) gain
    have hloc : (25/16 : ℚ) < ∏ p ∈ S, gain p := by
      by_contra! hbad
      have hh := mul_le_mul hbad (hB n hn hc ha) (by
        apply prod_nonneg; intro p _; positivity) (by norm_num)
      change (∏ p ∈ S, gain p) * (∏ p ∈ (simplePrimes n).filter (B < ·), gain p) ≤ _ at hh
      rw [hsplit] at hh
      rw [show (25/16 : ℚ) * (126/125) = 63/40 by norm_num] at hh
      exact (not_lt_of_ge hh) (simple_gain_lower hn ha)
    have hm : S ∈ candidates := by
      apply mem_powerset.mpr
      intro p hp
      exact mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
    have hsimple (p : ℕ) (hp : p ∈ S) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := by
      obtain ⟨hm, he⟩ := mem_filter.mp (mem_filter.mp hp).1
      exact ⟨mem_of_mem_erase hm, (mem_erase.mp hm).1, he⟩
    have hA : padicValNat 2 n ≤ bound S := by
      simpa [bound, hloc] using (h S hloc).choose_spec n hn hc hsimple
    exact (hA.trans (le_sup (f := bound) hm)).trans (le_max_right ..)
  · exact (show padicValNat 2 n ≤ 5 by omega).trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R2

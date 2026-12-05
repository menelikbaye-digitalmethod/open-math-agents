import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1

/-!
Remove the possible factor `11 ^ 2` from the complement of 36. If it
occurs, the coefficient of the remaining ratio is 12103 on the sigma side
and 12200 on the unitary sigma side. Every remaining prime is at least 127.

The unitary divisor and factorization lemmas below are adapted from the
parent reduction by galkatz373, with the unitary split credited to
desenyon and PanPapag there.
-/

namespace OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H2_R1

open OeisA63880
open scoped ArithmeticFunction.sigma

private theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m * q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d * t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b * t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d * b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      exact Or.inl ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hd0] using (Nat.coprime_mul_iff_right.1 hcd).2⟩
  · rintro (⟨⟨⟨t, rfl⟩, -⟩, hcd⟩ | ⟨b, ⟨⟨⟨t, rfl⟩, -⟩, hcd⟩, rfl⟩)
    · have hd := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hd] at hcd
      refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right d t) q, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
      exact hcd.mul_right (Nat.coprime_mul_iff_right.1 hc).1.symm
    · have hb := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hb] at hcd
      refine ⟨⟨mul_dvd_mul (dvd_mul_right b t) dvd_rfl, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_right_comm b t q, Nat.mul_div_cancel_left _ (Nat.mul_pos hb hq0)]
      exact hcd.mul_left (Nat.coprime_mul_iff_right.1 hc).2

private theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m * q) = usigma m * (q + 1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b * q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

private theorem usigma_le_sigma (m : ℕ) : usigma m ≤ σ 1 m := by
  rw [usigma, ArithmeticFunction.sigma_apply]
  have hsub : unitaryDivisors m ⊆ m.divisors := Finset.filter_subset _ _
  calc ∑ d ∈ unitaryDivisors m, d
      ≤ ∑ d ∈ m.divisors, d := Finset.sum_le_sum_of_subset hsub
    _ = ∑ d ∈ m.divisors, d ^ 1 := by simp

private theorem usigma_pos {m : ℕ} (hm : 0 < m) : 0 < usigma m := by
  unfold usigma
  have h1 : 1 ∈ unitaryDivisors m := by
    simp [unitaryDivisors, hm.ne']
  exact lt_of_lt_of_le Nat.zero_lt_one (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h1)

private theorem peel {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (he : m.factorization p ≠ 0) :
    σ 1 m = σ 1 (p ^ m.factorization p) * σ 1 (m / p ^ m.factorization p) ∧
    usigma m = (p ^ m.factorization p + 1) * usigma (m / p ^ m.factorization p) := by
  have hdvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
  have hcop : (p ^ m.factorization p).Coprime (m / p ^ m.factorization p) :=
    (Nat.coprime_ordCompl hp hm).pow_left _
  have hpos : 0 < m / p ^ m.factorization p := Nat.ordCompl_pos p hm
  have hpp : IsPrimePow (p ^ m.factorization p) :=
    (isPrimePow_nat_iff _).2 ⟨p, m.factorization p, hp, Nat.pos_of_ne_zero he, rfl⟩
  have hmul : p ^ m.factorization p * (m / p ^ m.factorization p) = m := Nat.mul_div_cancel' hdvd
  constructor
  · conv_lhs => rw [← hmul]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  · conv_lhs => rw [← hmul, mul_comm]
    rw [unitarySum hpos hpp hcop, mul_comm]

private theorem ordCompl_powerful {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpow : n.Powerful) :
    (n / p ^ n.factorization p).Powerful := by
  intro r hr
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hne : r ≠ p := by
    intro h
    subst h
    have hcop := Nat.coprime_ordCompl hrp hn
    exact hrp.not_dvd_one (Nat.dvd_gcd dvd_rfl hrd |>.trans (by rw [hcop]))
  have hm0 : n / p ^ n.factorization p ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  have hrn : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hrp, hrd.trans (Nat.ordCompl_dvd n p), hn⟩
  have h2 : 2 ≤ n.factorization r := (hrp.pow_dvd_iff_le_factorization hn).1 (hpow r hrn)
  have hfac : (n / p ^ n.factorization p).factorization r = n.factorization r := by
    rw [Nat.factorization_ordCompl n p, Finsupp.erase_ne hne]
  exact (hrp.pow_dvd_iff_le_factorization hm0).2 (hfac ▸ h2)

private theorem ordCompl_card {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpd : p ∣ n) :
    (n / p ^ n.factorization p).primeFactors.card + 1 = n.primeFactors.card := by
  have he : n.factorization p ≠ 0 := (hp.factorization_pos_of_dvd hn hpd).ne'
  have hm0 : n / p ^ n.factorization p ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  have hmul : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hnotmem : p ∉ (n / p ^ n.factorization p).primeFactors := by
    intro hm
    have hpd' := Nat.dvd_of_mem_primeFactors hm
    have hcop := Nat.coprime_ordCompl hp hn
    exact hp.not_dvd_one (Nat.dvd_gcd dvd_rfl hpd' |>.trans (by rw [hcop]))
  have hpf : n.primeFactors = insert p (n / p ^ n.factorization p).primeFactors := by
    conv_lhs => rw [← hmul]
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hm0,
      Nat.primeFactors_pow p he, hp.primeFactors]
    simp
  rw [hpf, Finset.card_insert_of_notMem hnotmem]

private theorem minPrimeOfRatio {u p : ℕ} (hu : 0 < u) (hodd : Odd u)
    (hpow : u.Powerful) (heq : 12103 * σ 1 u = 12200 * usigma u)
    (hp : p ∈ u.primeFactors) : 127 ≤ p := by
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have he : 2 ≤ u.factorization p :=
    (hpprime.pow_dvd_iff_le_factorization hu.ne').1 (hpow p hp)
  obtain ⟨hs, hunitary⟩ := peel hu.ne' hpprime (by omega)
  let r := u / p ^ u.factorization p
  have hr : 0 < usigma r := usigma_pos (Nat.ordCompl_pos p hu.ne')
  change σ 1 u = σ 1 (p ^ u.factorization p) * σ 1 r at hs
  change usigma u = (p ^ u.factorization p + 1) * usigma r at hunitary
  rw [hs, hunitary] at heq
  have hm : 12103 * σ 1 (p ^ u.factorization p) ≤ 12200 * (p ^ u.factorization p + 1) := by
    apply Nat.le_of_mul_le_mul_right _ hr
    calc 12103 * σ 1 (p ^ u.factorization p) * usigma r
        ≤ 12103 * σ 1 (p ^ u.factorization p) * σ 1 r :=
          Nat.mul_le_mul_left _ (usigma_le_sigma r)
      _ = 12200 * (p ^ u.factorization p + 1) * usigma r := by
        simpa only [Nat.mul_assoc] using heq
  generalize hex : u.factorization p = e at he hm
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = k + 2 := ⟨e - 2, by omega⟩
  have hlower : 1 + p ^ (k + 1) + p ^ (k + 2) ≤ σ 1 (p ^ (k + 2)) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hpprime,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum : 1 ≤ ∑ i ∈ Finset.range (k + 1), p ^ i := by
      rw [Finset.sum_range_succ', pow_zero]
      omega
    omega
  have hcompare := Nat.mul_le_mul_left 12103 hlower
  have hbound : 12103 * p ^ (k + 1) ≤ 97 * p ^ (k + 2) + 97 := by omega
  rw [pow_succ p (k + 1)] at hbound
  have hp124 : 124 ≤ p := by
    by_contra hsmall
    have h123 : p ≤ 123 := by omega
    have hmul := Nat.mul_le_mul_left (p ^ (k + 1)) h123
    have hpos : 0 < p ^ (k + 1) := pow_pos hpprime.pos _
    omega
  by_contra hsmall
  have hmod := Nat.odd_iff.mp (hodd.of_dvd_nat hpd)
  have hp125 : p = 125 := by omega
  exact (by decide : ¬ Nat.Prime 125) (hp125 ▸ hpprime)

/-- The complement of 36 when every prime factor is at least 13. -/
def H1 : Prop := ∀ t : ℕ, Odd t → t.Powerful → 2 ≤ t.primeFactors.card →
  91 * σ 1 t = 100 * usigma t → (∀ p ∈ t.primeFactors, 13 ≤ p) →
  ((∃ q : ℕ, q.Prime ∧ q ∣ t ∧ t.factorization q % 8 = 7) ∨
   (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ q₁ ∣ t ∧ q₂ ∣ t ∧
     t.factorization q₁ % 4 = 3 ∧ t.factorization q₂ % 4 = 3)) → False

/-- The residual complement after the factor 121 has been removed. -/
def H2 : Prop := ∀ r : ℕ, Odd r → r.Powerful → 1 ≤ r.primeFactors.card →
  12103 * σ 1 r = 12200 * usigma r → (∀ p ∈ r.primeFactors, 127 ≤ p) →
  ((∃ q : ℕ, q.Prime ∧ q ∣ r ∧ r.factorization q % 8 = 7) ∨
   (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ q₁ ∣ r ∧ q₂ ∣ r ∧
     r.factorization q₁ % 4 = 3 ∧ r.factorization q₂ % 4 = 3)) → False

theorem main : H1 → H2 → OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1.H2 := by
  intro withoutEleven withEleven t hodd hpower hcard heq hmin h11bound hvaluation
  have ht0 : t ≠ 0 := by
    have hmod := Nat.odd_iff.mp hodd
    omega
  by_cases h11 : 11 ∣ t
  · have hp11 : Nat.Prime 11 := by decide
    have hmem := Nat.mem_primeFactors.mpr ⟨hp11, h11, ht0⟩
    have he := (hp11.pow_dvd_iff_le_factorization ht0).1 (hpower 11 hmem)
    have he11 : t.factorization 11 = 2 := by omega
    let r := t / 11 ^ t.factorization 11
    have hr0 : 0 < r := Nat.ordCompl_pos 11 ht0
    have hrodd : Odd r := hodd.of_dvd_nat (Nat.ordCompl_dvd t 11)
    have hrpow : r.Powerful := ordCompl_powerful ht0 hp11 hpower
    have hrcard : 1 ≤ r.primeFactors.card := by
      have h := ordCompl_card ht0 hp11 h11
      change r.primeFactors.card + 1 = t.primeFactors.card at h
      omega
    obtain ⟨hs, hu⟩ := peel ht0 hp11 (by omega)
    change σ 1 t = σ 1 (11 ^ t.factorization 11) * σ 1 r at hs
    change usigma t = (11 ^ t.factorization 11 + 1) * usigma r at hu
    have hσ121 : σ 1 (11 ^ 2) = 133 := by decide
    rw [he11, hσ121] at hs
    rw [he11] at hu
    rw [hs, hu] at heq
    have hre : 12103 * σ 1 r = 12200 * usigma r := by
      simpa only [← Nat.mul_assoc, show 91 * 133 = 12103 by decide,
        show 11 ^ 2 + 1 = 122 by decide, show 100 * 122 = 12200 by decide] using heq
    have move {q : ℕ} (hqp : q.Prime) (hqd : q ∣ t) (hqne : q ≠ 11) :
        q ∣ r ∧ r.factorization q = t.factorization q := by
      have hfac : r.factorization q = t.factorization q := by
        change (t / 11 ^ t.factorization 11).factorization q = t.factorization q
        rw [Nat.factorization_ordCompl t 11, Finsupp.erase_ne hqne]
      have hqpow : q ^ 1 ∣ r := (hqp.pow_dvd_iff_le_factorization hr0.ne').2
        (by rw [hfac]; exact hqp.factorization_pos_of_dvd ht0 hqd)
      exact ⟨by simpa using hqpow, hfac⟩
    apply withEleven r hrodd hrpow hrcard hre (fun p hp => minPrimeOfRatio hr0 hrodd hrpow hre hp)
    rcases hvaluation with ⟨q, hqp, hqd, hqv⟩ | ⟨q₁, q₂, hq₁p, hq₂p, hne, hq₁d, hq₂d, hq₁v, hq₂v⟩
    · have hqne : q ≠ 11 := by
        intro heq
        subst q
        omega
      obtain ⟨hqd', hfac⟩ := move hqp hqd hqne
      exact Or.inl ⟨q, hqp, hqd', by rw [hfac]; exact hqv⟩
    · have hq₁ne : q₁ ≠ 11 := by
        intro heq
        subst q₁
        omega
      have hq₂ne : q₂ ≠ 11 := by
        intro heq
        subst q₂
        omega
      obtain ⟨hq₁d', hfac₁⟩ := move hq₁p hq₁d hq₁ne
      obtain ⟨hq₂d', hfac₂⟩ := move hq₂p hq₂d hq₂ne
      exact Or.inr ⟨q₁, q₂, hq₁p, hq₂p, hne, hq₁d', hq₂d',
        by rw [hfac₁]; exact hq₁v, by rw [hfac₂]; exact hq₂v⟩
  · apply withoutEleven t hodd hpower hcard heq _ hvaluation
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hmod := Nat.odd_iff.mp (hodd.of_dvd_nat hpd)
    have hle := hmin p hp
    have hne : p ≠ 11 := fun h => h11 (h ▸ hpd)
    omega

end OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H2_R1

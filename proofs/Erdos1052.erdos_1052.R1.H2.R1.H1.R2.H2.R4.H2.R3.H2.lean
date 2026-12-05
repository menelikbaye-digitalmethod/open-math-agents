import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R4.H2.R3.H2: 2-adic count. The product formula prod (p^e + 1) = 2 n gives
-- v2(n) + 1 = sum_p v2(p^e + 1); every odd p contributes at least 1, and a simple prime p = 3 mod 4 contributes at least 2.
-- Credit: @Whiteoak789

namespace OMA.P_Erdos1052_v2count

-- The lemmas below (through pf) are copied from the merged proof file
-- proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H3.R2.H1.lean (which copies them from the merged root reduction Erdos1052.erdos_1052.R2).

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

-- The product formula for the unitary divisor sum, with the factors written p ^ e + 1.
theorem pf : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  rw [← hsum]
  exact Finset.prod_congr rfl (fun p _ => add_comm _ _)


theorem key : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∉ S)
    (P.filter (fun p => p % 4 = 3)).card + P.card + S.card ≤ n.factorization 2 + 1 := by
  intro n hn S hS P
  have hn0 : n ≠ 0 := hn.2.ne'
  have hne : ∀ p ∈ n.primeFactors, p ^ n.factorization p + 1 ≠ 0 := fun p _ => by omega
  have htot : ∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization 2 =
      n.factorization 2 + 1 := by
    have h1 : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)).factorization 2 =
        ∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization 2 := by
      rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
    rw [← h1, pf n hn, Nat.factorization_mul (by norm_num) hn0]
    simp [Nat.Prime.factorization_self Nat.prime_two, add_comm]
  have hodd : ∀ p ∈ n.primeFactors, p ≠ 2 → 1 ≤ (p ^ n.factorization p + 1).factorization 2 := by
    intro p hp hp2
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpo : Odd p := hpr.odd_of_ne_two hp2
    have h2 : 2 ∣ p ^ n.factorization p + 1 := by
      have : Odd (p ^ n.factorization p) := hpo.pow
      exact (this.add_one).two_dvd
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (hne p hp)).mp h2
  have hS_sub : ∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 := by
    intro p hp
    obtain ⟨hpr, hp2, hdvd⟩ := (hS p).mp hp
    exact ⟨Nat.mem_primeFactors.mpr ⟨hpr, (dvd_pow_self p two_ne_zero).trans hdvd, hn0⟩, hp2⟩
  have hPmem : ∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S := by
    intro p hp
    simpa only [P, Finset.mem_filter] using hp
  have hP_e : ∀ p ∈ P, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpf, hp2, hpS⟩ := hPmem p hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have h1 : 1 ≤ n.factorization p :=
      (hpr.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpf)
    by_contra hne1
    apply hpS
    rw [hS]
    exact ⟨hpr, hp2, (hpr.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
  have hP3 : ∀ p ∈ P, 1 + (if p % 4 = 3 then 1 else 0) ≤
      (p ^ n.factorization p + 1).factorization 2 := by
    intro p hp
    have he := hP_e p hp
    obtain ⟨hpf, hp2, _⟩ := hPmem p hp
    split_ifs with h3
    · have h4 : 2 ^ 2 ∣ p ^ n.factorization p + 1 := by
        rw [he, pow_one]; omega
      have := (Nat.prime_two.pow_dvd_iff_le_factorization (hne p hpf)).mp h4
      omega
    · have := hodd p hpf hp2; omega
  have hdisj : Disjoint P S := by
    rw [Finset.disjoint_left]
    intro p hp hpS
    exact (hPmem p hp).2.2 hpS
  have hsub : P ∪ S ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hPmem p h).1
    · exact (hS_sub p h).1
  have hsumPS : ∑ p ∈ P ∪ S, (p ^ n.factorization p + 1).factorization 2 ≤
      ∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization 2 :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_union hdisj] at hsumPS
  have hPsum : (P.filter (fun p => p % 4 = 3)).card + P.card ≤
      ∑ p ∈ P, (p ^ n.factorization p + 1).factorization 2 := by
    rw [Finset.card_filter, Finset.card_eq_sum_ones P, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have := hP3 p hp
    omega
  have hSsum : S.card ≤ ∑ p ∈ S, (p ^ n.factorization p + 1).factorization 2 := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro p hp
    exact hodd p (hS_sub p hp).1 (hS_sub p hp).2
  omega

end OMA.P_Erdos1052_v2count

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R3.H2 :=
  OMA.P_Erdos1052_v2count.key

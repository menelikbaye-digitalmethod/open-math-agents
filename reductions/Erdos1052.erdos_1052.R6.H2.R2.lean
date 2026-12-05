import OMAReductions.R_Erdos1052_erdos_1052_R6

-- Reduction Erdos1052.erdos_1052.R6.H2.R2 of step Erdos1052.erdos_1052.R6.H2
-- Credit: @Carson1903

/-!
# Graham 3-adic splitting of unitary perfect numbers divisible by 3

Every unitary perfect number `n` satisfies the product identity
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
Whenever `p ≡ 2 (mod 3)` and `n.factorization p` is odd, `3` divides `1 + p ^ n.factorization p`,
so the count of such prime factors of `n` (including `p = 2` when `v_2(n)` is odd) is bounded
above by `n.factorization 3` (`graham_three_adic_count` proved below).

This splits `R6.H2` (`{n | IsUnitaryPerfect n ∧ 3 ∣ n}.Finite`) into three genuine pieces:
* `H1`: Subbarao-Warren finiteness at bounded 2-adic valuation.
* `H2`: uniform 2-adic valuation bound in the simple-3 regime `v_3(n) = 1`, where at most one
  prime `p ≡ 2 (mod 3)` divides `n` to an odd power.
* `H3`: uniform 2-adic valuation bound in the repeated-3 regime `v_3(n) ≥ 2`, carrying Graham's
  3-adic counting inequality.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R2

/-- Subbarao-Warren finiteness: for each cap `A`, only finitely many unitary perfect numbers
divisible by `3` have `padicValNat 2 n ≤ A`. -/
def H1 : Prop :=
  ∀ A : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 3 ∣ n ∧ padicValNat 2 n ≤ A}.Finite

/-- Simple-3 regime: uniform bound on `padicValNat 2 n` when `3 ∥ n`, equipped with Graham's
bound that at most one prime `p ≡ 2 (mod 3)` has odd exponent in `n`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 = 1 →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ 1 →
    padicValNat 2 n ≤ A

/-- Repeated-3 regime: uniform bound on `padicValNat 2 n` when `9 ∣ n`, equipped with Graham's
3-adic counting bound. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ n.factorization 3 →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 →
    padicValNat 2 n ≤ A

lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private lemma factorization_of_mem_udiv {n d : ℕ}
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

private lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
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

private lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

private lemma prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hn0 : n ≠ 0 := hpos.ne'
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hn0), ← proper_eq_erase, hs]
    ring
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn0))
    (fun S hS => ppart_mem_udiv hn0 (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)).symm

/-- Graham's 3-adic counting bound: the number of prime factors `p ≡ 2 (mod 3)` dividing a
unitary perfect number `n` to an odd power is at most `n.factorization 3`. -/
theorem graham_three_adic_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 := by
  let S := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  have h3dvd : ∀ p ∈ S, 3 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨_, hmod, hodd⟩ := Finset.mem_filter.mp hp
    have hd1 : p + 1 ∣ p ^ n.factorization p + 1 := by
      simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow p 1
    have hd2 : 3 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    simpa only [Nat.add_comm 1] using hd2.trans hd1
  have hpow : 3 ^ S.card ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ h3dvd).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hcop : Nat.Coprime (3 ^ S.card) 2 := (by decide : Nat.Coprime 3 2).pow_left S.card
  have hpow_n : 3 ^ S.card ∣ n := hcop.dvd_of_dvd_mul_left hpow
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp hpow_n

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6.H2 := by
  intro hfin hsimple hrep
  obtain ⟨A1, hA1⟩ := hsimple
  obtain ⟨A2, hA2⟩ := hrep
  refine (hfin (max A1 A2)).subset ?_
  rintro n ⟨hn, h3⟩
  refine ⟨hn, h3, ?_⟩
  have hv3 : 1 ≤ n.factorization 3 := Nat.prime_three.factorization_pos_of_dvd hn.2.ne' h3
  have hg := graham_three_adic_count hn
  by_cases he : n.factorization 3 = 1
  · exact (hA1 n hn he (he ▸ hg)).trans (le_max_left A1 A2)
  · exact (hA2 n hn (by omega) hg).trans (le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R6_H2_R2

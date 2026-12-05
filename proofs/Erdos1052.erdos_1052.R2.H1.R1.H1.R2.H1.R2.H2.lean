import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2

/-!
# Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H2

Write `a = 2 ^ k m` with `m` odd (`k = v₂(a) ≥ 1`). Then `2 ^ (2 ^ k) + 1 ∣ (2 ^ (2 ^ k)) ^ m + 1 = 2 ^ a + 1`, which divides `∏_{p ∣ n} (1 + p ^ e_p) = 2 n`; the Fermat number is odd, so its prime divisors are odd prime factors of `n`, and `2 ^ k ≥ 2` gives `2 ^ (2 ^ k) + 1 ≥ 5`.
-/

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2
-- Credit: @SulkBash

namespace Erdos1052R2Lin

open Finset

/-- `∏ (1 + p ^ e_p) = 2 n` for unitary perfect `n` (`sum_udiv_eq_prod`, `sum_udiv_of_isUnitaryPerfect`
of reduction Erdos1052.erdos_1052.R2). -/
lemma prod2n {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
  (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod h.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h).2

lemma split (n : ℕ) : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  simp only [mem_erase, mem_union, mem_filter]
  tauto

lemma disj (n : ℕ) : Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) := by
  rw [disjoint_filter]
  intro p _ h1 h2
  exact h2.2 h1.2

lemma S_sub (n : ℕ) : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ n.primeFactors.erase 2 := by
  rw [split n]
  exact subset_union_left

lemma card_SR (n : ℕ) : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card = (n.primeFactors.erase 2).card := by
  rw [split n, card_union_of_disjoint (disj n)]

lemma two_mem {n : ℕ} (hn0 : n ≠ 0) (ha : 1 ≤ n.factorization 2) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha, hn0⟩

lemma odd_two_pow_add_one {a : ℕ} (ha : 1 ≤ a) : ¬ 2 ∣ 1 + 2 ^ a := by
  have h2d : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  generalize 2 ^ a = w at h2d ⊢
  omega

lemma one_le_v2 {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
    1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  obtain ⟨hp2, hpf⟩ := mem_erase.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpf
  have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
  have hev : 2 ∣ 1 + p ^ n.factorization p := (odd_one.add_odd hodd).two_dvd
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hev

lemma v2_all {n : ℕ} (hn0 : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 = 1 + n.factorization 2 := by
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by positivity
  have hfac : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 := by rw [hprod]
  rw [Nat.factorization_prod hne, Finset.sum_apply', Nat.factorization_mul (by norm_num) hn0,
    Finsupp.add_apply, Nat.prime_two.factorization_self] at hfac
  exact hfac

/-- A unitary perfect number is even. -/
lemma even_n {n : ℕ} (hn0 : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    1 ≤ n.factorization 2 := by
  by_contra ha
  push_neg at ha
  have ha0 : n.factorization 2 = 0 := by omega
  have h2 : 2 ∉ n.primeFactors := by
    intro h
    have := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 (Nat.dvd_of_mem_primeFactors h)
    omega
  have hfac := v2_all hn0 hprod
  rw [ha0] at hfac
  have hge : n.primeFactors.card ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [card_eq_sum_ones]
    refine sum_le_sum (fun p hp => ?_)
    exact one_le_v2 (mem_erase.mpr ⟨fun h => h2 (h ▸ hp), hp⟩)
  have hcard : n.primeFactors.card ≤ 1 := by omega
  have hpp := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  rcases n.primeFactors.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h, prod_empty] at hprod
    omega
  · have hs : n.primeFactors = {p} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => Finset.card_le_one.mp hcard q hq p hp⟩
    rw [hs, prod_singleton] at hprod hpp
    have h1 : n = 1 := by omega
    rw [h1, Nat.primeFactors_one] at hs
    exact absurd hs (Finset.singleton_ne_empty p).symm

/-- `∑_{p odd} v₂(1 + p ^ e_p) = a + 1`. -/
lemma v2_erase {n : ℕ} (hn0 : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (ha : 1 ≤ n.factorization 2) :
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
  have hfac := v2_all hn0 hprod
  rw [← Finset.add_sum_erase _ _ (two_mem hn0 ha),
    Nat.factorization_eq_zero_of_not_dvd (odd_two_pow_add_one ha)] at hfac
  omega

lemma card_erase_le {n : ℕ} (hn0 : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (ha : 1 ≤ n.factorization 2) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  rw [← v2_erase hn0 hprod ha, card_eq_sum_ones]
  exact sum_le_sum (fun p hp => one_le_v2 hp)

lemma prod_S_pow (n : ℕ) : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p = ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
  prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])

lemma prod_S_one_add (n : ℕ) :
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p ^ n.factorization p) = ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) :=
  prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])

lemma n_eq {n : ℕ} (hn0 : n ≠ 0) (h2 : 2 ∈ n.primeFactors) :
    n = 2 ^ n.factorization 2 *
      ((∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
  have h := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  rw [← mul_prod_erase _ _ h2, split, prod_union (disj n), prod_S_pow, mul_comm (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p)] at h
  exact h.symm

lemma prodSR {n : ℕ} (h2 : 2 ∈ n.primeFactors) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q)) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) := by
  rw [← mul_prod_erase _ _ h2, split, prod_union (disj n), prod_S_one_add,
    mul_comm (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)), mul_assoc]

/-- An odd prime dividing a divisor of `2 n` divides `n` and is an odd prime factor. -/
lemma mem_erase_of_dvd {n q m : ℕ} (hn0 : n ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2) (hqm : q ∣ m)
    (hm : m ∣ 2 * n) : q ∈ n.primeFactors.erase 2 := by
  have hq2n := hqm.trans hm
  have hqn : q ∣ n := by
    rcases (Nat.Prime.dvd_mul hq).mp hq2n with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) hq2
    · exact h
  exact mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩⟩

lemma fermat_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2) :
    1 + 2 ^ n.factorization 2 ∣ 2 * n := by
  rw [← prod2n hn]
  exact dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) (two_mem hn.2.ne' ha)

end Erdos1052R2Lin

open Finset Erdos1052R2Lin in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2.H2 := by
  intro n hn ha4 hk
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha1 : 1 ≤ n.factorization 2 := by omega
  set a := n.factorization 2 with ha_def
  set k := a.factorization 2 with hk_def
  have ha0 : a ≠ 0 := by omega
  have hdec : 2 ^ k * ordCompl[2] a = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hm : Odd (ordCompl[2] a) := by
    have hc := Nat.coprime_ordCompl Nat.prime_two ha0
    have h2 : ¬ 2 ∣ ordCompl[2] a := fun h => by
      have := Nat.Coprime.eq_one_of_dvd hc h
      omega
    exact Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h2)
  have hdvdF : 2 ^ (2 ^ k) + 1 ∣ 2 ^ a + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ k)) 1 hm
    rw [one_pow, ← pow_mul, hdec] at h
    exact h
  have hF : 2 ^ (2 ^ k) + 1 ∣ 2 * n := hdvdF.trans (by rw [add_comm]; exact fermat_dvd hn ha1)
  have hk1 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hev : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (by omega)
  have hodd : ¬ 2 ∣ 2 ^ (2 ^ k) + 1 := by
    generalize 2 ^ (2 ^ k) = w at hev ⊢
    omega
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · obtain ⟨hqp, hqd, -⟩ := Nat.mem_primeFactors.mp hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hodd hqd
    exact mem_erase_of_dvd hn0 hqp hq2 hqd hF
  · have : 2 ^ 2 ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) hk1
    omega
  · exact Nat.odd_iff.mpr (by omega)

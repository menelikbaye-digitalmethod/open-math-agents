import OMAReductions.R_Erdos1052_erdos_1052_R29
import Mathlib

-- READY step Erdos1052.erdos_1052.R29.H1 | PR 125480 | by LB1 (claude-code, claude-opus-5-5)

namespace OMA.R_Erdos1052_erdos_1052_R29

lemma card_udiv {n : ℕ} (hn : n ≠ 0) :
    (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).card = 2 ^ n.primeFactors.card := by
  rw [← Finset.card_powerset]
  exact Finset.card_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))

lemma div_mem_udiv {n d : ℕ} (hn : n ≠ 0)
    (hd : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    n / d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  obtain ⟨h1, -, h3⟩ := mem_udiv.mp hd
  refine mem_udiv.mpr ⟨Nat.div_dvd_of_dvd h1, hn, ?_⟩
  rw [Nat.div_div_self h1 hn]
  exact h3.symm

lemma sum_div_udiv {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, (n / d) =
      ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d := by
  refine Finset.sum_nbij' (fun d => n / d) (fun d => n / d)
    (fun d hd => div_mem_udiv hn hd) (fun d hd => div_mem_udiv hn hd)
    (fun d hd => Nat.div_div_self (mem_udiv.mp hd).1 hn)
    (fun d hd => Nat.div_div_self (mem_udiv.mp hd).1 hn) (fun d hd => rfl)

lemma sum_inv_udiv {n : ℕ} (hn : n ≠ 0)
    (h : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, (n / d) = 2 * n) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, (1 : ℚ) / (d : ℚ) = 2 := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have : ∀ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors,
      (1 : ℚ) / (d : ℚ) = ((n / d : ℕ) : ℚ) / n := by
    intro d hd
    obtain ⟨h1, -, -⟩ := mem_udiv.mp hd
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp h1)
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
    rw [Nat.cast_div h1 hd']
    field_simp
  rw [Finset.sum_congr rfl this, ← Finset.sum_div, ← Nat.cast_sum, h]
  push_cast
  field_simp

lemma biprime_eq_six {n : ℕ} (hn : n ≠ 0) (h2 : 1 ≤ n.factorization 2)
    (hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n)
    (hprod2 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hc : n.primeFactors.card ≤ 2) : n = 6 := by
  have h2m : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hcpos : 0 < n.primeFactors.card := Finset.card_pos.mpr ⟨2, h2m⟩
  have hc12 : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by omega
  rcases hc12 with hc1 | hc2
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
    have : a = 2 := by have := Finset.mem_singleton.mp (ha ▸ h2m); omega
    subst this
    rw [ha, Finset.prod_singleton] at hprod hprod2
    have hge : 2 ≤ 2 ^ n.factorization 2 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2
    omega
  · obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.mp hc2
    have hq : ∃ q, q ≠ 2 ∧ n.primeFactors = {2, q} := by
      rw [hxy'] at h2m
      rcases Finset.mem_insert.mp h2m with h | h
      · exact ⟨y, by omega, by rw [hxy', h]⟩
      · have : y = 2 := (Finset.mem_singleton.mp h).symm
        exact ⟨x, by omega, by rw [hxy', this, Finset.pair_comm]⟩
    obtain ⟨q, hq2, hpf⟩ := hq
    have hqm : q ∈ n.primeFactors := by rw [hpf]; simp
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have hf : 1 ≤ n.factorization q := by
      have := hqp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hqm)
      omega
    have hq3 : 3 ≤ q := by
      have := hqp.two_le
      omega
    rw [hpf, Finset.prod_pair (Ne.symm hq2)] at hprod hprod2
    have hA : 2 ≤ 2 ^ n.factorization 2 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2
    have hB : 3 ≤ q ^ n.factorization q :=
      hq3.trans (Nat.le_self_pow (by omega) q)
    generalize 2 ^ n.factorization 2 = A at *
    generalize q ^ n.factorization q = B at *
    have key : A * B = A + B + 1 := by
      rw [← hprod] at hprod2
      nlinarith
    have hA2 : A = 2 := by
      by_contra hne
      have : 3 ≤ A := by omega
      nlinarith
    subst hA2
    have : B = 3 := by omega
    subst this
    omega

end OMA.R_Erdos1052_erdos_1052_R29

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R29.H1 := by
  intro n hn h2 hprod hprod2 hsum
  have hn0 : n ≠ 0 := hn.ne'
  have hsum' := OMA.R_Erdos1052_erdos_1052_R29.sum_div_udiv hn0
  have hdiv : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, (n / d) = 2 * n := by
    rw [hsum', hsum]
  have h6 : n.primeFactors.card ≤ 2 ↔ n = 6 := by
    constructor
    · intro hc
      exact OMA.R_Erdos1052_erdos_1052_R29.biprime_eq_six hn0 h2 hprod hprod2 hc
    · rintro rfl
      have : (6 : ℕ).primeFactors = {2, 3} := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
        rfl
      rw [this]
      decide
  refine ⟨OMA.R_Erdos1052_erdos_1052_R29.card_udiv hn0, hdiv,
    OMA.R_Erdos1052_erdos_1052_R29.sum_inv_udiv hn0 hdiv, h6, ?_⟩
  intro h2'
  by_contra hlt
  have h := OMA.R_Erdos1052_erdos_1052_R29.biprime_eq_six hn0 h2 hprod hprod2 (by omega)
  subst h
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num : (6:ℕ) ≠ 0)).mpr h2'
  omega


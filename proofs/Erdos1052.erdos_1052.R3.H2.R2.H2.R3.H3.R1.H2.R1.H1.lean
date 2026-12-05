import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1_H2_R1
import Mathlib

/-
The helper lemmas below (unitary divisor sum formula and the Mertens-type product bound
`385 * prod (1 + p^e) <= 768 * prod p^e` over at most four odd prime powers) are copied from the
merged proof `proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H1.lean` (author: Claude), with the
namespace renamed. They give: a unitary perfect number with at most five distinct prime factors
has `n.factorization 2 <= 8`, so the constant `A = 8` works for this step.
-/

namespace OMA.UPV71

theorem upv1052_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upv1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upv1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upv1052_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upv1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upv1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upv1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upv1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upv1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upv1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upv1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upv1052_pf_prod n T hT
  · intro d hd
    exact upv1052_right_inv n hn d hd
  · intro T _
    rfl

theorem upv1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upv1052_sum_eq_prod n h.2, upv1052_sum_all n h.2, h.1]
  ring

/-- Products of factors at least one grow with the index set. -/
theorem upv1052_prod_mono (s t : Finset ℕ) (h : s ⊆ t) (g : ℕ → ℚ) (hg : ∀ i, 1 ≤ g i) :
    ∏ i ∈ s, g i ≤ ∏ i ∈ t, g i := by
  rw [← Finset.prod_sdiff h]
  have h1 : (1 : ℚ) ≤ ∏ i ∈ t \ s, g i := by
    calc (1 : ℚ) = ∏ _i ∈ t \ s, (1 : ℚ) := by simp
      _ ≤ ∏ i ∈ t \ s, g i :=
        Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => hg i)
  have h0 : (0 : ℚ) ≤ ∏ i ∈ s, g i :=
    Finset.prod_nonneg (fun i _ => le_trans zero_le_one (hg i))
  exact le_mul_of_one_le_left h0 h1

/-- The weight of the three small odd primes, relative to the factor `12 / 11`. -/
def upv1052_wt (p : ℕ) : ℚ :=
  if p = 3 then 11 / 9 else if p = 5 then 11 / 10 else if p = 7 then 22 / 21 else 1

theorem upv1052_wt_ge (p : ℕ) : 1 ≤ upv1052_wt p := by
  unfold upv1052_wt
  split_ifs <;> norm_num

theorem upv1052_wt_off (p : ℕ) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) : upv1052_wt p = 1 := by
  simp [upv1052_wt, h3, h5, h7]

theorem upv1052_ge11 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (h7 : p ≠ 7) : 11 ≤ p := by
  by_contra h
  interval_cases p <;> first | omega | (norm_num at hp)

/-- One odd prime power `q = p ^ e`: `(1 + q) / q ≤ (12 / 11) * wt p`. -/
theorem upv1052_step (p e : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (he : 1 ≤ e) :
    (1 + (p : ℚ) ^ e) / (p : ℚ) ^ e ≤ 12 / 11 * upv1052_wt p := by
  have hqN : p ≤ p ^ e := Nat.le_self_pow (by omega) p
  have hq : (p : ℚ) ≤ (p : ℚ) ^ e := by exact_mod_cast hqN
  have hp1 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hq0 : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  rw [div_le_iff₀ hq0]
  by_cases h3 : p = 3
  · subst h3
    rw [show upv1052_wt 3 = 11 / 9 by simp [upv1052_wt]]
    push_cast at hq ⊢
    linarith
  by_cases h5 : p = 5
  · subst h5
    rw [show upv1052_wt 5 = 11 / 10 by simp [upv1052_wt]]
    push_cast at hq ⊢
    linarith
  by_cases h7 : p = 7
  · subst h7
    rw [show upv1052_wt 7 = 22 / 21 by simp [upv1052_wt]]
    push_cast at hq ⊢
    linarith
  rw [upv1052_wt_off p h3 h5 h7]
  have h11 : (11 : ℚ) ≤ p := by exact_mod_cast upv1052_ge11 p hp h2 h3 h5 h7
  linarith

/-- The Mertens-type bound for at most four odd prime powers. -/
theorem upv1052_key (O : Finset ℕ) (e : ℕ → ℕ) (hO : O.card ≤ 4)
    (hp : ∀ p ∈ O, p.Prime ∧ p ≠ 2) (he : ∀ p ∈ O, 1 ≤ e p) :
    385 * ∏ p ∈ O, (1 + p ^ e p) ≤ 768 * ∏ p ∈ O, p ^ e p := by
  have hpos : ∀ p ∈ O, (0 : ℚ) < (p : ℚ) ^ e p := fun p hpO => by
    have := (hp p hpO).1.pos
    positivity
  have hmpos : (0 : ℚ) < ∏ p ∈ O, (p : ℚ) ^ e p := Finset.prod_pos hpos
  have hT : ∏ p ∈ ({3, 5, 7} : Finset ℕ), upv1052_wt p = 1331 / 945 := by
    simp [upv1052_wt]
    norm_num
  have hgO : ∏ p ∈ O, upv1052_wt p ≤ 1331 / 945 := by
    calc ∏ p ∈ O, upv1052_wt p ≤ ∏ p ∈ O ∪ {3, 5, 7}, upv1052_wt p :=
          upv1052_prod_mono _ _ Finset.subset_union_left _ upv1052_wt_ge
      _ = (∏ p ∈ (O ∪ {3, 5, 7}) \ {3, 5, 7}, upv1052_wt p)
            * ∏ p ∈ ({3, 5, 7} : Finset ℕ), upv1052_wt p :=
          (Finset.prod_sdiff Finset.subset_union_right).symm
      _ = 1331 / 945 := by
          rw [hT, Finset.prod_eq_one, one_mul]
          intro p hpm
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hpm
          exact upv1052_wt_off p (fun h => hpm.2 (Or.inl h)) (fun h => hpm.2 (Or.inr (Or.inl h)))
            (fun h => hpm.2 (Or.inr (Or.inr h)))
  have hratio : ∏ p ∈ O, ((1 + (p : ℚ) ^ e p) / (p : ℚ) ^ e p) ≤ 768 / 385 := by
    calc ∏ p ∈ O, ((1 + (p : ℚ) ^ e p) / (p : ℚ) ^ e p)
        ≤ ∏ p ∈ O, (12 / 11 * upv1052_wt p) := by
          apply Finset.prod_le_prod
          · intro p hpO
            exact div_nonneg (by linarith [hpos p hpO]) (hpos p hpO).le
          · intro p hpO
            exact upv1052_step p (e p) (hp p hpO).1 (hp p hpO).2 (he p hpO)
      _ = (12 / 11) ^ O.card * ∏ p ∈ O, upv1052_wt p := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ (12 / 11) ^ 4 * (1331 / 945) := by
          apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hO) hgO
          · exact Finset.prod_nonneg (fun i _ => le_trans zero_le_one (upv1052_wt_ge i))
          · positivity
      _ = 768 / 385 := by norm_num
  rw [Finset.prod_div_distrib, div_le_div_iff₀ hmpos (by norm_num)] at hratio
  have hc : ((385 * ∏ p ∈ O, (1 + p ^ e p) : ℕ) : ℚ) ≤ ((768 * ∏ p ∈ O, p ^ e p : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hc

theorem upv1052_main : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ 5 →
    n.factorization 2 ≤ 8 := by
  intro n hn hcard
  have hf := upv1052_formula n hn
  have hnp := Nat.prod_primeFactors_pow_factorization hn.2.ne'
  by_cases h2 : 2 ∈ n.primeFactors
  swap
  · have : n.factorization 2 = 0 := by
      by_contra h
      exact h2 (Nat.support_factorization n ▸ Finsupp.mem_support_iff.2 h)
    omega
  rw [← Finset.mul_prod_erase _ _ h2] at hf hnp
  have hO : (n.primeFactors.erase 2).card ≤ 4 := by
    rw [Finset.card_erase_of_mem h2]; omega
  have hkey := upv1052_key (n.primeFactors.erase 2) (fun p => n.factorization p) hO
    (fun p hp => ⟨(Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1, Finset.ne_of_mem_erase hp⟩)
    (fun p hp => Nat.one_le_iff_ne_zero.2 (upv1052_fact_ne n p (Finset.mem_of_mem_erase hp)))
  set D := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) with hD
  set m := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p with hm
  set X := 2 ^ n.factorization 2 with hX
  have hm0 : 0 < m := Nat.pos_of_ne_zero
    (upv1052_prod_ne_zero n _ (Finset.erase_subset 2 n.primeFactors))
  have h1 : 385 * ((1 + X) * D) ≤ (1 + X) * (768 * m) := by
    calc 385 * ((1 + X) * D) = (1 + X) * (385 * D) := by ring
      _ ≤ (1 + X) * (768 * m) := Nat.mul_le_mul_left _ hkey
  rw [hf] at h1
  have h3 : (2 * X) * m ≤ 768 * m := by
    have h4 : 385 * (2 * n) = 770 * (X * m) := by rw [← hnp]; ring
    nlinarith [h1, h4]
  have h5 : 2 * X ≤ 768 := Nat.le_of_mul_le_mul_right h3 hm0
  by_contra hlt
  have h6 : 2 ^ 9 ≤ X := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end OMA.UPV71

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1_H2_R1.H1 :=
  ⟨8, OMA.UPV71.upv1052_main⟩

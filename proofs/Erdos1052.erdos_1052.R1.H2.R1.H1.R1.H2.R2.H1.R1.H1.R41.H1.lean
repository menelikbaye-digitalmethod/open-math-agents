import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R41

/-! Bounds for the product of unitary divisor sum ratios when three does not divide the number. -/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1

namespace OMA.FreiBound

def weight (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

/-- Product of the first `k` weights starting at `s` and advancing by six. -/
def bound : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, s => weight s * bound k (s + 6)

lemma one_le_weight (q : ℕ) : 1 ≤ weight q := by
  unfold weight
  have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  linarith

lemma weight_anti {s q : ℕ} (hs : 0 < s) (hle : s ≤ q) : weight q ≤ weight s := by
  unfold weight
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have hle' : (s : ℚ) ≤ q := by exact_mod_cast hle
  linarith [one_div_le_one_div_of_le hs' hle']

lemma one_le_bound (k s : ℕ) : 1 ≤ bound k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact one_le_mul_of_one_le_of_one_le (one_le_weight _) (ih _)

lemma prod_le_bound (Q : Finset ℕ) (s k : ℕ) (hs : 0 < s) (hk : Q.card ≤ k)
    (hQ : ∀ q ∈ Q, s ≤ q ∧ q % 6 = 1) :
    ∏ q ∈ Q, weight q ≤ bound k s := by
  induction Q using Finset.induction_on_min generalizing s k with
  | empty => simpa using one_le_bound k s
  | insert a Q ha ih =>
    have haQ : a ∉ Q := fun h => (lt_irrefl a) (ha a h)
    rw [Finset.card_insert_of_notMem haQ] at hk
    obtain ⟨hsa, ha6⟩ := hQ a (Finset.mem_insert_self _ _)
    cases k with
    | zero => omega
    | succ k =>
      rw [Finset.prod_insert haQ, bound]
      apply mul_le_mul (weight_anti hs hsa) (ih (s + 6) k (by omega) (by omega) ?_)
        (Finset.prod_nonneg fun q _ => (one_le_weight q).trans' (by norm_num))
        ((one_le_weight _).trans' (by norm_num))
      intro q hq
      have hlt := ha q hq
      have hq6 := (hQ q (Finset.mem_insert_of_mem hq)).2
      exact ⟨by omega, hq6⟩

lemma small_bound : weight (2 ^ 2) * bound 9 7 < 2 := by decide +kernel

set_option maxRecDepth 4096 in
lemma large_bound : weight (2 ^ 10) * bound 49 7 < 2 := by decide +kernel

lemma prod_weight_eq_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, weight (p ^ n.factorization p) = 2 := by
  have hnum : ∏ p ∈ n.primeFactors, ((1 : ℚ) + ↑(p ^ n.factorization p : ℕ)) = 2 * n := by
    exact_mod_cast prod_eq_two_mul h
  have hden : ∏ p ∈ n.primeFactors, (↑(p ^ n.factorization p : ℕ) : ℚ) = n := by
    exact_mod_cast prod_primeFactors_pow_self h.2.ne'
  have hratio (p : ℕ) (hp : p ∈ n.primeFactors) :
      weight (p ^ n.factorization p) = ((1 : ℚ) + ↑(p ^ n.factorization p : ℕ)) /
        ↑(p ^ n.factorization p : ℕ) := by
    have hq : 0 < p ^ n.factorization p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hq' : (↑(p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    unfold weight
    field_simp
    ring
  rw [Finset.prod_congr rfl hratio, Finset.prod_div_distrib, hnum, hden]
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast h.2.ne'
  field_simp

lemma pow_mod_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have h0 : ¬3 ∣ p ^ n.factorization p := fun hd => h3 (hd.trans (Nat.ordProj_dvd n p))
  have h1 : ¬3 ∣ 1 + p ^ n.factorization p := by
    intro hd
    have hd' := hd.trans (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp)
    rw [prod_eq_two_mul h] at hd'
    omega
  omega

lemma odd_prod_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    (k : ℕ) (hk : padicValNat 2 n + 1 ≤ k) :
    ∏ p ∈ n.primeFactors.erase 2, weight (p ^ n.factorization p) ≤ bound k 7 := by
  let S := n.primeFactors.erase 2
  let f := fun p : ℕ => p ^ n.factorization p
  have hexp {p : ℕ} (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 :=
    ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd h.2.ne'
      (Nat.dvd_of_mem_primeFactors hp)).ne'
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro p hp q hq he
    have hp' := Finset.mem_of_mem_erase hp
    have hq' := Finset.mem_of_mem_erase hq
    exact ((Nat.prime_of_mem_primeFactors hp').pow_inj' (Nat.prime_of_mem_primeFactors hq')
      (hexp hp') (hexp hq') he).1
  change ∏ p ∈ S, weight (f p) ≤ _
  rw [← Finset.prod_image hinj]
  apply prod_le_bound _ _ _ (by decide)
  · rw [Finset.card_image_of_injOn hinj]
    have hc := card_odd_primeFactors_le h
    rw [Finset.filter_ne'] at hc
    exact hc.trans hk
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp2, hp'⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp'
    have hodd : Odd (f p) := (hprime.odd_of_ne_two hp2).pow
    have htwo := Nat.odd_iff.mp hodd
    have hthree : f p % 3 = 1 := pow_mod_three h h3 hp'
    have hgt : 1 < f p := one_lt_pow₀ hprime.one_lt (hexp hp')
    constructor <;> omega

end OMA.FreiBound

open OMA.FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R41.H1 := by
  intro n hn h3
  have hfac := Nat.factorization_def n Nat.prime_two
  have hprod := prod_weight_eq_two hn
  have htwo : 2 ∈ n.primeFactors := by
    by_contra hnot
    have hz : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp hnot
    have hb := odd_prod_bound hn h3 1 (by omega)
    rw [Finset.erase_eq_of_notMem hnot, hprod] at hb
    exact (by decide +kernel : bound 1 7 < 2).not_ge hb
  have hpos : n.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp htwo
  have heven : padicValNat 2 n % 2 = 0 := by
    by_contra ho
    have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_dvd_two_pow_add_one
      (m := n.factorization 2) (by omega)
    have hm := pow_mod_three hn h3 htwo
    omega
  refine ⟨Nat.even_iff.mpr heven, ?_, fun p hp _ => pow_mod_three hn h3 hp⟩
  by_contra hlt
  have hsplit := Finset.mul_prod_erase n.primeFactors
    (fun p => weight (p ^ n.factorization p)) htwo
  rw [hprod] at hsplit
  have hbound (t k : ℕ) (ht : t ≤ n.factorization 2) (hk : padicValNat 2 n + 1 ≤ k) :
      2 ≤ weight (2 ^ t) * bound k 7 := by
    calc
      (2 : ℚ) = _ := hsplit.symm
      _ ≤ weight (2 ^ t) * bound k 7 :=
        mul_le_mul (weight_anti (by positivity) (pow_le_pow_right₀ (by decide) ht))
          (odd_prod_bound hn h3 k hk)
          (Finset.prod_nonneg fun p _ => (one_le_weight _).trans' (by norm_num))
          ((one_le_weight _).trans' (by norm_num))
  -- Up to exponent eight there are at most nine odd powers. From ten onward,
  -- the weight from the power of two is small enough to allow all 49 odd powers.
  by_cases hsmall : padicValNat 2 n < 10
  · exact small_bound.not_ge (hbound 2 9 (by omega) (by omega))
  · exact large_bound.not_ge (hbound 10 49 (by omega) (by omega))

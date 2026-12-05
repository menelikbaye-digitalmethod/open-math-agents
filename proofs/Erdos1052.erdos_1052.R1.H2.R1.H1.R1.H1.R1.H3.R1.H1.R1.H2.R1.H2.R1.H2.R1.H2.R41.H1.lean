import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R41

/-! A product bound for the odd prime powers of a unitary perfect number prime to three. -/

namespace OMA.FreiBound

open Finset
open OMA.R_Erdos1052_erdos_1052_R1
  (prod_eq_two_mul prod_primeFactors_pow_self card_odd_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_dvd_of_isUnitaryPerfect three_dvd_two_pow_add_one)

def ratio (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

/-- The product of the first k ratio factors with denominators b, b + 6, and so on. -/
def bound : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, b => ratio b * bound k (b + 6)

lemma one_le_ratio (q : ℕ) : 1 ≤ ratio q := by
  unfold ratio
  exact le_add_of_nonneg_right (by positivity)

lemma ratio_anti {b q : ℕ} (hb : 0 < b) (hq : b ≤ q) : ratio q ≤ ratio b := by
  unfold ratio
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hq' : (b : ℚ) ≤ q := by exact_mod_cast hq
  exact add_le_add le_rfl (one_div_le_one_div_of_le hb' hq')

lemma one_le_bound (k b : ℕ) : 1 ≤ bound k b := by
  induction k generalizing b with
  | zero => exact le_rfl
  | succ k ih => exact one_le_mul_of_one_le_of_one_le (one_le_ratio _) (ih _)

lemma odd_product_le (k b : ℕ) (S : Finset ℕ) (hc : S.card ≤ k)
    (hb : 0 < b) (hs : ∀ q ∈ S, b ≤ q ∧ q % 6 = 1) :
    ∏ q ∈ S, ratio q ≤ bound k b := by
  induction k generalizing b S with
  | zero =>
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [this, bound]
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using one_le_bound (k + 1) b
    let m := S.min' hne
    have hm : m ∈ S := S.min'_mem hne
    obtain ⟨hbm, hm6⟩ := hs m hm
    have ht := ih (b + 6) (S.erase m) (by rw [card_erase_of_mem hm]; omega) (by omega) (by
      intro q hq
      obtain ⟨hqm, hqS⟩ := mem_erase.mp hq
      have hmle : m ≤ q := S.min'_le q hqS
      have hq6 := (hs q hqS).2
      exact ⟨by omega, hq6⟩)
    rw [← mul_prod_erase S ratio hm, bound]
    exact mul_le_mul (ratio_anti hb hbm) ht
      (Finset.prod_nonneg fun q _ => le_trans zero_le_one (one_le_ratio q))
      (le_trans zero_le_one (one_le_ratio _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma small_exponents : ∀ k : Fin 24,
    ratio (2 ^ (2 * k.val + 2)) * bound (2 * k.val + 3) 7 < 2 := by
  decide +kernel

lemma all_residues {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  let q := p ^ n.factorization p
  have hd : q ∣ n := Nat.ordProj_dvd n p
  have hs : 1 + q ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp
  have h0 : ¬ 3 ∣ q := fun h => h3 (h.trans hd)
  have h2 : ¬ 3 ∣ 1 + q := by
    intro h
    have := h.trans hs
    omega
  change q % 3 = 1
  omega

lemma normalized_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  have hs := prod_eq_two_mul hn
  have hp := prod_primeFactors_pow_self hn.2.ne'
  have heq : ∀ p ∈ n.primeFactors, ratio (p ^ n.factorization p) =
      ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    intro p hmem
    have hpos := (Nat.prime_of_mem_primeFactors hmem).pos
    have hq : (p : ℚ) ^ n.factorization p ≠ 0 := by positivity
    unfold ratio
    push_cast
    field_simp
    ring
  rw [prod_congr rfl heq, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hs, hp]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  push_cast
  field_simp

lemma valuation_constraints {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n := by
  let a := padicValNat 2 n
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hexp {p : ℕ} (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp hp
  have hfac : n.factorization 2 = a := Nat.factorization_def _ Nat.prime_two
  have hpos : a ≠ 0 := hfac ▸ hexp htwo
  have he : Even a := by
    apply Nat.even_iff.mpr
    by_contra hm
    have hd := three_dvd_two_pow_add_one (m := a) (by omega)
    have hr := all_residues hn h3 htwo
    rw [hfac] at hr
    omega
  refine ⟨he, ?_⟩
  change 50 ≤ a
  by_contra ha
  let f := fun p : ℕ => p ^ n.factorization p
  let P := n.primeFactors.erase 2
  let Q := P.image f
  have hc : Q.card ≤ a + 1 := by
    apply Finset.card_image_le.trans
    simpa only [Finset.filter_ne'] using card_odd_primeFactors_le hn
  have hs : ∀ q ∈ Q, 7 ≤ q ∧ q % 6 = 1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have hgt : 1 < f p := one_lt_pow₀ hprime.one_lt (hexp hpn)
    have hodd : f p % 2 = 1 := Nat.odd_iff.mp ((hprime.odd_of_ne_two hp2).pow)
    have hmod : f p % 3 = 1 := all_residues hn h3 hpn
    omega
  have hinj : Set.InjOn f (↑P : Set ℕ) := by
    intro p hp q hq hpq
    have hpn := Finset.mem_of_mem_erase hp
    have hqn := Finset.mem_of_mem_erase hq
    exact ((Nat.prime_of_mem_primeFactors hpn).pow_inj' (Nat.prime_of_mem_primeFactors hqn)
      (hexp hpn) (hexp hqn) hpq).1
  have hodd := odd_product_le (a + 1) 7 Q hc (by decide) hs
  change ∏ q ∈ P.image f, ratio q ≤ _ at hodd
  rw [Finset.prod_image hinj] at hodd
  have hbal := normalized_product hn
  change ∏ p ∈ n.primeFactors, ratio (f p) = 2 at hbal
  rw [← Finset.mul_prod_erase _ _ htwo] at hbal
  have hf : f 2 = 2 ^ a := by simp only [f, hfac]
  rw [hf] at hbal
  have hlo : 2 ≤ ratio (2 ^ a) * bound (a + 1) 7 := by
    rw [← hbal]
    exact mul_le_mul_of_nonneg_left hodd (le_trans zero_le_one (one_le_ratio _))
  obtain ⟨j, hj⟩ := he
  let k : Fin 24 := ⟨j - 1, by omega⟩
  have hak : 2 * k.val + 2 = a := by dsimp [k]; omega
  have hk' : 2 * k.val + 3 = a + 1 := by omega
  have hlt := small_exponents k
  rw [hak, hk'] at hlt
  exact (not_lt_of_ge hlo) hlt

end OMA.FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R41.H1 := by
  intro n hn h3
  obtain ⟨he, ha⟩ := OMA.FreiBound.valuation_constraints hn h3
  exact ⟨he, ha, fun _ hp _ => OMA.FreiBound.all_residues hn h3 hp⟩

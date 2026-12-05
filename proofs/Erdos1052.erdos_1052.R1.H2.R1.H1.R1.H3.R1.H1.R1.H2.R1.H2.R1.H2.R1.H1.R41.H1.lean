import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R41

/-! A product estimate for the distinct odd prime powers of a unitary perfect number. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self card_odd_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos fact2_eq dvd_two_mul_of_src pmod_two_odd)

namespace FreiBound

def ratio (q : ℕ) : ℚ := 1 + (q : ℚ)⁻¹

def bound : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, b => ratio b * bound k (b + 6)

lemma one_le_ratio (q : ℕ) : 1 ≤ ratio q := by
  exact le_add_of_nonneg_right (by positivity)

lemma ratio_anti {b q : ℕ} (hb : 0 < b) (hle : b ≤ q) : ratio q ≤ ratio b := by
  unfold ratio
  exact add_le_add_right (inv_anti₀ (by exact_mod_cast hb) (by exact_mod_cast hle)) _

lemma one_le_bound (k b : ℕ) : 1 ≤ bound k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => exact one_le_mul_of_one_le_of_one_le (one_le_ratio b) (ih _)

/-- Removing the least element advances the lower bound on every remaining factor by six. -/
lemma product_bound (s : Finset ℕ) (k b : ℕ) (hc : s.card ≤ k)
    (hb : 0 < b) (hs : ∀ q ∈ s, b ≤ q ∧ q % 6 = 1) :
    ∏ q ∈ s, ratio q ≤ bound k b := by
  induction s using Finset.induction_on_min generalizing k b with
  | empty => simpa using one_le_bound k b
  | insert q s hmin ih =>
    have hnot : q ∉ s := fun h => lt_irrefl _ (hmin q h)
    obtain ⟨hq, hqmod⟩ := hs q (mem_insert_self _ _)
    cases k with
    | zero => simp [card_insert_of_notMem hnot] at hc
    | succ k =>
      rw [card_insert_of_notMem hnot] at hc
      rw [prod_insert hnot, bound]
      apply mul_le_mul (ratio_anti hb hq) (ih k (b + 6) (by omega) (by omega) ?_)
        (Finset.prod_nonneg fun x _ => le_trans zero_le_one (one_le_ratio x))
        (le_trans zero_le_one (one_le_ratio b))
      intro r hr
      have hlt := hmin r hr
      have hm := (hs r (mem_insert_of_mem hr)).2
      exact ⟨by omega, hm⟩

-- The index runs through the positive even exponents below fifty.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
lemma small_cases : ∀ i : Fin 24,
    ratio (2 ^ (2 * (i.val + 1))) * bound (2 * (i.val + 1) + 1) 7 < 2 := by
  decide +kernel

lemma balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  let q (p : ℕ) := p ^ n.factorization p
  have hf (p) (hp : p ∈ n.primeFactors) :
      ratio (q p) = ((1 + q p : ℕ) : ℚ) / (q p : ℚ) := by
    have hpos : 0 < q p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    unfold ratio
    push_cast
    field_simp
    ring
  change ∏ p ∈ n.primeFactors, ratio (q p) = 2
  rw [prod_congr rfl hf, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
  rw [show ∏ p ∈ n.primeFactors, (1 + q p) = 2 * n from prod_eq_two_mul h,
    show ∏ p ∈ n.primeFactors, q p = n from prod_primeFactors_pow_self h.2.ne']
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast h.2.ne'
  push_cast
  field_simp

lemma mod_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hq : ¬ 3 ∣ p ^ n.factorization p := fun hd => h3 (hd.trans (Nat.ordProj_dvd n p))
  have hs : ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro hd
    have := dvd_two_mul_of_src h hp hd
    omega
  omega

lemma odd_product_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    ∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p) ≤
      bound (padicValNat 2 n + 1) 7 := by
  let s := n.primeFactors.erase 2
  let q (p : ℕ) := p ^ n.factorization p
  have hinj : Set.InjOn q s := by
    intro p hp r hr he
    have hp' := mem_of_mem_erase hp
    have hr' := mem_of_mem_erase hr
    exact ((Nat.prime_of_mem_primeFactors hp').pow_inj' (Nat.prime_of_mem_primeFactors hr')
      (Nat.ne_of_gt (fact_pos hp')) (Nat.ne_of_gt (fact_pos hr')) he).1
  change ∏ p ∈ s, ratio (q p) ≤ _
  rw [← prod_image hinj]
  have hc : s.card ≤ padicValNat 2 n + 1 := by
    simpa only [s, filter_ne'] using card_odd_primeFactors_le h
  apply product_bound _ _ _ (card_image_le.trans hc) (by decide)
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  have hp' := mem_of_mem_erase hp
  have hprime := Nat.prime_of_mem_primeFactors hp'
  have hg : 1 < q p := one_lt_pow₀ hprime.one_lt (Nat.ne_of_gt (fact_pos hp'))
  have hm : q p % 3 = 1 := mod_three h h3 hp'
  have ho : Odd (q p) := (hprime.odd_of_ne_two (ne_of_mem_erase hp)).pow
  obtain ⟨k, hk⟩ := ho
  omega

end FreiBound

open FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R41.H1 := by
  intro n hn h3
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  let a := padicValNat 2 n
  have ha : n.factorization 2 = a := fact2_eq n
  have hpos : 0 < a := ha ▸ fact_pos htwo
  have heven : Even a := by
    rw [Nat.even_iff]
    by_contra hodd
    have hm := mod_three hn h3 htwo
    have ht := pmod_two_odd (q := 2) (e := a) (by decide) (by omega)
    rw [ha] at hm
    omega
  refine ⟨heven, ?_, fun p hp _ => mod_three hn h3 hp⟩
  change 50 ≤ a
  by_contra hsmall
  have hprod := balance hn
  rw [← mul_prod_erase _ _ htwo, ha] at hprod
  have hle := mul_le_mul_of_nonneg_left (odd_product_bound hn h3)
    (le_trans zero_le_one (one_le_ratio (2 ^ a)))
  rw [hprod] at hle
  obtain ⟨k, hk⟩ := heven
  let i : Fin 24 := ⟨k - 1, by omega⟩
  have hi : 2 * (i.val + 1) = a := by dsimp [i]; omega
  have hlt := small_cases i
  rw [hi] at hlt
  exact (not_lt_of_ge hle) hlt

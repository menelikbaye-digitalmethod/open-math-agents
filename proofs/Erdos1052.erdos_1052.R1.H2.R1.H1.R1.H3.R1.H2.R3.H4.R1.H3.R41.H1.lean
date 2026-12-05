import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H4_R1_H3_R41

/-!
For a unitary perfect number prime to three, the odd exact prime powers
are distinct and congruent to one modulo six. Starting at seven, each
successive power is therefore at least six larger than the previous one.
-/

namespace FreiBound

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (dvd_two_mul_of_src dvd_of_dvd_two_mul)

def ratio (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

lemma one_le_ratio (q : ℕ) : 1 ≤ ratio q := by
  unfold ratio
  have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  linarith

lemma ratio_le {r q : ℕ} (hr : 0 < r) (h : r ≤ q) : ratio q ≤ ratio r := by
  unfold ratio
  apply add_le_add_right
  exact one_div_le_one_div_of_le (by exact_mod_cast hr) (by exact_mod_cast h)

def upper : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, b => ratio b * upper k (b + 6)

lemma one_le_upper (k b : ℕ) : 1 ≤ upper k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => exact one_le_mul_of_one_le_of_one_le (one_le_ratio b) (ih _)

lemma prod_le_upper (k b : ℕ) (s : Finset ℕ) (hc : s.card ≤ k)
    (hb : 0 < b) (hs : ∀ q ∈ s, b ≤ q ∧ q % 6 = 1) :
    ∏ q ∈ s, ratio q ≤ upper k b := by
  induction k generalizing b s with
  | zero =>
    have h : s = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [h, upper]
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using one_le_upper (k + 1) b
    let m := s.min' hne
    have hm : m ∈ s := s.min'_mem hne
    obtain ⟨hbm, hmod⟩ := hs m hm
    have htail : ∏ q ∈ s.erase m, ratio q ≤ upper k (b + 6) := by
      apply ih
      · rw [Finset.card_erase_of_mem hm]
        omega
      · omega
      · intro q hq
        obtain ⟨hdiff, hmem⟩ := Finset.mem_erase.mp hq
        have hmq : m ≤ q := s.min'_le q hmem
        have hqmod := (hs q hmem).2
        exact ⟨by omega, hqmod⟩
    rw [← Finset.mul_prod_erase s ratio hm, upper]
    exact mul_le_mul (ratio_le hb hbm) htail
      (Finset.prod_nonneg fun i _ => (one_le_ratio i).trans' zero_le_one)
      ((one_le_ratio b).trans' zero_le_one)

lemma small_upper : ratio (2 ^ 2) * upper 10 7 < 2 := by decide +kernel

set_option maxRecDepth 4096 in
lemma large_upper : ratio (2 ^ 10) * upper 49 7 < 2 := by decide +kernel

lemma ratio_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  have hrewrite : ∀ p ∈ n.primeFactors, ratio (p ^ n.factorization p) =
      ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    intro p hp
    have hp0 : (p ^ n.factorization p : ℕ) ≠ 0 :=
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [ratio, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [Finset.prod_congr rfl hrewrite, Finset.prod_div_distrib, ← Nat.cast_prod,
    ← Nat.cast_prod, prod_eq_two_mul hn, prod_primeFactors_pow_self hn.2.ne', Nat.cast_mul]
  have hpos : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  simp [hpos]

lemma power_mod_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (p : ℕ) (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have h0 : ¬ 3 ∣ p ^ n.factorization p := fun hd => h3 (hd.trans (Nat.ordProj_dvd n p))
  have hsucc : ¬ 3 ∣ 1 + p ^ n.factorization p := fun hd =>
    h3 (dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src hn hp hd))
  omega

end FreiBound

open FreiBound
open OMA.R_Erdos1052_erdos_1052_R1 (card_odd_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos fact2_eq pmod_two_odd)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H4_R1_H3_R41.H1 := by
  intro n hn h3
  let a := padicValNat 2 n
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have ha : n.factorization 2 = a := fact2_eq n
  have he : a % 2 = 0 := by
    by_contra ho
    have h := pmod_two_odd (q := 2) (e := a) (by decide) (by omega)
    have h' := power_mod_three hn h3 2 htwo
    rw [ha] at h'
    omega
  refine ⟨Nat.even_iff.mpr he, ?_, fun p hp _ => power_mod_three hn h3 p hp⟩
  change 50 ≤ a
  by_contra hlt
  let s := n.primeFactors.erase 2
  let power (p : ℕ) := p ^ n.factorization p
  let Q := s.image power
  have hcard : Q.card ≤ a + 1 := by
    apply Finset.card_image_le.trans
    simpa only [Finset.filter_ne'] using card_odd_primeFactors_le hn
  have hinj : Set.InjOn power s := by
    intro p hp r hr hpr
    have hp' := Finset.mem_of_mem_erase hp
    have hr' := Finset.mem_of_mem_erase hr
    exact ((Nat.prime_of_mem_primeFactors hp').pow_inj' (Nat.prime_of_mem_primeFactors hr')
      (Nat.ne_of_gt (fact_pos hp')) (Nat.ne_of_gt (fact_pos hr')) hpr).1
  have hspace : ∀ q ∈ Q, 7 ≤ q ∧ q % 6 = 1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp2, hp'⟩ := Finset.mem_erase.mp hp
    have prime := Nat.prime_of_mem_primeFactors hp'
    have hodd : power p % 2 = 1 := Nat.odd_iff.mp ((prime.odd_of_ne_two hp2).pow)
    have hmod : power p % 3 = 1 := power_mod_three hn h3 p hp'
    have hbig : 1 < power p := one_lt_pow₀ prime.one_lt (Nat.ne_of_gt (fact_pos hp'))
    omega
  have hbalance : ratio (2 ^ a) * ∏ q ∈ Q, ratio q = 2 := by
    rw [show Q = s.image power from rfl, Finset.prod_image hinj, ← ha]
    exact (Finset.mul_prod_erase n.primeFactors (fun p => ratio (power p)) htwo).trans
      (ratio_product hn)
  have hbound (e k : ℕ) (he' : e ≤ a) (hk : a + 1 ≤ k) :
      2 ≤ ratio (2 ^ e) * upper k 7 := by
    rw [← hbalance]
    exact mul_le_mul (ratio_le (by positivity) (Nat.pow_le_pow_right (by decide) he'))
      (prod_le_upper k 7 Q (hcard.trans hk) (by decide) hspace)
      (Finset.prod_nonneg fun q _ => (one_le_ratio q).trans' zero_le_one)
      ((one_le_ratio _).trans' zero_le_one)
  have hpos := fact_pos htwo
  by_cases hsmall : a < 10
  · exact small_upper.not_ge (hbound 2 10 (by omega) (by omega))
  · exact large_upper.not_ge (hbound 10 49 (by omega) (by omega))

import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R2_H3_R41

/-! A bound on the odd prime powers in a unitary perfect number prime to three. -/

namespace OMA.Frei1052

def ratio (q : ℕ) : ℚ := 1 + (q : ℚ)⁻¹

/-- The product of the ratios for the first k terms of the progression starting at 6j + 1. -/
def bound : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, j => ratio (6 * j + 1) * bound k (j + 1)

lemma ratio_one_le (q : ℕ) : 1 ≤ ratio q := by
  simp [ratio]

lemma ratio_anti {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : ratio q ≤ ratio p := by
  unfold ratio
  exact add_le_add_right (inv_anti₀ (by exact_mod_cast hp) (by exact_mod_cast hpq)) _

lemma bound_one_le (k j : ℕ) : 1 ≤ bound k j := by
  induction k generalizing j with
  | zero => exact le_rfl
  | succ k ih => exact one_le_mul_of_one_le_of_one_le (ratio_one_le _) (ih _)

lemma prod_ratio_le (k j : ℕ) (Q : Finset ℕ) (hc : Q.card ≤ k)
    (hm : ∀ q ∈ Q, 6 * j + 1 ≤ q ∧ q % 6 = 1) :
    ∏ q ∈ Q, ratio q ≤ bound k j := by
  induction k generalizing Q j with
  | zero =>
    have hQ := Finset.card_eq_zero.mp (by omega : Q.card = 0)
    simp [hQ, bound]
  | succ k ih =>
    by_cases hQ : Q.Nonempty
    · let m := Q.min' hQ
      have hmem : m ∈ Q := Q.min'_mem hQ
      have hl := (hm m hmem).1
      have hc' : (Q.erase m).card ≤ k := by
        rw [Finset.card_erase_of_mem hmem]
        omega
      have hrem : ∀ q ∈ Q.erase m, 6 * (j + 1) + 1 ≤ q ∧ q % 6 = 1 := by
        intro q hq
        obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
        have hle : m ≤ q := Q.min'_le q hq
        have hmod := (hm q hq).2
        exact ⟨by omega, hmod⟩
      rw [← Finset.mul_prod_erase Q ratio hmem, bound]
      exact mul_le_mul (ratio_anti (by omega) hl) (ih _ _ hc' hrem)
        (Finset.prod_nonneg fun q _ => (ratio_one_le q).trans' zero_le_one)
        ((ratio_one_le _).trans' zero_le_one)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hQ, Finset.prod_empty]
      exact bound_one_le _ _

set_option maxRecDepth 8192 in
lemma numerical_bounds : ratio 32 * bound 10 1 < 2 ∧ ratio 1024 * bound 49 1 < 2 := by
  decide +kernel

lemma residue {n q : ℕ} (hn : ¬ 3 ∣ n) (hq : q ∣ n) (hs : 1 + q ∣ 2 * n) :
    q % 3 = 1 := by
  have h0 : ¬ 3 ∣ q := fun h => hn (h.trans hq)
  have h2 : ¬ 3 ∣ 1 + q := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp (h.trans hs) with hbad | hbad
    · exact (by decide : ¬ 3 ∣ 2) hbad
    · exact hn hbad
  omega

lemma power_even {a : ℕ} (h : 2 ^ a % 3 = 1) : Even a := by
  by_contra hn
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
  have hk4 : 4 ^ k % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [hk, pow_succ, pow_mul, Nat.mul_mod] at h
  norm_num [hk4] at h

lemma ratio_mul (q : ℕ) (hq : 0 < q) : ratio q * (q : ℚ) = 1 + q := by
  have hne : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [ratio, add_mul, hne, add_comm]

lemma ratio_identity {n a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, 0 < q)
    (hn : n = 2 ^ a * ∏ q ∈ Q, q)
    (hs : (1 + 2 ^ a) * (∏ q ∈ Q, (1 + q)) = 2 * n) :
    ratio (2 ^ a) * (∏ q ∈ Q, ratio q) = 2 := by
  have hh : (1 + (2 : ℚ) ^ a) * (∏ q ∈ Q, (1 + (q : ℚ))) =
      2 * ((2 : ℚ) ^ a * ∏ q ∈ Q, (q : ℚ)) := by
    rw [hn] at hs
    have heq := congrArg (fun x : ℕ => (x : ℚ)) hs
    simpa using heq
  have hprod : (∏ q ∈ Q, ratio q) * (∏ q ∈ Q, (q : ℚ)) =
      ∏ q ∈ Q, (1 + (q : ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q hq => ratio_mul q (hQ q hq)
  have hne : ((2 : ℚ) ^ a * ∏ q ∈ Q, (q : ℚ)) ≠ 0 := by
    apply mul_ne_zero (by positivity)
    exact Finset.prod_ne_zero_iff.mpr fun q hq => by exact_mod_cast (hQ q hq).ne'
  apply mul_right_cancel₀ hne
  calc
    _ = (ratio (2 ^ a) * (2 : ℚ) ^ a) *
          ((∏ q ∈ Q, ratio q) * ∏ q ∈ Q, (q : ℚ)) := by ring
    _ = _ := by
      have ht := ratio_mul (2 ^ a) (by positivity)
      push_cast at ht
      rw [ht, hprod, hh]

end OMA.Frei1052

open OMA.Frei1052 OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R2_H3_R41.H1 := by
  intro n hn hn3
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  have ha : 5 ≤ a := by
    by_contra! h
    rcases small_two_exponent hn h with rfl | rfl | rfl <;> exact hn3 (by decide)
  obtain ⟨Q, hodd, _, hself, hsum⟩ := odd_component_data hn
  change n = 2 ^ a * (∏ q ∈ Q, q) at hself
  change (if a = 0 then 1 else 1 + 2 ^ a) * (∏ q ∈ Q, (1 + q)) = 2 * n at hsum
  rw [if_neg (by omega : a ≠ 0)] at hsum
  have ht : 2 ^ a ∣ n := hself ▸ dvd_mul_right _ _
  have ht' : 1 + 2 ^ a ∣ 2 * n := hsum ▸ dvd_mul_right _ _
  have heven := power_even (residue hn3 ht ht')
  refine ⟨heven, ?_, ?_⟩
  · change 50 ≤ a
    by_contra! hsmall
    have hm : ∀ q ∈ Q, 6 * 1 + 1 ≤ q ∧ q % 6 = 1 := by
      intro q hq
      have hdiv : q ∣ n := by
        rw [hself]
        exact (Finset.dvd_prod_of_mem id hq).trans (dvd_mul_left _ _)
      have hdiv' : 1 + q ∣ 2 * n := by
        rw [← hsum]
        exact (Finset.dvd_prod_of_mem (fun x => 1 + x) hq).trans (dvd_mul_left _ _)
      have hmod := residue hn3 hdiv hdiv'
      obtain ⟨⟨i, hi⟩, hq3⟩ := hodd q hq
      constructor <;> omega
    have hcount : Q.card ≤ a + 1 := by
      have hd : 2 ^ Q.card ∣ ∏ q ∈ Q, (1 + q) := by
        rw [← Finset.prod_const]
        apply Finset.prod_dvd_prod_of_dvd
        intro q hq
        rw [add_comm, ← even_iff_two_dvd]
        exact (hodd q hq).1.add_one
      have hbig : 2 ^ Q.card ∣ 2 * n := by
        rw [← hsum]
        exact hd.trans (dvd_mul_left _ _)
      have hc := (Nat.prime_two.pow_dvd_iff_le_factorization
        (Nat.mul_ne_zero (by decide) hn.2.ne')).mp hbig
      rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
        Nat.prime_two.factorization_self, add_comm] at hc
      exact hc
    have hbal := ratio_identity (fun q hq => by have := (hodd q hq).2; omega) hself hsum
    have hbound (k b : ℕ) (hk : Q.card ≤ k) (hb : 0 < b) (hba : b ≤ 2 ^ a)
        (hcert : ratio b * bound k 1 < 2) : False := by
      have h := mul_le_mul (ratio_anti hb hba) (prod_ratio_le k 1 Q hk hm)
        (Finset.prod_nonneg fun q _ => (ratio_one_le q).trans' zero_le_one)
        ((ratio_one_le b).trans' zero_le_one)
      rw [hbal] at h
      exact (not_lt_of_ge h) hcert
    -- Below 10 there are at most ten odd components. From 10 to 48 there are at most 49.
    by_cases h10 : a < 10
    · exact hbound 10 32 (by omega) (by decide)
        (show 2 ^ 5 ≤ 2 ^ a from pow_le_pow_right' (by decide) ha) numerical_bounds.1
    · obtain ⟨d, hd⟩ := heven
      exact hbound 49 1024 (by omega) (by decide)
        (show 2 ^ 10 ≤ 2 ^ a from pow_le_pow_right' (by decide) (by omega)) numerical_bounds.2
  · intro p hp _
    obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod hpos.ne'] at hs
    apply residue hn3
    · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hpos.ne').mpr le_rfl
    · rw [← hs]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp

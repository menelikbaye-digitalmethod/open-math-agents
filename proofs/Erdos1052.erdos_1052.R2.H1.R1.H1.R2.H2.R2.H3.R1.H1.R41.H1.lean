import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2_H3_R1_H1_R41

/-! Bounds for the odd prime-power components of a unitary perfect number coprime to three. -/

namespace FreiComponentBound

open OMA.R_Erdos1052_erdos_1052_R2

-- Product of k consecutive terms of the progression b, b+6, ...
def progression : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, b => b * progression k (b + 6)

lemma progression_mono (k : ℕ) {b c : ℕ} (h : b ≤ c) :
    progression k b ≤ progression k c := by
  induction k generalizing b c with
  | zero => exact le_rfl
  | succ k ih => exact Nat.mul_le_mul h (ih (by omega))

-- Remove the least component. The next one is at least six units larger.
lemma component_product_bound (k b : ℕ) (Q : Finset ℕ) (hc : Q.card ≤ k)
    (hQ : ∀ q ∈ Q, b ≤ q ∧ q % 6 = 1) :
    (∏ q ∈ Q, (1 + q)) * progression k b ≤
      (∏ q ∈ Q, q) * progression k (b + 1) := by
  induction k generalizing b Q with
  | zero =>
    have he : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he, progression]
  | succ k ih =>
    by_cases he : Q.Nonempty
    · let p := Q.min' he
      have hp : p ∈ Q := Q.min'_mem he
      have hbp := hQ p hp
      have hrest := ih (b + 6) (Q.erase p) (by rw [Finset.card_erase_of_mem hp]; omega)
        (by
          intro q hq
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
          have hle : p ≤ q := Q.min'_le q hmem
          have hres := hQ q hmem
          exact ⟨by omega, hres.2⟩)
      have hfirst : (1 + p) * b ≤ p * (b + 1) := by nlinarith [hbp.1]
      rw [← Finset.mul_prod_erase Q (fun q => 1 + q) hp,
        ← Finset.mul_prod_erase Q (fun q => q) hp]
      simp only [progression]
      have h := Nat.mul_le_mul hfirst hrest
      rw [show b + 6 + 1 = b + 1 + 6 by omega] at h
      convert h using 1 <;> ac_rfl
    · simpa [Finset.not_nonempty_iff_eq_empty.mp he] using
        (progression_mono (k + 1) (show b ≤ b + 1 by omega))

set_option maxRecDepth 4096 in
lemma finite_bound : ∀ a : Fin 49, 2 ≤ a.val →
    (1 + 2 ^ a.val) * progression (a.val + 1) 8 <
      (2 * 2 ^ a.val) * progression (a.val + 1) 7 := by
  decide +kernel

lemma component_residue {q n : ℕ} (hn : ¬ 3 ∣ n) (hd : q ∣ n) (hs : 1 + q ∣ 2 * n) :
    q % 3 = 1 := by
  have hq : ¬ 3 ∣ q := fun h => hn (h.trans hd)
  have h2n : ¬ 3 ∣ 2 * n := by omega
  have hsucc : ¬ 3 ∣ 1 + q := fun h => h2n (h.trans hs)
  omega

lemma all_residues {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  apply component_residue h3
  · exact Nat.ordProj_dvd n p
  · rw [← hsum]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp

lemma exponent_bound {a n : ℕ} {Q : Finset ℕ} (ha : 2 ≤ a) (he : Even a)
    (hc : Q.card ≤ a + 1) (hQ : ∀ q ∈ Q, 7 ≤ q ∧ q % 6 = 1)
    (hn : n = 2 ^ a * ∏ q ∈ Q, q)
    (hs : (1 + 2 ^ a) * (∏ q ∈ Q, (1 + q)) = 2 * n) : 50 ≤ a := by
  by_contra! hlt
  obtain ⟨j, hj⟩ := he
  have h48 : a < 49 := by omega
  have hcert := finite_bound ⟨a, h48⟩ ha
  change (1 + 2 ^ a) * progression (a + 1) 8 <
    (2 * 2 ^ a) * progression (a + 1) 7 at hcert
  have hbound := component_product_bound (a + 1) 7 Q hc hQ
  have hpos : 0 < ∏ q ∈ Q, q :=
    Finset.prod_pos fun q hq => lt_of_lt_of_le (by decide : 0 < 7) (hQ q hq).1
  have hle : ((2 * 2 ^ a) * progression (a + 1) 7) * (∏ q ∈ Q, q) ≤
      ((1 + 2 ^ a) * progression (a + 1) 8) * (∏ q ∈ Q, q) := by
    calc
      _ = (2 * n) * progression (a + 1) 7 := by rw [hn]; ac_rfl
      _ = (1 + 2 ^ a) * ((∏ q ∈ Q, (1 + q)) * progression (a + 1) 7) := by
        rw [← hs, Nat.mul_assoc]
      _ ≤ (1 + 2 ^ a) * ((∏ q ∈ Q, q) * progression (a + 1) 8) :=
        Nat.mul_le_mul_left _ hbound
      _ = _ := by ac_rfl
  exact (Nat.not_lt_of_ge hle) (Nat.mul_lt_mul_of_pos_right hcert hpos)

end FreiComponentBound

open FreiComponentBound OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2_H3_R1_H1_R41.H1 := by
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  have ha : 5 ≤ a := by
    by_contra! h
    rcases small_two_exponent hn h with h | h | h <;> subst n <;> exact h3 (by decide)
  obtain ⟨Q, hodd, _, hself, hsum⟩ := odd_component_data hn
  change n = 2 ^ a * ∏ q ∈ Q, q at hself
  change (if a = 0 then 1 else 1 + 2 ^ a) * (∏ q ∈ Q, (1 + q)) = 2 * n at hsum
  rw [if_neg (by omega : a ≠ 0)] at hsum
  have he : Even a := by
    by_contra h
    have ho := Nat.not_even_iff_odd.mp h
    have hd : 3 ∣ 1 + 2 ^ a := by
      simpa only [one_pow, Nat.add_comm 1 (2 ^ a)] using ho.nat_add_dvd_pow_add_pow 2 1
    have hd2 : 3 ∣ 2 * n := hsum ▸ dvd_mul_of_dvd_left hd _
    omega
  refine ⟨he, ?_, fun p hp _ => all_residues hn h3 hp⟩
  apply exponent_bound (a := a) (by omega) he (Q := Q) _ _ hself hsum
  · have hpow : 2 ^ Q.card ∣ ∏ q ∈ Q, (1 + q) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (odd_one.add_odd (hodd q hq).1).two_dvd
    have hd : 2 ^ Q.card ∣ 2 * n := hsum ▸ dvd_mul_of_dvd_right hpow _
    have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide))
      (mul_ne_zero (by decide) hn.2.ne')).mpr hd 2
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self] at h
    dsimp [a]
    omega
  · intro q hq
    have hd : q ∣ n := hself ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r => r) hq) _
    have hs : 1 + q ∣ 2 * n :=
      hsum ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r => 1 + r) hq) _
    have hres := component_residue h3 hd hs
    obtain ⟨⟨j, hj⟩, hq3⟩ := hodd q hq
    constructor <;> omega

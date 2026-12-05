import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R41

/-! A lower bound on the exponent of two in a unitary perfect number coprime to three. -/

namespace OMA.FreiExponent

/-- Product of k terms starting at b, spaced by six. -/
def progression : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, b => b * progression k (b + 6)

lemma progression_mono (k : ℕ) {b c : ℕ} (h : b ≤ c) :
    progression k b ≤ progression k c := by
  induction k generalizing b c with
  | zero => rfl
  | succ k ih => exact Nat.mul_le_mul h (ih (by omega))

/-- Each successive component is at least six larger than its predecessor. -/
lemma component_bound (k b : ℕ) (Q : Finset ℕ) (hc : Q.card ≤ k)
    (hq : ∀ q ∈ Q, b ≤ q ∧ q % 6 = 1) :
    (∏ q ∈ Q, (1 + q)) * progression k b ≤
      (∏ q ∈ Q, q) * progression k (b + 1) := by
  induction k generalizing b Q with
  | zero =>
    have hz : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hz, progression]
  | succ k ih =>
    by_cases hne : Q.Nonempty
    · let p := Q.min' hne
      have hp : p ∈ Q := Finset.min'_mem Q hne
      obtain ⟨hb, hres⟩ := hq p hp
      have hrest := ih (b + 6) (Q.erase p) (by rw [Finset.card_erase_of_mem hp]; omega) (by
        intro q hq'
        obtain ⟨hne', hm⟩ := Finset.mem_erase.mp hq'
        have hm' : p ≤ q := Finset.min'_le Q q hm
        obtain ⟨_, hr⟩ := hq q hm
        exact ⟨by omega, hr⟩)
      have hfirst : (1 + p) * b ≤ p * (b + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one]
        omega
      rw [← Finset.mul_prod_erase Q (fun q => 1 + q) hp,
        ← Finset.mul_prod_erase Q (fun q => q) hp]
      simp only [progression]
      calc
        _ = ((1 + p) * b) * ((∏ q ∈ Q.erase p, (1 + q)) * progression k (b + 6)) := by ac_rfl
        _ ≤ (p * (b + 1)) * ((∏ q ∈ Q.erase p, q) * progression k (b + 6 + 1)) :=
          Nat.mul_le_mul hfirst hrest
        _ = _ := by ac_rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simpa using progression_mono (k + 1) (Nat.le_succ b)

set_option maxRecDepth 4096 in
lemma finite_bound : ∀ a : Fin 49, 2 ≤ a.val →
    (1 + 2 ^ a.val) * progression (a.val + 1) 8 <
      (2 * 2 ^ a.val) * progression (a.val + 1) 7 := by
  decide +kernel

lemma component_residue {n q : ℕ} (h : ¬ 3 ∣ n) (hd : q ∣ n) (hs : 1 + q ∣ 2 * n) :
    q % 3 = 1 := by
  have hz : ¬ 3 ∣ q := fun hq => h (hq.trans hd)
  have ht : ¬ 3 ∣ 1 + q := by
    intro hq
    rcases Nat.prime_three.dvd_mul.mp (hq.trans hs) with hbad | hbad
    · norm_num at hbad
    · exact h hbad
  omega

lemma even_exponent {a : ℕ} (h : 2 ^ a % 3 = 1) : Even a := by
  by_contra hn
  obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.mp hn
  have hfour : (2 ^ 2) ^ i % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [hi, pow_succ, pow_mul, Nat.mul_mod, hfour] at h
  contradiction

end OMA.FreiExponent

open OMA.FreiExponent OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R41.H1 := by
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  have ha : 5 ≤ a := by
    by_contra! hs
    rcases small_two_exponent hn hs with rfl | rfl | rfl <;> norm_num at h3
  obtain ⟨Q, hodd, _, hself, hsum⟩ := odd_component_data hn
  change n = 2 ^ a * (∏ q ∈ Q, q) at hself
  change (if a = 0 then 1 else 1 + 2 ^ a) * (∏ q ∈ Q, (1 + q)) = 2 * n at hsum
  rw [if_neg (show a ≠ 0 by omega)] at hsum
  have heven : Even a := by
    apply even_exponent
    apply component_residue h3
    · rw [hself]
      exact dvd_mul_right _ _
    · rw [← hsum]
      exact dvd_mul_right _ _
  refine ⟨heven, ?_, ?_⟩
  · by_contra! hsmall
    change a < 50 at hsmall
    have hmod : ∀ q ∈ Q, 7 ≤ q ∧ q % 6 = 1 := by
      intro q hq
      have hr : q % 3 = 1 := by
        apply component_residue h3
        · rw [hself]
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hq) _
        · rw [← hsum]
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => 1 + x) hq) _
      obtain ⟨⟨t, ht⟩, hlo⟩ := hodd q hq
      exact ⟨by omega, by omega⟩
    have hd : 2 ^ Q.card ∣ ∏ q ∈ Q, (1 + q) := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro q hq
      exact (odd_one.add_odd (hodd q hq).1).two_dvd
    have hd' : 2 ^ Q.card ∣ 2 * n := by
      rw [← hsum]
      exact dvd_mul_of_dvd_right hd _
    have hc := (Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.mul_ne_zero (by decide) hn.2.ne')).mp hd'
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self] at hc
    have hupper := component_bound (a + 1) 7 Q (by change Q.card ≤ n.factorization 2 + 1; omega) hmod
    obtain ⟨t, ht⟩ := heven
    have hnum := finite_bound ⟨a, by omega⟩ (by change 2 ≤ a; omega)
    change (1 + 2 ^ a) * progression (a + 1) 8 <
      (2 * 2 ^ a) * progression (a + 1) 7 at hnum
    let P := ∏ q ∈ Q, q
    let S := ∏ q ∈ Q, (1 + q)
    let D := progression (a + 1) 7
    let U := progression (a + 1) 8
    change S * D ≤ P * U at hupper
    change (1 + 2 ^ a) * U < (2 * 2 ^ a) * D at hnum
    have hP : 0 < P := Finset.prod_pos fun q hq => by have := (hodd q hq).2; omega
    have hbal : (1 + 2 ^ a) * S = 2 * (2 ^ a * P) := hsum.trans (congrArg (2 * ·) hself)
    have hlt : (1 + 2 ^ a) * (P * U) < (1 + 2 ^ a) * (S * D) := calc
      _ = ((1 + 2 ^ a) * U) * P := by ac_rfl
      _ < ((2 * 2 ^ a) * D) * P := Nat.mul_lt_mul_of_pos_right hnum hP
      _ = (2 * (2 ^ a * P)) * D := by ac_rfl
      _ = _ := by rw [← hbal, Nat.mul_assoc]
    exact (not_lt_of_ge (Nat.mul_le_mul_left _ hupper)) hlt
  · intro p hp _
    apply component_residue h3 (Nat.ordProj_dvd n p)
    obtain ⟨_, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod hn.2.ne'] at hs
    rw [← hs]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp

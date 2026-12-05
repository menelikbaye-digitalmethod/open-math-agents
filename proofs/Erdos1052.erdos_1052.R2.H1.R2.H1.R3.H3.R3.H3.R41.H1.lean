import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R3_H3_R41

/-! The odd components of a unitary perfect number prime to three lie in the
progression starting at seven with step six. Bounding their product of abundancy
ratios along that progression gives a lower bound for the exponent of two. -/

namespace Erdos1052Frei

open OMA.R_Erdos1052_erdos_1052_R2

lemma component_residue {q n : ℕ} (hn : ¬ 3 ∣ n) (hq : q ∣ n)
    (hs : 1 + q ∣ 2 * n) : q % 3 = 1 := by
  have h₀ : ¬ 3 ∣ q := fun h => hn (h.trans hq)
  have h₁ : ¬ 3 ∣ 1 + q := fun h =>
    hn ((Nat.prime_three.dvd_mul.mp (h.trans hs)).resolve_left (by decide))
  omega

-- The factors run from 6b + d to 6(b + j - 1) + d in steps of six.
def progressionProduct (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j + 1, b => (6 * b + d) * progressionProduct d j (b + 1)

lemma component_product_bound (j b : ℕ) (Q : Finset ℕ) (hcard : Q.card ≤ j)
    (hQ : ∀ q ∈ Q, 6 * b + 1 ≤ q ∧ q % 6 = 1) :
    (∏ q ∈ Q, (1 + q)) * progressionProduct 1 j b ≤
      (∏ q ∈ Q, q) * progressionProduct 2 j b := by
  induction j generalizing b Q with
  | zero =>
    have he : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he, progressionProduct]
  | succ j ih =>
    by_cases hne : Q.Nonempty
    · let p := Q.min' hne
      have hp : p ∈ Q := Finset.min'_mem _ _
      have hfirst := hQ p hp
      have hnext : ∀ q ∈ Q.erase p, 6 * (b + 1) + 1 ≤ q ∧ q % 6 = 1 := by
        intro q hq
        obtain ⟨hqp, hmem⟩ := Finset.mem_erase.mp hq
        have hpq : p ≤ q := Finset.min'_le _ _ hmem
        have hres := (hQ q hmem).2
        exact ⟨by omega, hres⟩
      have hrest := ih (b + 1) (Q.erase p) (by rw [Finset.card_erase_of_mem hp]; omega) hnext
      have hlocal : (1 + p) * (6 * b + 1) ≤ p * (6 * b + 2) := by
        nlinarith only [hfirst.1]
      rw [← Finset.mul_prod_erase Q (fun q => 1 + q) hp,
        ← Finset.mul_prod_erase Q (fun q => q) hp, progressionProduct, progressionProduct]
      convert Nat.mul_le_mul hlocal hrest using 1 <;> ac_rfl
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      subst Q
      have hrest := ih (b + 1) ∅ (by simp) (by simp)
      simp only [Finset.prod_empty, one_mul] at hrest ⊢
      exact Nat.mul_le_mul (by omega : 6 * b + 1 ≤ 6 * b + 2) hrest

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma small_exponent_bound :
    ∀ a ∈ Finset.range 49, 0 < a →
      (1 + 2 ^ a) * progressionProduct 2 (a + 1) 1 <
        (2 * 2 ^ a) * progressionProduct 1 (a + 1) 1 := by
  decide +kernel

end Erdos1052Frei

open Erdos1052Frei OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R3_H3_R41.H1 := by
  intro n hn hn3
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  change Even a ∧ 50 ≤ a ∧ _
  have ha : 0 < a := by
    by_contra! h
    have hsmall : n.factorization 2 < 5 := by change a < 5; omega
    rcases small_two_exponent hn hsmall with rfl | rfl | rfl <;> norm_num at hn3
  obtain ⟨Q, hodd, _, hself, hsum⟩ := odd_component_data hn
  change n = 2 ^ a * (∏ q ∈ Q, q) at hself
  change (if a = 0 then 1 else 1 + 2 ^ a) * (∏ q ∈ Q, (1 + q)) = 2 * n at hsum
  rw [if_neg ha.ne'] at hsum
  have htwo : 2 ^ a % 3 = 1 := component_residue hn3
    (by rw [hself]; exact dvd_mul_right _ _)
    (by rw [← hsum]; exact dvd_mul_right _ _)
  have heven : Even a := by
    by_contra h
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at htwo
    norm_num at htwo
  refine ⟨heven, ?_, ?_⟩
  · have hQ : ∀ q ∈ Q, 6 * 1 + 1 ≤ q ∧ q % 6 = 1 := by
      intro q hq
      have hmod : q % 3 = 1 := component_residue hn3
        ((Finset.dvd_prod_of_mem (fun i => i) hq).trans (by rw [hself]; exact dvd_mul_left _ _))
        ((Finset.dvd_prod_of_mem (fun i => 1 + i) hq).trans (by rw [← hsum]; exact dvd_mul_left _ _))
      obtain ⟨⟨k, hk⟩, hq3⟩ := hodd q hq
      constructor <;> omega
    have hdvd : 2 ^ Q.card ∣ ∏ q ∈ Q, (1 + q) := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro q hq
      obtain ⟨k, hk⟩ := (hodd q hq).1
      omega
    have hdvd' : 2 ^ Q.card ∣ 2 * n :=
      hdvd.trans (by rw [← hsum]; exact dvd_mul_left _ _)
    have hcard := (Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.mul_ne_zero (by decide) hn.2.ne')).mp hdvd'
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self] at hcard
    have hbound := component_product_bound (a + 1) 1 Q (by simpa [a, Nat.add_comm] using hcard) hQ
    by_contra! hsmall
    obtain ⟨k, hk⟩ := heven
    have hcert := small_exponent_bound a (Finset.mem_range.mpr (by omega)) ha
    let v := ∏ q ∈ Q, q
    let u := ∏ q ∈ Q, (1 + q)
    let D := progressionProduct 1 (a + 1) 1
    let N := progressionProduct 2 (a + 1) 1
    have hv : 0 < v := Finset.prod_pos fun q hq => by have := (hodd q hq).2; omega
    change u * D ≤ v * N at hbound
    change (1 + 2 ^ a) * N < 2 * 2 ^ a * D at hcert
    have hbal : (1 + 2 ^ a) * u = 2 * (2 ^ a * v) := hsum.trans (congrArg (2 * ·) hself)
    exact (lt_irrefl ((2 * 2 ^ a * D) * v)) (calc
      (2 * 2 ^ a * D) * v = ((1 + 2 ^ a) * u) * D := by rw [hbal]; ac_rfl
      _ = (1 + 2 ^ a) * (u * D) := by ac_rfl
      _ ≤ (1 + 2 ^ a) * (v * N) := Nat.mul_le_mul_left _ hbound
      _ = ((1 + 2 ^ a) * N) * v := by ac_rfl
      _ < (2 * 2 ^ a * D) * v := Nat.mul_lt_mul_of_pos_right hcert hv)
  · intro p hp _
    obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod hnpos.ne'] at hprod
    apply component_residue hn3
    · exact (Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hp).trans
        (dvd_of_eq (prod_primeFactors_pow_self hnpos.ne'))
    · rw [← hprod]
      exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp

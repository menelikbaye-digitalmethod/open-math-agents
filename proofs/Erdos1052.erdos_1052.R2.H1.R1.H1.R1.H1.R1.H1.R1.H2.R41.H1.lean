import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R41

/-!
For a unitary perfect number prime to three, each odd component is one modulo six.
The unitary divisor sum bounds the number of odd components by one plus the exponent
of two. Comparing their product of abundancy ratios with that of the smallest
possible components excludes every exponent below fifty.
-/

namespace OMA.Erdos1052ComponentBound

open OMA.R_Erdos1052_erdos_1052_R2

def progressionProd : ℕ → ℕ → ℕ
  | _, 0 => 1
  | b, k + 1 => b * progressionProd (b + 6) k

lemma progressionProd_mono {b c : ℕ} (h : b ≤ c) (k : ℕ) :
    progressionProd b k ≤ progressionProd c k := by
  induction k generalizing b c with
  | zero => exact le_rfl
  | succ k ih => exact Nat.mul_le_mul h (ih (Nat.add_le_add_right h 6))

-- Compare the ratios after clearing denominators. Removing the least component
-- advances the lower bound for the remaining components by six.
lemma bound_product (Q : Finset ℕ) (b k : ℕ) (hcard : Q.card ≤ k)
    (hQ : ∀ q ∈ Q, b ≤ q ∧ q % 6 = 1) :
    (∏ q ∈ Q, (1 + q)) * progressionProd b k ≤
      (∏ q ∈ Q, q) * progressionProd (b + 1) k := by
  induction k generalizing Q b with
  | zero =>
    have h : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [h, progressionProd]
  | succ k ih =>
    by_cases h : Q.Nonempty
    · let m := Q.min' h
      have hm : m ∈ Q := Finset.min'_mem Q h
      obtain ⟨hb, hmres⟩ := hQ m hm
      have hnext : ∀ q ∈ Q.erase m, b + 6 ≤ q ∧ q % 6 = 1 := by
        intro q hq
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
        have hmq : m ≤ q := Finset.min'_le Q q hmem
        have hres := (hQ q hmem).2
        exact ⟨by omega, hres⟩
      have hsize := Finset.card_erase_add_one hm
      have hrest := ih (Q.erase m) (b + 6) (by omega) hnext
      have hfactor : (1 + m) * b ≤ m * (b + 1) := by nlinarith only [hb]
      rw [← Finset.mul_prod_erase Q (fun q => 1 + q) hm,
        ← Finset.mul_prod_erase Q (fun q => q) hm]
      simp only [progressionProd]
      rw [show b + 1 + 6 = b + 6 + 1 by omega]
      calc
        _ = ((1 + m) * b) * ((∏ q ∈ Q.erase m, (1 + q)) * progressionProd (b + 6) k) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul hfactor hrest
        _ = _ := by ac_rfl
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp h
      simpa only [hEmpty, Finset.prod_empty, one_mul] using
        (progressionProd_mono (b := b) (c := b + 1) (by omega) (k + 1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma small_exponents : ∀ a ∈ Finset.range 50,
    (if a = 0 then 1 else 1 + 2 ^ a) * progressionProd 8 (a + 1) <
      (2 * 2 ^ a) * progressionProd 7 (a + 1) := by
  decide +kernel

lemma residue {q n : ℕ} (hthree : ¬ 3 ∣ n) (hd : q ∣ n) (hs : 1 + q ∣ 2 * n) :
    q % 3 = 1 := by
  have hq : ¬ 3 ∣ q := fun h => hthree (h.trans hd)
  have ht : ¬ 3 ∣ 2 * n := by omega
  have hq' : ¬ 3 ∣ 1 + q := fun h => ht (h.trans hs)
  omega

lemma exponent_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hthree : ¬ 3 ∣ n) :
    50 ≤ n.factorization 2 := by
  let a := n.factorization 2
  let t : ℕ := if a = 0 then 1 else 1 + 2 ^ a
  obtain ⟨Q, hodd, _, hself, hsum⟩ := odd_component_data hn
  change n = 2 ^ a * ∏ q ∈ Q, q at hself
  change t * (∏ q ∈ Q, (1 + q)) = 2 * n at hsum
  have hres : ∀ q ∈ Q, 7 ≤ q ∧ q % 6 = 1 := by
    intro q hq
    have hd : q ∣ n := hself ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hq) _
    have hs : 1 + q ∣ 2 * n := hsum ▸ dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun x => 1 + x) hq) _
    have hr := residue hthree hd hs
    obtain ⟨⟨j, hj⟩, hge⟩ := hodd q hq
    omega
  have hpow : 2 ^ Q.card ∣ ∏ q ∈ Q, (1 + q) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    rw [add_comm, ← even_iff_two_dvd]
    exact (hodd q hq).1.add_one
  have hdvd : 2 ^ Q.card ∣ 2 * n := hsum ▸ dvd_mul_of_dvd_right hpow t
  have hc := (Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero (by decide : 2 ≠ 0) hn.2.ne')).mp hdvd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hc
  have hcard : Q.card ≤ a + 1 := by simpa [a, Nat.add_comm] using hc
  have hbound := bound_product Q 7 (a + 1) hcard hres
  by_contra! hlt
  have hcert := small_exponents a (Finset.mem_range.mpr hlt)
  change t * progressionProd 8 (a + 1) < (2 * 2 ^ a) * progressionProd 7 (a + 1) at hcert
  have hpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q hq => by
    have := (hodd q hq).2
    omega
  have hlt' : (t * (∏ q ∈ Q, (1 + q))) * progressionProd 7 (a + 1) <
      (2 * (2 ^ a * ∏ q ∈ Q, q)) * progressionProd 7 (a + 1) := calc
    _ = t * ((∏ q ∈ Q, (1 + q)) * progressionProd 7 (a + 1)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left t hbound
    _ = (t * progressionProd 8 (a + 1)) * (∏ q ∈ Q, q) := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right hcert hpos
    _ = _ := by ac_rfl
  rw [hsum, ← hself] at hlt'
  exact (lt_irrefl _ hlt')

end OMA.Erdos1052ComponentBound

open OMA.Erdos1052ComponentBound OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R41.H1 := by
  intro n hn hthree
  rw [← Nat.factorization_def n Nat.prime_two]
  have h50 := exponent_bound hn hthree
  obtain ⟨_, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hn.2.ne'] at hsum
  have hd : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ∣ 2 * n :=
    fun p hp => hsum ▸ Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp
  refine ⟨?_, h50, fun p hp _ => residue hthree ?_ (hd p hp)⟩
  · by_contra h
    have hodd := Nat.not_even_iff_odd.mp h
    have h2 : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    have hd2 : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by simpa [add_comm] using hd 2 h2
    have hh := (odd_mult_one hodd).trans hd2
    omega
  · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn.2.ne').mpr le_rfl

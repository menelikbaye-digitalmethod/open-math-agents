import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H1_R41

/-! The odd prime powers of a unitary perfect number prime to three are spaced at least
six apart. Bounding their contribution to the unitary divisor sum forces the exponent
of two to be at least fifty. -/

namespace OMA.FreiBound

def progression : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, b => b * progression k (b + 6)

-- Compare the ratios (1 + q) / q by cross multiplication, starting at the least q.
lemma compare_products (Q : Finset ℕ) (b : ℕ)
    (hQ : ∀ q ∈ Q, b ≤ q ∧ q % 6 = 1) :
    (∏ q ∈ Q, (1 + q)) * progression Q.card b ≤
      (∏ q ∈ Q, q) * progression Q.card (b + 1) := by
  induction Q using Finset.induction_on_min generalizing b with
  | empty => simp [progression]
  | insert p S hmin ih =>
    have hp := hQ p (Finset.mem_insert_self _ _)
    have hnot : p ∉ S := fun h => (lt_irrefl p) (hmin p h)
    have htail := ih (b + 6) (fun q hq => by
      obtain ⟨_, hmod⟩ := hQ q (Finset.mem_insert_of_mem hq)
      have := hmin q hq
      exact ⟨by omega, hmod⟩)
    have hfirst : (1 + p) * b ≤ p * (b + 1) := by nlinarith [hp.1]
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot]
    simp only [progression]
    calc
      _ = ((1 + p) * b) * ((∏ q ∈ S, (1 + q)) * progression S.card (b + 6)) := by ac_rfl
      _ ≤ (p * (b + 1)) * ((∏ q ∈ S, q) * progression S.card (b + 6 + 1)) :=
        Nat.mul_le_mul hfirst htail
      _ = _ := by
        rw [show b + 6 + 1 = b + 1 + 6 by omega]
        ac_rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma finite_bound :
    ∀ a ∈ Finset.range 50, ∀ k ∈ Finset.range (a + 2),
      (if a = 0 then 1 else 1 + 2 ^ a) * progression k 8 <
        2 * 2 ^ a * progression k 7 := by
  decide +kernel

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1

lemma power_residue {n q : ℕ} (hn : ¬ 3 ∣ n) (hd : q ∣ n)
    (hs : 1 + q ∣ 2 * n) : q % 3 = 1 := by
  have h₀ : ¬ 3 ∣ q := fun h => hn (h.trans hd)
  have h₁ : ¬ 3 ∣ 1 + q := by
    intro h
    have := h.trans hs
    omega
  omega

lemma exact_power_residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  apply power_residue h3 (Nat.ordProj_dvd n p)
  rw [← hsum]
  exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp

lemma two_exponent_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    Even (n.factorization 2) ∧ 50 ≤ n.factorization 2 := by
  let a := n.factorization 2
  let t := if a = 0 then 1 else 1 + 2 ^ a
  obtain ⟨Q, hodd, _, hself, hsum⟩ := odd_component_data hn
  change n = 2 ^ a * (∏ q ∈ Q, q) at hself
  change t * (∏ q ∈ Q, (1 + q)) = 2 * n at hsum
  have ht : t ∣ 2 * n := hsum ▸ dvd_mul_right _ _
  have heven : Even a := by
    rw [Nat.even_iff]
    by_contra h
    have ho : a % 2 = 1 := by omega
    have ha : a ≠ 0 := by omega
    have hdiv : 3 ∣ t := by simpa [t, ha, add_comm] using three_dvd_of_odd ho
    have := hdiv.trans ht
    omega
  refine ⟨heven, ?_⟩
  have hcard : Q.card ≤ a + 1 := by
    have hpow : 2 ^ Q.card ∣ ∏ q ∈ Q, (1 + q) := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro q hq
      rw [add_comm, ← even_iff_two_dvd]
      exact (hodd q hq).1.add_one
    have hd : 2 ^ Q.card ∣ 2 * n := hsum ▸ hpow.trans (dvd_mul_left _ _)
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.mul_ne_zero (by decide : 2 ≠ 0) hn.2.ne')).mp hd
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self] at hle
    dsimp [a]
    omega
  have hQ : ∀ q ∈ Q, 7 ≤ q ∧ q % 6 = 1 := by
    intro q hq
    have hd : q ∣ n :=
      hself ▸ (Finset.dvd_prod_of_mem (fun r : ℕ => r) hq).trans (dvd_mul_left _ _)
    have hs : 1 + q ∣ 2 * n :=
      hsum ▸ (Finset.dvd_prod_of_mem (fun r => 1 + r) hq).trans (dvd_mul_left _ _)
    have hmod := power_residue h3 hd hs
    obtain ⟨⟨i, hi⟩, hge⟩ := hodd q hq
    constructor <;> omega
  change 50 ≤ a
  by_contra! ha
  have hcmp := compare_products Q 7 hQ
  have hcert := finite_bound a (Finset.mem_range.mpr ha) Q.card
    (Finset.mem_range.mpr (by omega))
  have hpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q hq => by
    have := (hodd q hq).2
    omega
  have contra : (2 * 2 ^ a * progression Q.card 7) * (∏ q ∈ Q, q) ≤
      (t * progression Q.card 8) * (∏ q ∈ Q, q) := calc
    _ = (2 * n) * progression Q.card 7 := by rw [hself]; ac_rfl
    _ = t * ((∏ q ∈ Q, (1 + q)) * progression Q.card 7) := by rw [← hsum, mul_assoc]
    _ ≤ t * ((∏ q ∈ Q, q) * progression Q.card 8) := Nat.mul_le_mul_left _ hcmp
    _ = _ := by ac_rfl
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hcert hpos)) contra

end OMA.FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H1_R41.H1 := by
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  obtain ⟨he, hge⟩ := OMA.FreiBound.two_exponent_bounds hn h3
  exact ⟨he, hge, fun _ hp _ => OMA.FreiBound.exact_power_residue hn h3 hp⟩

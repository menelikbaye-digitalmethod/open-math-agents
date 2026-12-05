import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H3_R41

/-! Bounds for the odd prime powers of a unitary perfect number coprime to three. -/

namespace FreiBound1052

-- Products along the progression k, k + 6, ... of length m.
def progression (k m : ℕ) : ℕ :=
  match m with
  | 0 => 1
  | j + 1 => k * progression (k + 6) j

lemma progression_mono (k m : ℕ) : progression k m ≤ progression (k + 1) m := by
  induction m generalizing k with
  | zero => simp [progression]
  | succ m ih =>
    simpa only [progression, Nat.add_right_comm k 1 6] using
      Nat.mul_le_mul (Nat.le_succ k) (ih (k + 6))

-- Remove the least component. The next component must be at least six larger.
lemma bound_components (Q : Finset ℕ) (k m : ℕ) (hc : Q.card ≤ m)
    (hQ : ∀ q ∈ Q, k ≤ q ∧ q % 6 = k % 6) :
    (∏ q ∈ Q, (1 + q)) * progression k m ≤
      (∏ q ∈ Q, q) * progression (k + 1) m := by
  induction m generalizing k Q with
  | zero =>
    have h : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [h, progression]
  | succ m ih =>
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · simpa using progression_mono k (m + 1)
    let q := Q.min' hne
    have hq : q ∈ Q := Finset.min'_mem _ _
    obtain ⟨hkq, hmod⟩ := hQ q hq
    have hcard : (Q.erase q).card ≤ m := by
      rw [Finset.card_erase_of_mem hq]
      omega
    have hrest := ih (Q.erase q) (k + 6) hcard (by
      intro x hx
      obtain ⟨hxq, hxQ⟩ := Finset.mem_erase.mp hx
      have hle : q ≤ x := Finset.min'_le _ _ hxQ
      have := (hQ x hxQ).2
      constructor <;> omega)
    have hstep : (1 + q) * k ≤ q * (k + 1) := by nlinarith
    rw [← Finset.mul_prod_erase Q (fun x => 1 + x) hq,
      ← Finset.mul_prod_erase Q (fun x => x) hq, progression, progression]
    simpa only [Nat.add_right_comm k 1 6, mul_comm, mul_left_comm, mul_assoc] using
      Nat.mul_le_mul hstep hrest

-- Cross-multiply the product bound for each even exponent below fifty.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma finite_bound : ∀ i : Fin 25,
    let a := 2 * i.val
    (if a = 0 then 1 else 1 + 2 ^ a) * progression 8 (a + 1) <
      2 * 2 ^ a * progression 7 (a + 1) := by
  decide +kernel

lemma component_residue {q n : ℕ} (h3 : ¬ 3 ∣ n)
    (hd : q ∣ n) (hs : 1 + q ∣ 2 * n) : q % 3 = 1 := by
  have h0 : ¬ 3 ∣ q := fun h => h3 (h.trans hd)
  have h2 : ¬ 3 ∣ 2 * n := by omega
  have h1 : ¬ 3 ∣ 1 + q := fun h => h2 (h.trans hs)
  omega

-- Every odd component contributes a factor of two to the unitary divisor sum.
lemma count_components {Q : Finset ℕ} {n t : ℕ} (hn : 0 < n)
    (hodd : ∀ q ∈ Q, Odd q) (hs : t * (∏ q ∈ Q, (1 + q)) = 2 * n) :
    Q.card ≤ n.factorization 2 + 1 := by
  have hd : 2 ^ Q.card ∣ ∏ q ∈ Q, (1 + q) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    rw [add_comm, ← even_iff_two_dvd]
    exact (hodd q hq).add_one
  have hd' : 2 ^ Q.card ∣ 2 * n := hs ▸ hd.trans (dvd_mul_left _ _)
  have hh := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) hn.ne')).mp hd'
  rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hh
  omega

end FreiBound1052

open FreiBound1052
open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H3_R41.H1 := by
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  let t := if a = 0 then 1 else 1 + 2 ^ a
  change Even a ∧ 50 ≤ a ∧ _
  obtain ⟨Q, hQ, _, hself, hsum⟩ := odd_component_data hn
  change n = 2 ^ a * (∏ q ∈ Q, q) at hself
  change t * (∏ q ∈ Q, (1 + q)) = 2 * n at hsum
  have h3two : ¬ 3 ∣ 2 * n := by omega
  have he : Even a := by
    rw [Nat.even_iff]
    by_contra ho
    have hd := three_dvd_of_odd (by omega : a % 2 = 1)
    have ha0 : a ≠ 0 := by omega
    have hdt : 3 ∣ t := by simpa [t, ha0, add_comm] using hd
    apply h3two
    rw [← hsum]
    exact dvd_mul_of_dvd_left hdt _
  refine ⟨he, ?_, ?_⟩
  · have hc := count_components hn.2 (fun q hq => (hQ q hq).1) hsum
    have hb := bound_components Q 7 (a + 1) hc (by
      intro q hq
      have hd : q ∣ n := by
        rw [hself]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x) hq) _
      have hs : 1 + q ∣ 2 * n := by
        rw [← hsum]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => 1 + x) hq) _
      have hr := component_residue h3 hd hs
      obtain ⟨⟨j, hj⟩, hge⟩ := hQ q hq
      constructor <;> omega)
    by_contra! hsmall
    obtain ⟨i, hi⟩ := he
    have hai : 2 * i = a := by omega
    have hf := finite_bound ⟨i, by omega⟩
    change (if 2 * i = 0 then 1 else 1 + 2 ^ (2 * i)) * progression 8 (2 * i + 1) <
      2 * 2 ^ (2 * i) * progression 7 (2 * i + 1) at hf
    rw [hai] at hf
    let b := ∏ q ∈ Q, q
    have hbpos : 0 < b := Finset.prod_pos fun q hq => by
      have := (hQ q hq).2
      omega
    apply hf.not_ge
    apply Nat.le_of_mul_le_mul_left _ hbpos
    calc
      b * (2 * 2 ^ a * progression 7 (a + 1)) = (2 * n) * progression 7 (a + 1) := by
        rw [hself]
        dsimp only [b]
        ac_rfl
      _ = t * ((∏ q ∈ Q, (1 + q)) * progression 7 (a + 1)) := by rw [← hsum, mul_assoc]
      _ ≤ t * (b * progression 8 (a + 1)) := Nat.mul_le_mul_left t hb
      _ = b * (t * progression 8 (a + 1)) := by ac_rfl
  · intro p hp _
    apply component_residue h3
    · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn.2.ne').mpr le_rfl
    · obtain ⟨hnpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
      rw [sum_udiv_eq_prod hnpos.ne'] at hs
      rw [← hs]
      exact Finset.dvd_prod_of_mem (fun x : ℕ => 1 + x ^ n.factorization x) hp

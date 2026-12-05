import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1_H2_R41

/-! Bounds for the odd prime powers in a unitary perfect number coprime to three. -/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

namespace OMA.FreiProductBound

/-- Product of the first k terms of the progression starting at b with step six. -/
def stepProd : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, b => b * stepProd k (b + 6)

lemma stepProd_mono (k b c : ℕ) (h : b ≤ c) : stepProd k b ≤ stepProd k c := by
  induction k generalizing b c with
  | zero => rfl
  | succ k ih => exact Nat.mul_le_mul h (ih _ _ (by omega))

/-- Compare the product of the ratios (q + 1) / q after clearing denominators. -/
lemma spaced_product (k b : ℕ) (Q : Finset ℕ) (hc : Q.card ≤ k)
    (hQ : ∀ q ∈ Q, b ≤ q ∧ q % 6 = 1) :
    (∏ q ∈ Q, (1 + q)) * stepProd k b ≤
      (∏ q ∈ Q, q) * stepProd k (b + 1) := by
  induction k generalizing Q b with
  | zero =>
    have he : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he, stepProd]
  | succ k ih =>
    by_cases hne : Q.Nonempty
    · let p := Q.min' hne
      have hp : p ∈ Q := Q.min'_mem hne
      have hb := (hQ p hp).1
      have hpmod := (hQ p hp).2
      have hc' : (Q.erase p).card ≤ k := by
        rw [Finset.card_erase_of_mem hp]
        omega
      have hrest := ih (b + 6) (Q.erase p) hc' (by
        intro q hq
        obtain ⟨hne', hmem⟩ := Finset.mem_erase.mp hq
        have hle : p ≤ q := Q.min'_le q hmem
        have hmod := (hQ q hmem).2
        exact ⟨by omega, hmod⟩)
      have hpoint : (1 + p) * b ≤ p * (b + 1) := by nlinarith only [hb]
      rw [← Finset.mul_prod_erase Q (fun q => 1 + q) hp,
        ← Finset.mul_prod_erase Q (fun q => q) hp]
      change ((1 + p) * _) * (b * _) ≤ (p * _) * ((b + 1) * _)
      calc
        _ = ((1 + p) * b) * ((∏ q ∈ Q.erase p, (1 + q)) * stepProd k (b + 6)) := by ac_rfl
        _ ≤ (p * (b + 1)) * ((∏ q ∈ Q.erase p, q) * stepProd k (b + 6 + 1)) :=
          Nat.mul_le_mul hpoint hrest
        _ = _ := by rw [show b + 6 + 1 = b + 1 + 6 by omega]; ac_rfl
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      simpa [he] using stepProd_mono (k + 1) b (b + 1) (by omega)

lemma small_certificate : ∀ i : Fin 49,
    (if i.val = 0 then 1 else 1 + 2 ^ i.val) * stepProd (i.val + 1) 8 <
      2 * 2 ^ i.val * stepProd (i.val + 1) 7 := by
  decide +kernel

lemma residue {q n : ℕ} (hn : ¬ 3 ∣ n) (hd : q ∣ n) (hs : 1 + q ∣ 2 * n) :
    q % 3 = 1 := by
  have h0 : ¬ 3 ∣ q := fun h => hn (h.trans hd)
  have h2 : ¬ 3 ∣ 2 * n := by omega
  have h1 : ¬ 3 ∣ 1 + q := fun h => h2 (h.trans hs)
  omega

end OMA.FreiProductBound

open OMA.FreiProductBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1_H2_R41.H1 := by
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  let t : ℕ := if a = 0 then 1 else 1 + 2 ^ a
  obtain ⟨Q, hodd, _, hself, hsum⟩ := odd_component_data hn
  change n = 2 ^ a * (∏ q ∈ Q, q) at hself
  change t * (∏ q ∈ Q, (1 + q)) = 2 * n at hsum
  have ht : t ∣ 2 * n := hsum ▸ dvd_mul_right _ _
  have he : Even a := by
    by_contra h
    have ho : Odd a := Nat.not_even_iff_odd.mp h
    have ha : a ≠ 0 := by
      intro hz
      simp [hz] at ho
    have hx := ho.nat_add_dvd_pow_add_pow 2 1
    have hd : 3 ∣ t := by simpa [t, ha, add_comm] using hx
    have := hd.trans ht
    omega
  refine ⟨he, ?_, ?_⟩
  · change 50 ≤ a
    by_contra! hsmall
    obtain ⟨d, hd⟩ := he
    have ha : a < 49 := by omega
    have hshift : (∏ q ∈ Q, (1 + q)) ∣ 2 * n := hsum ▸ dvd_mul_left _ _
    have hprod : (∏ q ∈ Q, q) ∣ n := hself.symm ▸ dvd_mul_left _ _
    have hQ : ∀ q ∈ Q, 7 ≤ q ∧ q % 6 = 1 := by
      intro q hq
      obtain ⟨⟨j, hj⟩, hlow⟩ := hodd q hq
      have hm := residue h3 ((Finset.dvd_prod_of_mem (fun x => x) hq).trans hprod)
        ((Finset.dvd_prod_of_mem (fun x => 1 + x) hq).trans hshift)
      omega
    have hpow : 2 ^ Q.card ∣ 2 * n := by
      apply dvd_trans _ hshift
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (odd_one.add_odd (hodd q hq).1).two_dvd
    have hc := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp hpow
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self] at hc
    have hb := spaced_product (a + 1) 7 Q (by simpa [a, add_comm] using hc) hQ
    have hineq : (2 * 2 ^ a * stepProd (a + 1) 7) * (∏ q ∈ Q, q) ≤
        (t * stepProd (a + 1) 8) * (∏ q ∈ Q, q) := by
      calc
        _ = (2 * n) * stepProd (a + 1) 7 := by rw [hself]; ac_rfl
        _ = t * ((∏ q ∈ Q, (1 + q)) * stepProd (a + 1) 7) := by rw [← hsum]; ac_rfl
        _ ≤ t * ((∏ q ∈ Q, q) * stepProd (a + 1) 8) := Nat.mul_le_mul_left t hb
        _ = _ := by ac_rfl
    have hpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q hq => by have := (hQ q hq).1; omega
    exact (Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_right hineq hpos)) (small_certificate ⟨a, ha⟩)
  · intro p hp _
    obtain ⟨hpos, hbal⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod hpos.ne'] at hbal
    apply residue h3
    · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hpos.ne').mpr le_rfl
    · rw [← hbal]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp

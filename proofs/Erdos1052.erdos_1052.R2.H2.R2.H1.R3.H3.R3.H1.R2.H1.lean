import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R3.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R3.H1.R2
-- Credit: @muhuuh
-- p, r ≡ 1 mod 8 give 1 + p ≡ 2 mod 8, so the odd part of 1 + p is (1 + p)/2 ≡ 1 mod 4 (same for r).
-- Pull p and r out of both products of the budget and cancel p·r against 2^a + 1: the two halves divide
-- c · ∏ over the rest. A prime q of the rest dividing the gcd g would give q² | c · ∏ rest with q ∤ c,
-- but q occurs once in the product of distinct primes; so g² is coprime to the rest and g² | c.

namespace OMA.MW91901

lemma odd_part_eq (q : ℕ) (h : (1 + q) % 4 = 2) : ordCompl[2] (1 + q) = (1 + q) / 2 := by
  obtain ⟨m, hm, hmo⟩ : ∃ m, 1 + q = 2 * m ∧ ¬ 2 ∣ m := ⟨(1 + q) / 2, by omega, by omega⟩
  have hm0 : m ≠ 0 := by omega
  have hf : (1 + q).factorization 2 = 1 := by
    rw [hm, Nat.factorization_mul (by norm_num) hm0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hmo]
  rw [hf, pow_one]

lemma sq_not_dvd_prod (T : Finset ℕ) (hT : ∀ x ∈ T, x.Prime) (q : ℕ) (hq : q ∈ T) :
    ¬ q ^ 2 ∣ ∏ x ∈ T, x := by
  intro h
  have e := Finset.mul_prod_erase T (fun x => x) hq
  rw [← e, sq] at h
  have h' := Nat.dvd_of_mul_dvd_mul_left (hT q hq).pos h
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_finset_prod_iff (hT q hq).prime (fun x => x)).mp h'
  exact (Finset.ne_of_mem_erase hx)
    ((Nat.prime_dvd_prime_iff_eq (hT q hq) (hT x (Finset.mem_of_mem_erase hx))).mp hqx).symm

lemma cancel_pr {p r k Z c W : ℕ} (hp : 0 < p) (hr : 0 < r)
    (h : p * r * k * Z ∣ c * (p * (r * W))) : Z ∣ c * W := by
  have h' : (p * r) * (k * Z) ∣ (p * r) * (c * W) := by
    have l : p * r * k * Z = (p * r) * (k * Z) := by ring
    have rr : c * (p * (r * W)) = (p * r) * (c * W) := by ring
    rw [l, rr] at h
    exact h
  exact (Dvd.intro_left k rfl).trans (Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hp hr) h')

end OMA.MW91901

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H1_R2.H1 := by
  intro c a _ _ S hS hb p r hpS hrS hplt hpr h8p h8r
  have hp := (hS p hpS).1
  have hr := (hS r hrS).1
  have hp2 := hp.two_le
  have hr2 := hr.two_le
  have hp4 : (1 + p) % 4 = 2 := by omega
  have hr4 : (1 + r) % 4 = 2 := by omega
  have hrS' : r ∈ S.erase p := Finset.mem_erase.mpr ⟨by omega, hrS⟩
  have e1 := Finset.mul_prod_erase S (fun q => ordCompl[2] (1 + q)) hpS
  have e2 := Finset.mul_prod_erase (S.erase p) (fun q => ordCompl[2] (1 + q)) hrS'
  have e3 := Finset.mul_prod_erase S (fun q => q) hpS
  have e4 := Finset.mul_prod_erase (S.erase p) (fun q => q) hrS'
  rw [← e1, ← e2, ← e3, ← e4, OMA.MW91901.odd_part_eq p hp4,
    OMA.MW91901.odd_part_eq r hr4] at hb
  obtain ⟨k, hk⟩ := hpr
  rw [hk] at hb
  have h5 := OMA.MW91901.cancel_pr hp.pos hr.pos hb
  have hXY : (1 + p) / 2 * ((1 + r) / 2) ∣ c * ∏ q ∈ (S.erase p).erase r, q :=
    (Dvd.intro (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) (by ring)).trans h5
  refine ⟨by omega, by omega, hXY, ?_⟩
  have hg2 : (Nat.gcd ((1 + p) / 2) ((1 + r) / 2)) ^ 2 ∣ (1 + p) / 2 * ((1 + r) / 2) := by
    rw [sq]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hgcw := hg2.trans hXY
  have hTp : ∀ x ∈ (S.erase p).erase r, x.Prime := fun x hx =>
    (hS x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))).1
  have hcop : Nat.Coprime ((Nat.gcd ((1 + p) / 2) ((1 + r) / 2)) ^ 2)
      (∏ q ∈ (S.erase p).erase r, q) := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hqS : q ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
    have hqp : q.Prime := (hS q hqS).1
    have hqc : ¬ q ∣ c := fun h => (hS q hqS).2 (dvd_mul_of_dvd_right h _)
    rw [Nat.coprime_comm, hqp.coprime_iff_not_dvd]
    intro hqg
    have hq2 := (pow_dvd_pow_of_dvd hqg 2).trans hgcw
    have hq2' : q ^ 2 ∣ ∏ q ∈ (S.erase p).erase r, q :=
      (Nat.Coprime.pow_left 2 (hqp.coprime_iff_not_dvd.mpr hqc)).dvd_of_dvd_mul_left hq2
    exact OMA.MW91901.sq_not_dvd_prod _ hTp q hq hq2'
  exact hcop.dvd_of_dvd_mul_right hgcw

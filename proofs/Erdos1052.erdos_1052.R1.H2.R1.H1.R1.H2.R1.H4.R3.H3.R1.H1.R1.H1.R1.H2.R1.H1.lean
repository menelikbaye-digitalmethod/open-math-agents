import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R1.H1.R1.H1.R1.H2.R1.H1`
Suppose an odd prime `p ≡ 2 (mod 3)` divides `M = 1 + 17^e`. Every odd prime divisor of `M` divides
the right side of the balance identity, and neither `2` nor `17`, so it lies in `S`. Hence `p ∈ S`
is the unique element with `3 ∣ 1 + p`, and `p^2 ∤ M` because the elements of `S` are distinct
primes. As `e` is even, `M ≡ 2 (mod 4)` and `M ≡ 2 (mod 3)`, so `M = 2 p N'` with `N' ≡ 2 (mod 3)`.
A prime `r ≡ 2 (mod 3)` dividing `N'` is odd, differs from `p`, and lies in `S` with `3 ∣ 1 + r`:
a second such element, which contradicts uniqueness.
-/

namespace DeskFiveR1H2R1H1

open Finset

-- Copied from reductions/Erdos1052.erdos_1052.R1.H2.R1.lean (Adam Carter), where it is
-- `exists_prime_mod3`.
theorem prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

theorem kernel (u e : ℕ) (S : Finset ℕ) (he : Even e) (he0 : 0 < e)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17)
    (huniq : ∃! q, q ∈ S ∧ 3 ∣ 1 + q)
    (hbal : (1 + 2 ^ (4 * u)) * (1 + 17 ^ e) * (∏ q ∈ S, (1 + q)) =
      2 ^ (4 * u + 1) * 17 ^ e * (∏ q ∈ S, q))
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) : ¬ p ∣ 1 + 17 ^ e := by
  intro hdvd
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + 17 ^ e := ⟨_, rfl⟩
  rw [← hM] at hdvd hbal
  have hMR : M ∣ 2 ^ (4 * u + 1) * 17 ^ e * (∏ q ∈ S, q) :=
    hbal ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h17 : Nat.Prime 17 := by norm_num
  -- residues of M
  have hM4 : M % 4 = 2 := by
    have : 17 ^ e % 4 = 1 := by rw [Nat.pow_mod]; norm_num
    omega
  have hM3 : M % 3 = 2 := by
    obtain ⟨k, hk⟩ := he
    have h289 : 17 ^ e = 289 ^ k := by rw [hk, ← two_mul, pow_mul]; norm_num
    have : 289 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    omega
  have hM17 : M % 17 = 1 := by
    have : 17 ^ e % 17 = 0 := by
      rw [Nat.pow_mod]; simp [Nat.pos_iff_ne_zero.mp he0]
    omega
  -- every odd prime divisor of M lies in S
  have memS : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ M → r ∈ S := by
    intro r hr hr2 hrM
    have h := hrM.trans hMR
    rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)) hr2
      · have h' := (Nat.prime_dvd_prime_iff_eq hr h17).mp (hr.dvd_of_dvd_pow h)
        subst h'
        omega
    · obtain ⟨q, hqS, hrq⟩ := (Prime.dvd_finsetProd_iff hr.prime (fun q => q)).mp h
      have := (Nat.prime_dvd_prime_iff_eq hr (hS q hqS).1).mp hrq
      exact this ▸ hqS
  have hpS : p ∈ S := memS p hp hp2 hdvd
  obtain ⟨q0, -, hq0u⟩ := huniq
  have hpq0 : p = q0 := hq0u p ⟨hpS, by omega⟩
  -- p * p does not divide M
  have hsq : ¬ p * p ∣ M := by
    intro hpp
    have hcop2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    have hcop17 : Nat.Coprime p 17 := (Nat.coprime_primes hp h17).mpr (hS p hpS).2.2.2
    have hcop : Nat.Coprime p (2 ^ (4 * u + 1) * 17 ^ e) :=
      Nat.Coprime.mul_right (hcop2.pow_right _) (hcop17.pow_right _)
    have h1 : p * p ∣ ∏ q ∈ S, q :=
      (Nat.Coprime.mul hcop hcop).dvd_of_dvd_mul_left (hpp.trans hMR)
    rw [← mul_prod_erase S (fun q => q) hpS] at h1
    have h2 : p ∣ ∏ q ∈ S.erase p, q := Nat.dvd_of_mul_dvd_mul_left hp.pos h1
    obtain ⟨q, hqS, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q => q)).mp h2
    have hq := (Nat.prime_dvd_prime_iff_eq hp (hS q (mem_of_mem_erase hqS)).1).mp hpq
    exact (ne_of_mem_erase hqS) hq.symm
  -- M = 2 * p * N'
  have h2M : 2 ∣ M := by omega
  have h2pM : 2 * p ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)) h2M hdvd
  obtain ⟨N', hN'⟩ := h2pM
  have hN3 : N' % 3 = 2 := by
    have h := hM3
    rw [hN', Nat.mul_mod, Nat.mul_mod 2 p, hp3] at h
    norm_num at h
    omega
  obtain ⟨r, hr, hrN, hr3⟩ := prime_mod3 N' hN3
  have hr2 : r ≠ 2 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hrN
    have : M = 4 * (p * t) := by rw [hN', ht]; ring
    omega
  have hrp : r ≠ p := by
    rintro rfl
    apply hsq
    rw [hN']
    exact ⟨2 * (N' / r), by obtain ⟨t, ht⟩ := hrN; rw [ht, Nat.mul_div_cancel_left _ hr.pos]; ring⟩
  have hrM : r ∣ M := hN' ▸ dvd_mul_of_dvd_right hrN _
  have hrS : r ∈ S := memS r hr hr2 hrM
  have := hq0u r ⟨hrS, by omega⟩
  exact hrp (this.trans hpq0.symm)

end DeskFiveR1H2R1H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H1_R1_H2_R1 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H1_R1_H2_R1.H1 :=
  fun u e S he he0 hS huniq hbal p hp hp2 hp3 =>
    DeskFiveR1H2R1H1.kernel u e S he he0 hS huniq hbal p hp hp2 hp3


import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R1_H2_R1
import Mathlib

/-!
# Erdos366.erdos_366.variants.weaker.R1.H2.R1.H1: radical-smooth cube factors give 3-full numbers

Every prime `p` of `n` divides `n (n + 1) = R^3 k`, hence divides `R` (directly, or through `k`, whose
primes divide `R`). So `p^3 ∣ R^3 ∣ n (n + 1)`, and since `p^3` is coprime to `n + 1`, `p^3 ∣ n`.
The same argument applies to `n + 1`.
-/

namespace E366WeakerStep

lemma full_of (n m R k : ℕ) (hnm : Nat.Coprime n m) (h : n * m = R ^ 3 * k)
    (hk : ∀ p ∈ k.primeFactors, p ∣ R) (hk0 : 0 < k) : Nat.Full 3 n := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hpR : p ∣ R := by
    have h1 : p ∣ R ^ 3 * k := h ▸ dvd_mul_of_dvd_left hpn m
    rcases (Nat.Prime.dvd_mul hpp).mp h1 with h2 | h2
    · exact hpp.dvd_of_dvd_pow h2
    · exact hk p (Nat.mem_primeFactors.mpr ⟨hpp, h2, hk0.ne'⟩)
  have h3 : p ^ 3 ∣ n * m := h ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpR 3) k
  have hcop : Nat.Coprime (p ^ 3) m :=
    Nat.Coprime.pow_left 3 (Nat.Coprime.coprime_dvd_left hpn hnm)
  exact hcop.dvd_of_dvd_mul_right h3

end E366WeakerStep

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R1_H2_R1.H1 := by
  intro n R k hn hR hk h hpk
  have c1 : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  exact ⟨E366WeakerStep.full_of n (n + 1) R k c1 h hpk hk,
    E366WeakerStep.full_of (n + 1) n R k c1.symm (by rw [mul_comm]; exact h) hpk hk⟩

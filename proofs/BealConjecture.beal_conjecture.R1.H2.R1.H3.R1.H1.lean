import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1
import Mathlib

/-! A prime `r` dividing `gcd A B` divides `A^4 + B^p = C^q`, hence divides `C`. -/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro A B C p q hA _hB _hC _hp2 hp _hq2 hq heq hg
  obtain ⟨r, hrp, hrg⟩ := Nat.exists_prime_and_dvd hg
  have hrA : r ∣ A := dvd_trans hrg (Nat.gcd_dvd_left A B)
  have hrB : r ∣ B := dvd_trans hrg (Nat.gcd_dvd_right A B)
  have hrA4 : r ∣ A ^ 4 := dvd_pow hrA (by norm_num)
  have hrBp : r ∣ B ^ p := dvd_pow hrB hp.ne_zero
  have hrCq : r ∣ C ^ q := by
    rw [← heq]
    exact dvd_add hrA4 hrBp
  exact ⟨r, hrp, hrA, hrB, hrp.dvd_of_dvd_pow hrCq⟩

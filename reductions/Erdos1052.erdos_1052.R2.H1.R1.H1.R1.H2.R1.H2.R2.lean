import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Exact power of 3 in gcd(a, 2 ^ a + 1)

For every odd positive `a`, the lifting-the-exponent lemma gives
`v_3(2 ^ a + 1) = v_3(a) + 1`, so
`gcd(a, 2 ^ a + 1) = 3 ^ v_3(a) * gcd(ordCompl[3] a, 2 ^ a + 1)`.
For even `a`, `2 ^ a + 1` is `2` mod `3`, so the gcd is prime to `3` and equals
`gcd(ordCompl[3] a, 2 ^ a + 1)`. The uniform bound is a bound on `v_3(a)` for odd
exponents times a bound on the gcd of that `3`-free part.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1

/-- Bound the exponent of 3 in an odd 2-adic valuation. -/
def H1 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    Odd (n.factorization 2) → (n.factorization 2).factorization 3 ≤ E

/-- Bound the gcd of the 3-free part of the exponent against the Fermat seed. -/
def H2 : Prop :=
  ∃ G : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    Nat.gcd (ordCompl[3] (n.factorization 2)) (2 ^ n.factorization 2 + 1) ≤ G

lemma three_valuation {a : ℕ} (ha : Odd a) :
    padicValNat 3 (2 ^ a + 1) = a.factorization 3 + 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : Odd (3 : ℕ) := by decide
  have hdiv : 3 ∣ 2 + 1 := by decide
  have hnot : ¬ 3 ∣ 2 := by decide
  have h := padicValNat.pow_add_pow (p := 3) h3 (x := 2) (y := 1) hdiv hnot ha
  simpa [one_pow, padicValNat.self (by decide : 1 < 3),
    Nat.factorization_def a Nat.prime_three, add_comm] using h

lemma three_pow_dvd_odd_seed {a : ℕ} (ha : Odd a) (_hpos : 0 < a) :
    3 ^ a.factorization 3 ∣ 2 ^ a + 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mpr
  rw [Nat.factorization_def (2 ^ a + 1) Nat.prime_three, Nat.factorization_def a Nat.prime_three,
    three_valuation ha]
  exact Nat.le_succ _

lemma odd_gcd_split {a : ℕ} (ha : Odd a) (hpos : 0 < a) :
    Nat.gcd a (2 ^ a + 1) =
      3 ^ a.factorization 3 * Nat.gcd (ordCompl[3] a) (2 ^ a + 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set k := a.factorization 3
  set b := ordCompl[3] a
  have ha_eq : 3 ^ k * b = a := Nat.ordProj_mul_ordCompl_eq_self a 3
  by_cases hk : k = 0
  · have hb : b = a := by simpa [k, hk] using ha_eq
    simp [k, hk, hb]
  · have hnd : ¬ 3 ∣ b := by
      simpa [b] using Nat.not_dvd_ordCompl Nat.prime_three hpos.ne'
    have hcop3 : b.Coprime 3 :=
      ((Nat.prime_three.coprime_iff_not_dvd).2 hnd).symm
    have hcop : b.Coprime (3 ^ k) :=
      (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hk) b 3).2 hcop3
    have hdiv : 3 ^ k ∣ 2 ^ a + 1 := by simpa [k] using three_pow_dvd_odd_seed ha hpos
    set t := (2 ^ a + 1) / 3 ^ k
    have ht : 2 ^ a + 1 = 3 ^ k * t := (Nat.mul_div_cancel' hdiv).symm
    have hgcd_b : Nat.gcd b (2 ^ a + 1) = Nat.gcd b t := by
      rw [ht]
      apply Nat.dvd_antisymm
      · have hleft := Nat.gcd_dvd_left b (3 ^ k * t)
        have hright := Nat.gcd_dvd_right b (3 ^ k * t)
        have hcopg : Nat.Coprime (Nat.gcd b (3 ^ k * t)) (3 ^ k) :=
          hcop.coprime_dvd_left hleft
        exact Nat.dvd_gcd hleft (hcopg.dvd_of_dvd_mul_left hright)
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          ((Nat.gcd_dvd_right b t).trans (Nat.dvd_mul_left t (3 ^ k)))
    have hstep1 : Nat.gcd a (2 ^ a + 1) = Nat.gcd (3 ^ k * b) (2 ^ a + 1) := by
      rw [← ha_eq]
    have hstep2 : Nat.gcd (3 ^ k * b) (2 ^ a + 1) = Nat.gcd (3 ^ k * b) (3 ^ k * t) := by
      rw [ht]
    calc Nat.gcd a (2 ^ a + 1)
        = Nat.gcd (3 ^ k * b) (2 ^ a + 1) := hstep1
      _ = Nat.gcd (3 ^ k * b) (3 ^ k * t) := hstep2
      _ = 3 ^ k * Nat.gcd b t := Nat.gcd_mul_left _ _ _
      _ = 3 ^ k * Nat.gcd b (2 ^ a + 1) := by rw [hgcd_b]

lemma even_seed_not_three {a : ℕ} (ha : Even a) : ¬ 3 ∣ 2 ^ a + 1 := by
  intro h
  have hz : (2 ^ a + 1 : ZMod 3) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ a + 1) 3).mpr h
  have hpow : (2 : ZMod 3) ^ a = 1 := by
    rw [show (2 : ZMod 3) = -1 by decide]
    exact Even.neg_one_pow ha
  rw [hpow] at hz
  revert hz
  decide

lemma even_gcd_split {a : ℕ} (ha : Even a) :
    Nat.gcd a (2 ^ a + 1) = Nat.gcd (ordCompl[3] a) (2 ^ a + 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set k := a.factorization 3
  set b := ordCompl[3] a
  have ha_eq : 3 ^ k * b = a := Nat.ordProj_mul_ordCompl_eq_self a 3
  have hnot := even_seed_not_three ha
  by_cases hk : k = 0
  · have hb : b = a := by simpa [k, hk] using ha_eq
    simp [hb]
  · have hcop : (3 ^ k).Coprime (2 ^ a + 1) :=
      (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hk) 3 (2 ^ a + 1)).2
        ((Nat.prime_three.coprime_iff_not_dvd).2 hnot)
    have hgcd : Nat.gcd (3 ^ k * b) (2 ^ a + 1) = Nat.gcd b (2 ^ a + 1) := by
      apply Nat.dvd_antisymm
      · have hleft := Nat.gcd_dvd_left (3 ^ k * b) (2 ^ a + 1)
        have hright := Nat.gcd_dvd_right (3 ^ k * b) (2 ^ a + 1)
        have hleft' : Nat.gcd (3 ^ k * b) (2 ^ a + 1) ∣ b * 3 ^ k := by
          simpa [Nat.mul_comm] using hleft
        have hcopg : (Nat.gcd (3 ^ k * b) (2 ^ a + 1)).Coprime (3 ^ k) :=
          hcop.symm.coprime_dvd_left hright
        exact Nat.dvd_gcd (hcopg.dvd_of_dvd_mul_right hleft') hright
      · exact Nat.dvd_gcd ((Nat.gcd_dvd_left b _).trans (Nat.dvd_mul_left b (3 ^ k)))
          (Nat.gcd_dvd_right b _)
    simpa [k, ha_eq] using hgcd

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨E, hE⟩ ⟨G, hG⟩
  refine ⟨3 ^ E * G, fun n hn hcard => ?_⟩
  set a := n.factorization 2
  have hfree : Nat.gcd (ordCompl[3] a) (2 ^ a + 1) ≤ G := by
    simpa [a] using hG n hn hcard
  rcases Nat.even_or_odd a with ha | ha
  · calc Nat.gcd a (2 ^ a + 1)
        = Nat.gcd (ordCompl[3] a) (2 ^ a + 1) := even_gcd_split ha
      _ ≤ G := hfree
      _ ≤ 3 ^ E * G := Nat.le_mul_of_pos_left G (pow_pos (by decide) E)
  · have hpos : 0 < a := ha.pos
    have hk : a.factorization 3 ≤ E := by simpa [a] using hE n hn hcard ha
    calc Nat.gcd a (2 ^ a + 1)
        = 3 ^ a.factorization 3 * Nat.gcd (ordCompl[3] a) (2 ^ a + 1) :=
          odd_gcd_split ha hpos
      _ ≤ 3 ^ E * G := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) hfree

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2

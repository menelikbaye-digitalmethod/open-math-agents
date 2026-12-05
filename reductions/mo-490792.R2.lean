import OMAStatements.S_mo_490792
import Mathlib.FieldTheory.Finite.Basic

-- Credit: @dve22626-wq

/-!
# A bounded modular sieve for the remaining Leyland candidates

The congruence classes modulo 42 come from GoodBadBitcoin's reduction, PR 98019.
Here each candidate must also avoid a divisor from every prime between 5 and 20000.
Fermat's little theorem reduces the exponent before the modular test.
-/

namespace OMA.R_mo_490792_R2

private lemma six_pow_odd (j : ℕ) : 6 ^ (2 * j + 1) % 7 = 6 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma sixth_pow (n : ℕ) (hn : n % 7 ≠ 0) : n ^ 6 % 7 = 1 := by
  rw [Nat.pow_mod]
  have hbound : n % 7 < 7 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 7 <;> simp_all

private lemma mod_sieve {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((n % p) ^ 6 + 6 ^ (n % (p - 1))) ≡ n ^ 6 + 6 ^ n [MOD p] := by
  have hc : Nat.Coprime 6 p := by
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 6) h
    interval_cases p
    · exact (by decide : ¬ 5 ∣ 6) h
    · exact (by decide : ¬ Nat.Prime 6) hp
  have hpow : 6 ^ n ≡ 6 ^ (n % (p - 1)) [MOD p] := by
    calc
      6 ^ n = 6 ^ (n % (p - 1) + (p - 1) * (n / (p - 1))) := by
        rw [Nat.mod_add_div]
      _ ≡ 6 ^ (n % (p - 1)) [MOD p] := by
        simpa only [pow_add, pow_mul, one_pow, mul_one] using
          (Nat.ModEq.refl (6 ^ (n % (p - 1)))).mul
            ((Nat.ModEq.pow_card_sub_one_eq_one hp hc).pow (n / (p - 1)))
  exact ((Nat.mod_modEq n p).pow 6).add hpow.symm

private lemma prime_survives {n : ℕ} (hn : 7 ≤ n) (hprime : (n ^ 6 + 6 ^ n).Prime)
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hpmax : p ≤ 20000) :
    ((n % p) ^ 6 + 6 ^ (n % (p - 1))) % p ≠ 0 := by
  intro hz
  have hlarge : 20000 < n ^ 6 + 6 ^ n := by
    calc
      20000 < 6 ^ 7 := by decide
      _ ≤ 6 ^ n := Nat.pow_le_pow_right (by decide) hn
      _ ≤ n ^ 6 + 6 ^ n := Nat.le_add_left _ _
  have hm : (n ^ 6 + 6 ^ n) % p = ((n % p) ^ 6 + 6 ^ (n % (p - 1))) % p :=
    (mod_sieve hp hp5).symm
  have hd : p ∣ n ^ 6 + 6 ^ n := Nat.dvd_of_mod_eq_zero (hm.trans hz)
  exact (Nat.not_prime_of_dvd_of_lt hd (by omega : 2 ≤ p) (by omega)) hprime

/-- The residue-7 branch after sieving by the stated prime moduli. -/
def H1 : Prop := ∀ n : ℕ, n % 42 = 7 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 20000 →
    ((n % p) ^ 6 + 6 ^ (n % (p - 1))) % p ≠ 0) →
  ¬ (n ^ 6 + 6 ^ n).Prime

/-- The residue-35 branch after the same sieve. -/
def H2 : Prop := ∀ n : ℕ, n % 42 = 35 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 20000 →
    ((n % p) ^ 6 + 6 ^ (n % (p - 1))) % p ≠ 0) →
  ¬ (n ^ 6 + 6 ^ n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_490792.main := by
  intro h1 h2 n hn hprime
  have hbig : 7 < n ^ 6 + 6 ^ n := by
    calc
      7 < 2 ^ 6 := by decide
      _ ≤ n ^ 6 := Nat.pow_le_pow_left hn 6
      _ ≤ n ^ 6 + 6 ^ n := Nat.le_add_right _ _
  rcases Nat.even_or_odd n with he | ho
  · have hd : 2 ∣ n ^ 6 + 6 ^ n :=
      dvd_add (dvd_pow he.two_dvd (by decide)) (dvd_pow (by decide : 2 ∣ 6) (by omega))
    exact (Nat.not_prime_of_dvd_of_lt hd (by decide) (by omega)) hprime
  · by_cases h3 : 3 ∣ n
    · have hd : 3 ∣ n ^ 6 + 6 ^ n :=
        dvd_add (dvd_pow h3 (by decide)) (dvd_pow (by decide : 3 ∣ 6) (by omega))
      exact (Nat.not_prime_of_dvd_of_lt hd (by decide) (by omega)) hprime
    · by_cases h7 : n % 7 = 0
      · have hn7 : 7 ≤ n := by omega
        have survives := prime_survives hn7 hprime
        obtain ⟨j, hj⟩ := ho
        have hclass : n % 42 = 7 ∨ n % 42 = 35 := by omega
        exact hclass.elim (fun h => h1 n h survives hprime) (fun h => h2 n h survives hprime)
      · have hd : 7 ∣ n ^ 6 + 6 ^ n := by
          apply Nat.dvd_of_mod_eq_zero
          obtain ⟨j, rfl⟩ := ho
          rw [Nat.add_mod, sixth_pow _ h7, six_pow_odd]
        exact (Nat.not_prime_of_dvd_of_lt hd (by decide) hbig) hprime

end OMA.R_mo_490792_R2

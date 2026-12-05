import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-! Sieve the exponent of 85121. Valuations 0 through 4 and 7 force forbidden
small primes; valuation 6 violates the exact mass cap after forcing 45569 to be repeated.
The remaining bounds concern valuation 5 and exponents divisible by 256.
The companion sieve also excludes valuations 0, 1, 4, 6 and 11 for the exponent of 168449. -/

open Finset

namespace ValuationSix

lemma repeated_of_square_successor {n q : ℕ} (hn : n ≠ 0)
    (balance : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n)
    (hq : q.Prime) (_hq2 : q ≠ 2) (hqn : q ∣ n)
    (hsucc : 49 ∣ q + 1) (hseven : ¬ 49 ∣ n) : q ^ 2 ∣ n := by
  by_contra hsquare
  have hpos := hq.factorization_pos_of_dvd hn hqn
  have hlt : ¬ 2 ≤ n.factorization q := fun h =>
    hsquare ((hq.pow_dvd_iff_le_factorization hn).mpr h)
  have hone : n.factorization q = 1 := by omega
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩
  have hshift : 49 ∣ 1 + q ^ n.factorization q := by
    simpa [hone, add_comm] using hsucc
  have hd : 49 ∣ 2 * n := by
    rw [← balance]
    exact hshift.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem)
  exact hseven ((by decide : Nat.Coprime 49 2).dvd_of_dvd_mul_left hd)

lemma mass_exclusion {S : Finset ℕ}
    (hpos : ∀ z ∈ S, 0 < z)
    (hcap : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (h85121 : 85121 ∈ S) (h137089 : 137089 ∈ S)
    (h168449 : 168449 ∈ S) : 45569 ∉ S := by
  intro h45569
  have sub : ({45569, 85121, 137089, 168449} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hle := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun z : ℕ => (1 + 5 / (z : ℚ))) sub
    (fun z hz => by positivity)
    (fun z hz _ => le_add_of_nonneg_right (by positivity))
  have hsmall := hle.trans hcap
  norm_num at hsmall

lemma prime_certificate : Nat.Prime 45569 ∧ 49 ∣ 45569 + 1 := by
  norm_num

lemma residue_certificate : 85121 ^ 64 % 45569 = 45568 := by
  norm_num

lemma forced_divisor {n : ℕ} (hn : n ≠ 0)
    (balance : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n)
    (h85121 : 85121 ∣ n) (he : n.factorization 85121 % 128 = 64) : 45569 ∣ n := by
  have hprime : Nat.Prime 85121 := by norm_num
  have hmem : 85121 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, h85121, hn⟩
  let e := n.factorization 85121
  have split : 64 * (2 * (e / 128) + 1) = e := by dsimp [e]; omega
  have hodd : Odd (2 * (e / 128) + 1) := odd_two_mul_add_one _
  have hpow := Odd.nat_add_dvd_pow_add_pow (85121 ^ 64) 1 hodd
  rw [one_pow, ← pow_mul, split] at hpow
  have hbase : 45569 ∣ 85121 ^ 64 + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, residue_certificate]
  have hprod : 45569 ∣ 2 * n := by
    rw [← balance]
    apply (hbase.trans hpow).trans
    simpa [e, add_comm] using
      (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem)
  exact (by decide : Nat.Coprime 45569 2).dvd_of_dvd_mul_left hprod

theorem excluded_class {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (balance : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hcap : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (h137089 : 137089 ∈ S) (h85121 : 85121 ∈ S) (h168449 : 168449 ∈ S) :
    n.factorization 85121 % 128 ≠ 64 := by
  intro he
  have h85121n : 85121 ∣ n :=
    (dvd_pow_self 85121 (by decide : (2 : ℕ) ≠ 0)).trans ((hS 85121).mp h85121).2.2
  have hd := forced_divisor hn balance h85121n he
  have hseven : ¬ 49 ∣ n := by
    intro h
    have hm : 7 ∈ S := (hS 7).mpr ⟨by norm_num, by decide, by simpa using h⟩
    have := hfloor 7 hm
    omega
  have hsquare := repeated_of_square_successor hn balance prime_certificate.1
    (by decide) hd prime_certificate.2 hseven
  have h45569 : 45569 ∈ S := (hS 45569).mpr
    ⟨prime_certificate.1, by decide, hsquare⟩
  exact mass_exclusion (fun z hz => by have := hfloor z hz; omega)
    hcap h85121 h137089 h168449 h45569

end ValuationSix


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1 (dvd_of_shift_mod not_dvd_unlisted)
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem repeated_of_forbidden_successor {n r t : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n)
    (ht : t.Prime) (ht2 : t ≠ 2) (htd : t ∣ r + 1) (hforbidden : ¬ t ∣ n) : r ∈ S := by
  by_contra hout
  have hpos := hr.factorization_pos_of_dvd hn.2.ne' hrn
  have hlt : ¬ 2 ≤ n.factorization r := fun h =>
    hout ((hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  have hone : n.factorization r = 1 := by omega
  have hmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
  have hsource : t ∣ 1 + r ^ n.factorization r := by simpa [hone, add_comm] using htd
  have hprod : t ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact hsource.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem)
  exact hforbidden (((Nat.coprime_primes ht Nat.prime_two).mpr ht2).dvd_of_dvd_mul_left hprod)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem exponent_sieve {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hcap : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967)
    (h137089 : 137089 ∈ S) (h85121 : 85121 ∈ S) (h168449 : 168449 ∈ S) :
    n.factorization 85121 % 64 = 32 ∨ 256 ∣ n.factorization 85121 := by
  have hp := ((hS 85121).mp h85121).1
  have hpn : 85121 ∣ n :=
    (dvd_pow_self 85121 (by norm_num)).trans ((hS 85121).mp h85121).2.2
  have h0 : n.factorization 85121 % 2 ≠ 1 := by
    intro he
    have hd := dvd_of_shift_mod (v := 0) (r := 4729) hn hp hpn he
      (by norm_num) (by norm_num) (by decide)
    exact not_dvd_unlisted n 4729 hsmall (by norm_num) (by norm_num) (by norm_num) hd
  have h1 : n.factorization 85121 % 4 ≠ 2 := by
    intro he
    have hd := dvd_of_shift_mod (v := 1) (r := 5197) hn hp hpn he
      (by norm_num) (by norm_num) (by decide)
    have hm := repeated_of_forbidden_successor hn hS (r := 5197) (t := 23)
      (by norm_num) (by norm_num) hd (by norm_num) (by norm_num) (by decide)
      (not_dvd_unlisted n 23 hsmall (by norm_num) (by norm_num) (by norm_num))
    have := hfloor 5197 hm
    omega
  have h2 : n.factorization 85121 % 8 ≠ 4 := by
    intro he
    have hd := dvd_of_shift_mod (v := 2) (r := 17) hn hp hpn he
      (by norm_num) (by norm_num) (by decide)
    exact not_dvd_unlisted n 17 hsmall (by norm_num) (by norm_num) (by norm_num) hd
  have h3 : n.factorization 85121 % 16 ≠ 8 := by
    intro he
    have hd := dvd_of_shift_mod (v := 3) (r := 13553) hn hp hpn he
      (by norm_num) (by norm_num) (by decide)
    have hm := repeated_of_forbidden_successor hn hS (r := 13553) (t := 251)
      (by norm_num) (by norm_num) hd (by norm_num) (by norm_num) (by decide)
      (not_dvd_unlisted n 251 hsmall (by norm_num) (by norm_num) (by norm_num))
    have := hfloor 13553 hm
    omega
  have h4 : n.factorization 85121 % 32 ≠ 16 := by
    intro he
    have hd := dvd_of_shift_mod (v := 4) (r := 97) hn hp hpn he
      (by norm_num) (by norm_num) (by decide)
    exact not_dvd_unlisted n 97 hsmall (by norm_num) (by norm_num) (by norm_num) hd
  have h7 : n.factorization 85121 % 256 ≠ 128 := by
    intro he
    have hd := dvd_of_shift_mod (v := 7) (r := 257) hn hp hpn he
      (by norm_num) (by norm_num) (by decide)
    exact not_dvd_unlisted n 257 hsmall (by norm_num) (by norm_num) (by norm_num) hd
  have h6 := ValuationSix.excluded_class hn.2.ne' (prod_eq_two_mul hn)
    hS hfloor hcap h137089 h85121 h168449
  by_cases h5 : n.factorization 85121 % 64 = 32
  · exact Or.inl h5
  · right
    apply Nat.dvd_of_mod_eq_zero
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem companion_sieve {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967)
    (h168449 : 168449 ∈ S) :
    4 ∣ n.factorization 168449 ∧ n.factorization 168449 % 32 ≠ 16 ∧
      n.factorization 168449 % 128 ≠ 64 ∧ n.factorization 168449 % 4096 ≠ 2048 := by
  have hp := ((hS 168449).mp h168449).1
  have hpn : 168449 ∣ n :=
    (dvd_pow_self 168449 (by norm_num)).trans ((hS 168449).mp h168449).2.2
  have h0 : n.factorization 168449 % 2 ≠ 1 := by
    intro he
    have hd := dvd_of_shift_mod (v := 0) (r := 1123) hn hp hpn he
      (by norm_num) (by norm_num) (by decide)
    exact not_dvd_unlisted n 1123 hsmall (by norm_num) (by norm_num) (by norm_num) hd
  have h1 : n.factorization 168449 % 4 ≠ 2 := by
    intro he
    have hd := dvd_of_shift_mod (v := 1) (r := 13) hn hp hpn he
      (by norm_num) (by norm_num) (by decide)
    exact not_dvd_unlisted n 13 hsmall (by norm_num) (by norm_num) (by norm_num) hd
  have h4 : n.factorization 168449 % 32 ≠ 16 := by
    intro he
    have hd := dvd_of_shift_mod (v := 4) (r := 577) hn hp hpn he
      (by norm_num) (by norm_num) (by decide)
    exact not_dvd_unlisted n 577 hsmall (by norm_num) (by norm_num) (by norm_num) hd
  have h6 : n.factorization 168449 % 128 ≠ 64 := by
    intro he
    have hd := dvd_of_shift_mod (v := 6) (r := 257) hn hp hpn he
      (by norm_num) (by norm_num) (by decide)
    exact not_dvd_unlisted n 257 hsmall (by norm_num) (by norm_num) (by norm_num) hd
  have h11 : n.factorization 168449 % 4096 ≠ 2048 := by
    intro he
    have hd := dvd_of_shift_mod (v := 11) (r := 12289) hn hp hpn he
      (by norm_num) (by norm_num) (by decide)
    have hm := repeated_of_forbidden_successor hn hS (r := 12289) (t := 1229)
      (by norm_num) (by norm_num) hd (by norm_num) (by norm_num) (by decide)
      (not_dvd_unlisted n 1229 hsmall (by norm_num) (by norm_num) (by norm_num))
    have := hfloor 12289 hm
    omega
  refine ⟨?_, h4, h6, h11⟩
  apply Nat.dvd_of_mod_eq_zero
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 128 = 64 → (∀ d ∈ ({3, 13} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    274177 ∉ S → 137089 ∈ S → n.factorization 137089 % 4 ≠ 2 → n.factorization 137089 % 8 ≠ 4 →
    n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
    n.factorization 137089 % 64 = 32 → 85121 ∈ S → 168449 ∈ S →
    n.factorization 85121 % 64 = 32 →
    4 ∣ n.factorization 168449 → n.factorization 168449 % 32 ≠ 16 →
    n.factorization 168449 % 128 ≠ 64 → n.factorization 168449 % 4096 ≠ 2048 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 128 = 64 → (∀ d ∈ ({3, 13} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    274177 ∉ S → 137089 ∈ S → n.factorization 137089 % 4 ≠ 2 → n.factorization 137089 % 8 ≠ 4 →
    n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
    n.factorization 137089 % 64 = 32 → 85121 ∈ S → 168449 ∈ S →
    256 ∣ n.factorization 85121 →
    4 ∣ n.factorization 168449 → n.factorization 168449 % 32 ≠ 16 →
    n.factorization 168449 % 128 ≠ 64 → n.factorization 168449 % 4096 ≠ 2048 →
    padicValNat 2 n ≤ A

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hN S hS hFloor hProd hFour h3n h5n h7 h19 hEnlarge hSixteen hSixtyFour h31
    hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq hOneTwentyEight
    hD hMb hOr hCard h8e hE32 hE128 hA hB hB4 hB8 hB32 hB256 hFive h85121 h168449
  have hs := companion_sieve hn hS h25000 hSmall h168449
  rcases exponent_sieve hn hS h25000 hMassHi hSmall hB h85121 h168449 with hv | hv
  · exact (h1 n hn hN S hS hFloor hProd hFour h3n h5n h7 h19 hEnlarge hSixteen hSixtyFour h31
      hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq hOneTwentyEight
      hD hMb hOr hCard h8e hE32 hE128 hA hB hB4 hB8 hB32 hB256 hFive h85121 h168449 hv hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).trans
      (le_max_left _ _)
  · exact (h2 n hn hN S hS hFloor hProd hFour h3n h5n h7 h19 hEnlarge hSixteen hSixtyFour h31
      hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq hOneTwentyEight
      hD hMb hOr hCard h8e hE32 hE128 hA hB hB4 hB8 hB32 hB256 hFive h85121 h168449 hv hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

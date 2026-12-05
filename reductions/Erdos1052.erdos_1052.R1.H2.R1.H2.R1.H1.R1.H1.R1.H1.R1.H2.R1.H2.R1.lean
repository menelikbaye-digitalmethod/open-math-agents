import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

namespace Fermat6New

-- Adapted from merged reduction PR #41796.
theorem residue_dvd {b d e p : ℕ} (hm : e % (2*d) = d)
    (hd : p ∣ b^d+1) : p ∣ b^e+1 := by
  let k := e / (2*d)
  have he : e = d * (2*k+1) := by
    have h := Nat.mod_add_div e (2*d)
    rw [hm] at h
    calc
      e = d + 2*d*k := h.symm
      _ = d*(2*k+1) := by ring
  rw [he, pow_mul]
  exact hd.trans (by
    simpa using (Odd.nat_add_dvd_pow_add_pow (x := b^d) (y := 1)
      (show Odd (2*k+1) from ⟨k,rfl⟩)))

theorem odd_dvd {n b p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ b ^ n.factorization b + 1) : p ∣ n := by
  have hm : b ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hb,hbn,h.2.ne'⟩
  have hf := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hm
  rw [prod_eq_two_mul h] at hf
  have hdiv : p ∣ 2*n := (show p ∣ 1 + b ^ n.factorization b by simpa [add_comm] using hd).trans hf
  exact (hp.dvd_mul.mp hdiv).resolve_left fun ht =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht)

theorem square_from_two {n b c p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hc : c.Prime) (hbn : b ∣ n) (hcn : c ∣ n)
    (hbc : b ≠ c) (hp : Nat.Coprime (p^2) 2)
    (hd1 : p ∣ b ^ n.factorization b + 1)
    (hd2 : p ∣ c ^ n.factorization c + 1) : p^2 ∣ n := by
  have hbm : b ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hb,hbn,h.2.ne'⟩
  have hcm : c ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hc,hcn,h.2.ne'⟩
  let f : ℕ → ℕ := fun q => 1 + q ^ n.factorization q
  have hpair : ({b,c} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hbm
    · exact hcm
  have hd : p^2 ∣ f b * f c := by
    rw [pow_two]
    exact Nat.mul_dvd_mul (by simpa [f,add_comm] using hd1) (by simpa [f,add_comm] using hd2)
  have hsub := Finset.prod_dvd_prod_of_subset ({b,c} : Finset ℕ) n.primeFactors f hpair
  have heq : (∏ q ∈ ({b,c} : Finset ℕ), f q) = f b * f c := by
    rw [Finset.prod_insert (by simpa using hbc),Finset.prod_singleton]
  rw [heq] at hsub
  have hf : (∏ q ∈ n.primeFactors, f q) = 2*n := prod_eq_two_mul h
  rw [hf] at hsub
  exact hp.dvd_of_dvd_mul_left (hd.trans hsub)

theorem exponent64_excluded {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 128 = 64)
    (hR : 137089^2 ∣ n) (hM : ¬ 274177^2 ∣ n) :
    n.factorization 137089 % 128 ≠ 64 := by
  intro he
  have h2 : 2 ∣ n := by
    rw [← pow_one 2]
    apply (Nat.prime_two.pow_dvd_iff_le_factorization h.2.ne').mpr
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  have hr : 137089 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hR
  apply hM
  apply square_from_two h Nat.prime_two (by norm_num : Nat.Prime 137089) h2 hr (by decide) (by decide +kernel)
  · apply residue_dvd (d := 64)
    · simpa [Nat.factorization_def n Nat.prime_two] using ha
    · decide +kernel
  · exact residue_dvd (d := 64) (by simpa using he) (by decide +kernel)

end Fermat6New

namespace Fermat6New

theorem blocked_residue {n b p d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hnp : ¬ p ∣ n) (hd : p ∣ b^d+1) :
    n.factorization b % (2*d) ≠ d := by
  intro he
  exact hnp (odd_dvd h hb hbn hp hp2 (residue_dvd he hd))

theorem forced {n b p d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : n.factorization b % (2*d) = d) (hd : p ∣ b^d+1) : p ∣ n :=
  odd_dvd h hb hbn hp hp2 (residue_dvd he hd)

theorem repeated_of_blocked_successor {n b p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hnp : ¬ p ∣ n) (hd : p ∣ b+1) : b^2 ∣ n := by
  have hpos : 1 ≤ n.factorization b :=
    (hb.pow_dvd_iff_le_factorization h.2.ne').mp (by simpa using hbn)
  have hne : n.factorization b ≠ 1 := by
    intro he
    exact hnp (odd_dvd h hb hbn hp hp2 (by simpa [he] using hd))
  exact (hb.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)

theorem odd_forces_13709 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hr : 137089 ∣ n) (he : n.factorization 137089 % 2 = 1)
    (blocked : ∀ p : ℕ, p.Prime → p < 2100 →
      ¬ (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607) →
      ¬ p ∣ n) : 13709^16 ∣ n := by
  have hb : Nat.Prime 13709 := by norm_num
  have hbn : 13709 ∣ n := forced (d := 1) h (by norm_num : Nat.Prime 137089) hr hb (by decide)
    (by simpa using he) (by decide +kernel)
  have h1 := blocked_residue (d := 1) h hb hbn (by norm_num : Nat.Prime 457) (by decide)
    (blocked 457 (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have h2 := blocked_residue (d := 2) h hb hbn (by norm_num : Nat.Prime 881) (by decide)
    (blocked 881 (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have h4 := blocked_residue (d := 4) h hb hbn (by norm_num : Nat.Prime 281) (by decide)
    (blocked 281 (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have h8 := blocked_residue (d := 8) h hb hbn (by norm_num : Nat.Prime 17) (by decide)
    (blocked 17 (by norm_num) (by decide) (by decide)) (by decide +kernel)
  norm_num at h1 h2 h4 h8
  have hpos : 1 ≤ n.factorization 13709 :=
    (hb.pow_dvd_iff_le_factorization h.2.ne').mp (by simpa using hbn)
  exact (hb.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)

theorem eight_forces_repeated {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hr : 137089 ∣ n) (he : n.factorization 137089 % 16 = 8)
    (h11 : ¬ 11 ∣ n) : 2794657^2 ∣ n ∨ 1397329^2 ∣ n := by
  have hb : Nat.Prime 2794657 := by norm_num
  have hc : Nat.Prime 1397329 := by norm_num
  have hbn : 2794657 ∣ n := forced (d := 8) h (by norm_num : Nat.Prime 137089) hr hb (by decide)
    (by simpa using he) (by decide +kernel)
  by_cases hs : 2794657^2 ∣ n
  · exact Or.inl hs
  have hpos : 1 ≤ n.factorization 2794657 :=
    (hb.pow_dvd_iff_le_factorization h.2.ne').mp (by simpa using hbn)
  have hlt := mt (hb.pow_dvd_iff_le_factorization h.2.ne').mpr hs
  have heq : n.factorization 2794657 = 1 := by omega
  have hcn : 1397329 ∣ n := odd_dvd h hb hbn hc (by decide) (by rw [heq]; decide +kernel)
  exact Or.inr (repeated_of_blocked_successor h hc hcn (by norm_num : Nat.Prime 11)
    (by decide) h11 (by decide +kernel))

theorem thirtytwo_forces {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hr : 137089 ∣ n) (he : n.factorization 137089 % 64 = 32)
    (h13 : ¬ 13 ∣ n) (h1123 : ¬ 1123 ∣ n) :
    168449^4 ∣ n ∧ 85121 ∣ n := by
  have hb : Nat.Prime 168449 := by norm_num
  have hbn : 168449 ∣ n := forced (d := 32) h (by norm_num : Nat.Prime 137089) hr hb (by decide)
    (by simpa using he) (by decide +kernel)
  have h1 := blocked_residue (d := 1) h hb hbn (by norm_num : Nat.Prime 1123) (by decide) h1123 (by decide +kernel)
  have h2 := blocked_residue (d := 2) h hb hbn (by norm_num : Nat.Prime 13) (by decide) h13 (by decide +kernel)
  norm_num at h1 h2
  have hpos : 1 ≤ n.factorization 168449 :=
    (hb.pow_dvd_iff_le_factorization h.2.ne').mp (by simpa using hbn)
  exact ⟨(hb.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega),
    forced (d := 32) h (by norm_num : Nat.Prime 137089) hr (by norm_num : Nat.Prime 85121) (by decide)
      (by simpa using he) (by decide +kernel)⟩

set_option maxHeartbeats 2000000 in
theorem high_forces {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hr : 137089 ∣ n) (he : n.factorization 137089 % 512 = 256)
    (blocked : ∀ p : ℕ, p.Prime → p < 2100 →
      ¬ (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607) →
      ¬ p ∣ n) : 23041^128 ∣ n := by
  have hb : Nat.Prime 23041 := by norm_num
  have hbn : 23041 ∣ n := forced (d := 256) h (by norm_num : Nat.Prime 137089) hr hb (by decide)
    (by simpa using he) (by decide +kernel)
  have h1 := blocked_residue (d := 1) h hb hbn (by norm_num : Nat.Prime 41) (by decide)
    (blocked 41 (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have h2 := blocked_residue (d := 2) h hb hbn (by norm_num : Nat.Prime 13) (by decide)
    (blocked 13 (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have h4 := blocked_residue (d := 4) h hb hbn (by norm_num : Nat.Prime 1481) (by decide)
    (blocked 1481 (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have h8 := blocked_residue (d := 8) h hb hbn (by norm_num : Nat.Prime 17) (by decide)
    (blocked 17 (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have h16 := blocked_residue (d := 16) h hb hbn (by norm_num : Nat.Prime 97) (by decide)
    (blocked 97 (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have h32 := blocked_residue (d := 32) h hb hbn (by norm_num : Nat.Prime 193) (by decide)
    (blocked 193 (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have h64 := blocked_residue (d := 64) h hb hbn (by norm_num : Nat.Prime 257) (by decide)
    (blocked 257 (by norm_num) (by decide) (by decide)) (by decide +kernel)
  norm_num at h1 h2 h4 h8 h16 h32 h64
  have hpos : 1 ≤ n.factorization 23041 :=
    (hb.pow_dvd_iff_le_factorization h.2.ne').mp (by simpa using hbn)
  exact (hb.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)
end Fermat6New


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open Fermat6New

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    ¬ 274177 ^ 2 ∣ n → 137089 ^ 2 ∣ n →
    n.factorization 137089 % 2 = 1 → 13709 ^ 16 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    ¬ 274177 ^ 2 ∣ n → 137089 ^ 2 ∣ n →
    n.factorization 137089 % 16 = 8 → (2794657 ^ 2 ∣ n ∨ 1397329 ^ 2 ∣ n) → padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    ¬ 274177 ^ 2 ∣ n → 137089 ^ 2 ∣ n →
    n.factorization 137089 % 64 = 32 → 168449 ^ 4 ∣ n → 85121 ∣ n → padicValNat 2 n ≤ A

def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    ¬ 274177 ^ 2 ∣ n → 137089 ^ 2 ∣ n →
    n.factorization 137089 % 256 = 0 → (n.factorization 137089 % 512 = 256 → 23041 ^ 128 ∣ n) → padicValNat 2 n ≤ A

theorem fermat6_residue_class (e : ℕ) (h2 : e % 4 ≠ 2) (h4 : e % 8 ≠ 4)
    (h16 : e % 32 ≠ 16) (h64 : e % 128 ≠ 64) (h128 : e % 256 ≠ 128) :
    e % 2 = 1 ∨ e % 16 = 8 ∨ e % 64 = 32 ∨ e % 256 = 0 := by
  have check : ∀ j : Fin 256, j.val % 4 ≠ 2 → j.val % 8 ≠ 4 →
      j.val % 32 ≠ 16 → j.val % 128 ≠ 64 → j.val % 256 ≠ 128 →
      j.val % 2 = 1 ∨ j.val % 16 = 8 ∨ j.val % 64 = 32 ∨ j.val % 256 = 0 := by decide +kernel
  have h := check ⟨e % 256, Nat.mod_lt _ (by decide)⟩
  dsimp at h
  rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 256), Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 256),
    Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 256), Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 256),
    Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 256),
    Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 256), Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 256)] at h
  exact h h2 h4 h16 h64 h128

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A1,b1⟩ ⟨A2,b2⟩ ⟨A3,b3⟩ ⟨A4,b4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n h hsq S hS hsizes hadm h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hthick hcard ha hm hr he2 he4 he16 he128
  have hrn : 137089 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hr
  have hex := exponent64_excluded h ha hr hm
  have blocked (p : ℕ) (hp : p.Prime) (hlt : p < 2100)
      (hne : ¬ (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)) :
      ¬ p ∣ n := fun hd => hne (hsmall p hp hd hlt)
  have hc : n.factorization 137089 % 2 = 1 ∨ n.factorization 137089 % 16 = 8 ∨
      n.factorization 137089 % 64 = 32 ∨ n.factorization 137089 % 256 = 0 :=
    fermat6_residue_class _ he2 he4 he16 hex he128
  rcases hc with hodd | h8 | h32 | h256
  · have hf := odd_forces_13709 h hrn hodd blocked
    exact (b1 n h hsq S hS hsizes hadm h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hthick hcard ha hm hr hodd hf).trans
      ((le_max_left A1 A2).trans (le_max_left _ _))
  · have hf := eight_forces_repeated h hrn h8 (blocked 11 (by norm_num) (by decide) (by decide))
    exact (b2 n h hsq S hS hsizes hadm h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hthick hcard ha hm hr h8 hf).trans
      ((le_max_right A1 A2).trans (le_max_left _ _))
  · have hf := thirtytwo_forces h hrn h32 (blocked 13 (by norm_num) (by decide) (by decide))
      (blocked 1123 (by norm_num) (by decide) (by decide))
    exact (b3 n h hsq S hS hsizes hadm h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hthick hcard ha hm hr h32 hf.1 hf.2).trans
      ((le_max_left A3 A4).trans (le_max_right _ _))
  · have hf : n.factorization 137089 % 512 = 256 → 23041 ^ 128 ∣ n := fun he => high_forces h hrn he blocked
    exact (b4 n h hsq S hS hsizes hadm h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hthick hcard ha hm hr h256 hf).trans
      ((le_max_right A3 A4).trans (le_max_right _ _))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

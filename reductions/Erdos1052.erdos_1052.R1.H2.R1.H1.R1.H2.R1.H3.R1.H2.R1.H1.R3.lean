import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @MacChan1203

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3

-- H1 isolates a Graham path estimate. Large odd exponents and multiples
-- of four give abundancy strictly below two when the exponent of five
-- is two modulo four and greater than two.
-- H2 retains only indices with every divisor of half the index equal to
-- one or three modulo eight. The arithmetic restrictions used by main
-- are proved below. This reduction gives no uniform upper bound by itself.
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    2 < n.factorization 5 → n.factorization 5 % 4 = 2 →
    padicValNat 2 n % 4 = 2

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 → 13 ∣ n → 7 ∣ n → padicValNat 2 n % 12 ≠ 6 →
    padicValNat 2 n % 4 = 2 →
    ¬ 3 ∣ padicValNat 2 n / 2 → ¬ 5 ∣ padicValNat 2 n / 2 →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    n.factorization 5 % 668 ≠ 334 →
    padicValNat 2 n ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem constraints {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (ha12 : padicValNat 2 n % 12 ≠ 6) :
    ¬ 3 ∣ padicValNat 2 n / 2 ∧ ¬ 5 ∣ padicValNat 2 n / 2 ∧
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ padicValNat 2 n + 1 → q % 3 = 2 → q = 5 := by
  let a := padicValNat 2 n
  change a % 4 = 2 at ha
  change a % 12 ≠ 6 at ha12
  change ¬ 3 ∣ a/2 ∧ ¬ 5 ∣ a/2 ∧ _
  let e := n.factorization 5
  obtain ⟨hP, _, E⟩ := setup hn hS
  obtain ⟨_, member, unique, _, squarefree, _, seed, _⟩ := facts hP (hK5 e) E
  have h13 := seed 13 (by norm_num) (by decide) (by decide)
    ((by decide : 13 ∣ 1 + 5^2).trans (one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2) he))
  have not5 : ¬ 5 ∣ a / 2 := by
    intro h
    have h10 : a % 20 = 10 := by omega
    have h41d : 41 ∣ 2^a+1 := (by decide : 41 ∣ 1 + 2^10).trans
      (by simpa [Nat.add_comm] using one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10) h10)
    have h41 := member 41 (by norm_num) (by decide) (by decide) h41d
    have eq := unique 7 (by norm_num) (by decide) (by decide) 13 h13 41 h41 (by decide) (by decide)
    omega
  refine ⟨by omega, not5, ?_⟩
  intro q hq hq2 hqd hqm
  change q ∣ 2^a+1 at hqd
  by_contra hq5
  obtain ⟨u, hu, hu5⟩ := exists_quot_mod (z := 4) (e := a/2) (Nat.odd_iff.mpr (by omega))
  change u % 5 = (a / 2) % 5 at hu5
  have expo : 2^a = 4^(a/2) := by
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, show 2*(a/2) = a by omega]
  have prod : 2^a+1 = 5*u := by simpa [expo, Nat.add_comm] using hu
  have u3 : u % 3 = 1 := by
    have h4 : (4:ℕ)^(a/2) ≡ 1 [MOD 3] := by
      simpa using (show (4:ℕ) ≡ 1 [MOD 3] by decide).pow (a/2)
    change 4^(a/2) % 3 = 1 at h4
    omega
  have hqu : q ∣ u := (hq.dvd_mul.mp (prod ▸ hqd)).resolve_left
    (fun h => hq5 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp h))
  obtain ⟨v, hv⟩ := hqu
  have hv3 : v % 3 = 2 := by
    rw [hv, Nat.mul_mod, hqm] at u3
    omega
  obtain ⟨r, hr, hrv, hrm⟩ := exists_prime_mod3 v hv3
  have hru : r ∣ u := hv ▸ hrv.mul_left q
  have hrd : r ∣ 2^a+1 := prod ▸ hru.mul_left 5
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
    have := (Nat.dvd_add_right hpow).mp hrd
    omega
  have hr5 : r ≠ 5 := by
    rintro rfl
    exact not5 (Nat.dvd_of_mod_eq_zero (hu5 ▸ Nat.mod_eq_zero_of_dvd hru))
  have qmem := member q hq hq2 (by simpa using hq5) hqd
  have rmem := member r hr hr2 (by simpa using hr5) hrd
  have hqr := unique 3 Nat.prime_three (by decide) (by decide) q qmem r rmem
    (by omega) (by omega)
  subst r
  have hsq : q*q ∣ u := by rw [hv]; exact mul_dvd_mul_left q hrv
  exact squarefree q hq hq2 (by simpa using hq5) (prod ▸ hsq.mul_left 5)

theorem sixteen_power (k : ℕ) : ∃ m : ℕ, 16 ^ k = 15 * m + 1 := by
  induction k with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    obtain ⟨m, h⟩ := ih
    exact ⟨16 * m + 1, by rw [pow_succ, h]; ring⟩

theorem sophie_factor (d : ℕ) (hd : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ f : ℕ, f ∣ 4 ^ d + 1 ∧ f % 3 = 2 ∧ ¬ 5 ∣ f := by
  let k := d / 8
  obtain ⟨m, hm⟩ := sixteen_power k
  have hx : (4 : ℕ) ^ (8 * k) = (16 ^ k) ^ 4 := by
    calc
      (4 : ℕ) ^ (8 * k) = (16 ^ 4) ^ k := by rw [pow_mul]; norm_num
      _ = (16 ^ k) ^ 4 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 4 k]
  rcases hd with hd | hd
  · have h : d = 8 * k + 5 := by dsimp [k]; omega
    let f := 41 + 15 * (72 * m + 480 * m ^ 2)
    refine ⟨f, ⟨25 + 840 * m + 7200 * m ^ 2, ?_⟩, ?_, ?_⟩
    · dsimp [f]
      rw [h, pow_add, hx, hm]
      ring
    · dsimp [f]; omega
    · dsimp [f]; omega
  · have h : d = 8 * k + 7 := by dsimp [k]; omega
    let f := 113 + 15 * (240 * m + 1920 * m ^ 2)
    refine ⟨f, ⟨145 + 4080 * m + 28800 * m ^ 2, ?_⟩, ?_, ?_⟩
    · dsimp [f]
      rw [h, pow_add, hx, hm]
      ring
    · dsimp [f]; omega
    · dsimp [f]; omega

theorem divisor_residue (u : ℕ) (hu : Odd u)
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ 4 ^ u + 1 → p % 3 = 2 → p = 5)
    (d : ℕ) (hd : d ∣ u) : d % 8 = 1 ∨ d % 8 = 3 := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨hdodd, hkodd⟩ := Nat.odd_mul.mp hu
  have hdiv : 4 ^ d + 1 ∣ 4 ^ (d * k) + 1 := by
    rw [pow_mul]
    simpa only [one_pow] using hkodd.nat_add_dvd_pow_add_pow (4 ^ d) 1
  by_contra! hbad
  have hres : d % 8 = 5 ∨ d % 8 = 7 := by
    have := Nat.odd_iff.mp hdodd
    omega
  obtain ⟨f, hf, hfmod, hf5⟩ := sophie_factor d hres
  obtain ⟨p, hp, hpf, hpmod⟩ := exists_prime_mod3 f hfmod
  have heq := h p hp (dvd_trans hpf (dvd_trans hf hdiv)) hpmod
  exact hf5 (heq ▸ hpf)

theorem no_odd_multiple_334 {e : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ e → p % 3 = 1) :
    e % 668 ≠ 334 := by
  intro he
  let q : ℕ := 8100833605910528579098552256792313716093
  have hq : q ∣ 1 + 5 ^ (334 : ℕ) := by decide
  have hodd : ¬ 2 ∣ q := by decide
  obtain ⟨p, hp, hd, hr⟩ := exists_prime_mod3 q (by decide)
  have hne : p ≠ 2 := fun h2 => hodd (h2 ▸ hd)
  have hpow : 1 + 5 ^ (334 : ℕ) ∣ 1 + 5 ^ e :=
    one_add_pow_dvd_of_odd_mul he
  have h1 := h p hp hne (Nat.dvd_trans hd (Nat.dvd_trans hq hpow))
  exact (by decide : 1 ≠ 2) (h1.symm.trans hr)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h₁ h₂
  obtain ⟨A, bound⟩ := h₂
  refine ⟨A, ?_⟩
  intro n hn hs he hev sieve hodd h14 hvals hpr h4 h13 h7 h12
  have ha := h₁ n hn hs (by omega) h4
  obtain ⟨h3, h5, primes⟩ := constraints hn hs h4 ha h12
  let a := padicValNat 2 n
  change a % 4 = 2 at ha
  have hu : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
  have power : (4 : ℕ) ^ (a / 2) = 2 ^ a := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, show 2 * (a / 2) = a by omega]
  have hp : ∀ p : ℕ, p.Prime → p ∣ 4 ^ (a / 2) + 1 → p % 3 = 2 → p = 5 := by
    intro p pp pd pm
    rw [power] at pd
    have p2 : p ≠ 2 := by
      rintro rfl
      have hd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      have := (Nat.dvd_add_right hd).mp pd
      omega
    exact primes p pp p2 pd pm
  exact bound n hn hs he hev sieve hodd h14 hvals hpr h4 h13 h7 h12 ha h3 h5
    (fun d hd => divisor_residue (a / 2) hu hp d hd) (no_odd_multiple_334 hpr)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3

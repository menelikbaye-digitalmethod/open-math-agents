import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2
-- Credit: `two_pow_add_one_dvd` is @lettucrisp's lemma from reduction Erdos1052...R1.H1.R1.H1.R1.H1.R1.H1.R2;
-- `exists_prime_mod3` and `prod_eq_two_mul` come from the ancestor reductions Erdos1052.erdos_1052.R1.H2.R1 and R1.

/-!
# An Aurifeuillian restriction on the odd part of `a = v₂(n)`

For every divisor `j` of `a / 2` (odd, since `a ≡ 2 mod 4`), `2 ^ (2j) + 1` divides `2 ^ a + 1` and therefore `n`.
Write `j = 2c + 1`, `y = 2 ^ c`; then `2 ^ (2j) + 1 = 4y⁴ + 1 = (2y² - 2y + 1)(2y² + 2y + 1)` (Aurifeuillian
splitting). Exactly one of the two factors is `2 mod 3`. Every prime factor of `n` other than 2, 3, 5, 53 is `1 mod 3`
(a hypothesis of the step), 53 does not divide `2 ^ a + 1` (`ord₅₃ 2 = 52` and `13 ∤ a`), so that factor must be
divisible by 5. Reading both factors mod 15 shows this forces `c ≡ 0, 1 (mod 4)`, i.e. `j ≡ 1, 3 (mod 8)`.

Consequences used here: every odd prime factor of `a` is `1` or `3 mod 8` (this excludes, for instance, 29, 151, 157,
167, 173, 239, 271, 317, which the step's list does not), and `a ≡ 2` or `6 (mod 16)`. H1 and H2 are the step with
these facts added, split by `a mod 16`. Every hypothesis of the step is kept.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1

/-- `2 ^ a + 1 ∣ n` for `a = v₂(n) > 0` (as in @lettucrisp's reduction `…R1.H1.R2`). -/
theorem two_pow_add_one_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2dvd : 2 ∣ n := by
    by_contra hnd
    have hz : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd hnd
    omega
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2m).trans
      (Dvd.intro 1 (by rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, mul_one]))
  rw [Nat.factorization_def n Nat.prime_two, add_comm 1] at hd
  have ho : Odd (2 ^ padicValNat 2 n + 1) :=
    ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)).add_one
  have hc : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun he => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr he))).symm
  exact hc.dvd_of_dvd_mul_left hd

/-- Aurifeuillian splitting `4 y ^ 4 + 1 = (2y² - 2y + 1)(2y² + 2y + 1)` with `y = t + 1`. -/
theorem aurif (t : ℕ) : 4 * (t + 1) ^ 4 + 1 = (2 * t * (t + 1) + 1) * (2 * (t + 1) * (t + 2) + 1) := by
  ring

theorem pow_mod15 (k : ℕ) : 2 ^ k % 15 = 2 ^ (k % 4) % 15 := by
  conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- In the branch where every prime factor of `n` other than 2, 3, 5, 53 is `1 mod 3`, a divisor of
`2 ^ a + 1` that is `2 mod 3` must be divisible by 5. -/
theorem five_dvd {n F : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 0 < padicValNat 2 n)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1)
    (h53 : ¬ 53 ∣ 2 ^ padicValNat 2 n + 1)
    (hF : F ∣ 2 ^ padicValNat 2 n + 1) (hF3 : F % 3 = 2) : 5 ∣ F := by
  by_contra h5
  obtain ⟨q, hq, hqF, hq3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 F hF3
  have hqA := hqF.trans hF
  have hmem : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqA.trans (two_pow_add_one_dvd h ha), h.2.ne'⟩
  have h2a : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
  have q2 : q ≠ 2 := by
    rintro rfl
    have := (Nat.dvd_add_right h2a).mp hqA
    omega
  have q5 : q ≠ 5 := by rintro rfl; exact h5 hqF
  have q53 : q ≠ 53 := by rintro rfl; exact h53 hqA
  have := hres q hmem q2 (by omega) q5 q53
  omega

/-- Every divisor `j` of `a / 2` (`a = v₂(n) ≡ 2 mod 4`) is `1` or `3 mod 8`. -/
theorem divisor_mod8 {n j : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha4 : padicValNat 2 n % 4 = 2)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1)
    (h53 : ¬ 53 ∣ 2 ^ padicValNat 2 n + 1)
    (hj : j ∣ padicValNat 2 n / 2) : j % 8 = 1 ∨ j % 8 = 3 := by
  obtain ⟨k, hk⟩ := hj
  have hodd : Odd (j * k) := by rw [← hk]; exact Nat.odd_iff.mpr (by omega)
  obtain ⟨hjo, hko⟩ := Nat.odd_mul.mp hodd
  obtain ⟨c, rfl⟩ := hjo
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ c = t + 1 := ⟨2 ^ c - 1, by have := Nat.one_le_two_pow (n := c); omega⟩
  have hpow : 2 ^ (2 * (2 * c + 1)) = 4 * (t + 1) ^ 4 := by
    rw [← ht, ← pow_mul, show 2 * (2 * c + 1) = 2 + c * 4 by ring, pow_add]; norm_num
  have hdivA : 2 ^ (2 * (2 * c + 1)) + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    have hs := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 * (2 * c + 1))) 1 hko
    rwa [one_pow, ← pow_mul, show 2 * (2 * c + 1) * k = padicValNat 2 n by
      rw [mul_assoc, ← hk]; omega] at hs
  rw [hpow, aurif] at hdivA
  have hL := dvd_trans (Dvd.intro _ rfl) hdivA
  have hM := dvd_trans (Dvd.intro_left _ rfl) hdivA
  have e : t % 15 ≡ t [MOD 15] := Nat.mod_modEq t 15
  have eL : 2 * (t % 15) * (t % 15 + 1) + 1 ≡ 2 * t * (t + 1) + 1 [MOD 15] :=
    ((e.mul_left 2).mul (e.add_right 1)).add_right 1
  have eM : 2 * (t % 15 + 1) * (t % 15 + 2) + 1 ≡ 2 * (t + 1) * (t + 2) + 1 [MOD 15] :=
    (((e.add_right 1).mul_left 2).mul (e.add_right 2)).add_right 1
  unfold Nat.ModEq at eL eM
  have hy := pow_mod15 c
  rw [ht] at hy
  have ha : 0 < padicValNat 2 n := by omega
  have c4 : c % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hc : c % 4
  · omega
  · omega
  · -- y ≡ 4, t ≡ 3 (mod 15): M ≡ 11, so M ≡ 2 (mod 3) and 5 ∤ M
    have t3 : t % 15 = 3 := by norm_num at hy; omega
    rw [t3] at eM; norm_num at eM
    have := Nat.mod_eq_zero_of_dvd (five_dvd h ha hres h53 hM (by omega))
    omega
  · -- y ≡ 8, t ≡ 7 (mod 15): L ≡ 8, so L ≡ 2 (mod 3) and 5 ∤ L
    have t7 : t % 15 = 7 := by norm_num at hy; omega
    rw [t7] at eL; norm_num at eL
    have := Nat.mod_eq_zero_of_dvd (five_dvd h ha hres h53 hL (by omega))
    omega

/-- `ord₅₃ 2 = 52`: since `13 ∤ a`, 53 does not divide `2 ^ a + 1`. -/
theorem no53 {a : ℕ} (h13 : ¬ 13 ∣ a) : ¬ 53 ∣ 2 ^ a + 1 := by
  intro h
  have hp : 2 ^ a % 53 = 2 ^ (a % 52) % 53 := by
    conv_lhs => rw [← Nat.div_add_mod a 52, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h0 : (2 ^ (a % 52) % 53 + 1) % 53 = 0 := by
    rw [← hp]; omega
  have hr : a % 52 < 52 := Nat.mod_lt _ (by norm_num)
  interval_cases hc : a % 52 <;> omega

/-- The facts added to the step: `a ≡ 2, 6 (mod 16)` and every odd prime factor of `a` is `1, 3 (mod 8)`. -/
theorem key {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha4 : padicValNat 2 n % 4 = 2)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4)
    (h13 : ¬ 13 ∣ padicValNat 2 n) :
    (padicValNat 2 n % 16 = 2 ∨ padicValNat 2 n % 16 = 6) ∧
      ∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n → l = 2 ∨ l % 8 = 1 ∨ l % 8 = 3 := by
  have hr' : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 :=
    fun p hp a b c d => (hres p hp a b c d).1
  have h53 := no53 h13
  refine ⟨?_, fun l hl hla => ?_⟩
  · have := divisor_mod8 h ha4 hr' h53 (dvd_refl _)
    omega
  · rcases hl.eq_two_or_odd with l2 | lodd
    · exact Or.inl l2
    · right
      have e : padicValNat 2 n = (padicValNat 2 n / 2) * 2 := by omega
      rw [e] at hla
      have hc : Nat.Coprime l 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      exact divisor_mod8 h ha4 hr' h53 (hc.dvd_of_dvd_mul_right hla)

-- the step with `a ≡ 2 (mod 16)` and the mod-8 restriction on the prime factors of `a`.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → 7 ∣ n → 13 ∣ n →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → ¬ 8191 ∣ n →
    padicValNat 2 n % 16 = 2 →
    (∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n → l = 2 ∨ l % 8 = 1 ∨ l % 8 = 3) → padicValNat 2 n ≤ A

-- the step with `a ≡ 6 (mod 16)` and the mod-8 restriction on the prime factors of `a`.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → 7 ∣ n → 13 ∣ n →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → ¬ 8191 ∣ n →
    padicValNat 2 n % 16 = 6 →
    (∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n → l = 2 ∨ l % 8 = 1 ∨ l % 8 = 3) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hn hS he h20 h28 ha4 h3 h5 hres hlist x1 x2 x3 x4 x5 => ?_⟩
  obtain ⟨hm, hl⟩ := key hn ha4 hres (hlist 13 (by decide))
  rcases hm with hm | hm
  · exact le_trans (h1 n hn hS he h20 h28 ha4 h3 h5 hres hlist x1 x2 x3 x4 x5 hm hl) (le_max_left _ _)
  · exact le_trans (h2 n hn hS he h20 h28 ha4 h3 h5 hres hlist x1 x2 x3 x4 x5 hm hl) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1

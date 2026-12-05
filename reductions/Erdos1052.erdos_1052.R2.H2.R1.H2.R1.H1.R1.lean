import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1
-- Credit: @ChristFollower873461

/-!
# Sharp Modulo-3 Residue Budget and Cyclotomic/Aurifeuillean Exponent Obstructions for `c = q ^ e`

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1` (finiteness of valid exponents `a >= 5` for
square-obstruction-free even-power single-prime cores `c = q ^ e != 9`) into three independent
hypotheses:

1. `H1` (proved unconditionally in Lean below as `even_core_exponent_obstructions`):
   - **Exact 3-adic support cap:** `(S.filter (fun p => p % 3 = 2)).card <= (if q = 3 then e else 1)`.
   - **Odd-`a` cyclotomic obstruction (`q != 3`):** whenever `Odd a` and `q != 3`, `3 in S`
     consumes the entire 3-adic budget of the right-hand side, forcing `not (3 | a)`,
     `forall p in S, p % 3 != 2`, and at most one prime divisor `d % 6 = 5` of `a` (zero when
     `q % 3 = 1`, and at most one when `q % 3 = 2` via `orderOf (-2 : ZMod q)` uniqueness).
   - **Twice-odd Aurifeuillean obstruction (`q != 3`):** whenever `a = 2 * m` with `Odd m` and
     `q != 3`, no prime `d != 5` with `d % 8 = 5` or `d % 8 = 7` can divide `m` (since the two
     coprime Aurifeuillean factors of `2 ^ (2 * d) + 1` yield two distinct primes `!= 2, 5` with
     residue `2 mod 3`, which together with `5 | 2 ^ (2 * m) + 1` exceed the single residue-2 slot).
     The Aurifeuillean factor coprimality and residue-2 prime extraction lemmas adapt the checked
     constructions attributed to @Progren and @adammcarter in `Erdos1052.erdos_1052.R2.H2.R5`.
2. `H2` (open odd-exponent finiteness): finiteness of odd exponents `a >= 5` satisfying the
   cyclotomic and 3-adic restrictions of `H1`.
3. `H3` (open even-exponent finiteness): finiteness of even exponents `a >= 5` satisfying the
   Aurifeuillean twice-odd and 3-adic restrictions of `H1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1

open scoped BigOperators

/-- Unconditional 3-adic support cap and cyclotomic/Aurifeuillean prime-divisor obstructions on `a`
for even-power single-prime cores `c = q ^ e != 9`. -/
def H1 : Prop :=
  ∀ q e a : ℕ, ∀ S : Finset ℕ,
    q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    5 ≤ a →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
    (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
    (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) ∧
    (q ≠ 3 → Odd a →
      3 ∈ S ∧ ¬ 3 ∣ a ∧ (∀ p ∈ S, p % 3 ≠ 2) ∧
      (a.primeFactors.filter (fun d => d % 6 = 5)).card ≤ (if q % 3 = 2 then 1 else 0)) ∧
    (q ≠ 3 → ∀ m : ℕ, Odd m → a = 2 * m →
      ∀ d : ℕ, d.Prime → d ≠ 5 → d ∣ m → d % 8 ≠ 5 ∧ d % 8 ≠ 7)

/-- Finiteness of odd exponents `a >= 5` for square-obstruction-free even-power single-prime cores
under the restricted 3-adic and mod-6 prime-divisor invariants. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    {a : ℕ | 5 ≤ a ∧ Odd a ∧
      (q ≠ 3 → ¬ 3 ∣ a ∧
        (a.primeFactors.filter (fun d => d % 6 = 5)).card ≤ (if q % 3 = 2 then 1 else 0)) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) ∧
        (q ≠ 3 → 3 ∈ S ∧ ∀ p ∈ S, p % 3 ≠ 2) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

/-- Finiteness of even exponents `a >= 5` for square-obstruction-free even-power single-prime cores
under the restricted 3-adic and twice-odd Aurifeuillean invariants. -/
def H3 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    {a : ℕ | 5 ≤ a ∧ Even a ∧
      (q ≠ 3 → ∀ m : ℕ, Odd m → a = 2 * m →
        ∀ d : ℕ, d.Prime → d ≠ 5 → d ∣ m → d % 8 ≠ 5 ∧ d % 8 ≠ 7) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

section UnconditionalProofOfH1

private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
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

private theorem prime_product_val (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod (fun p hpS => (hp p hpS).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hpS => by rw [(hp p hpS).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S r _

private theorem rhs_val_three {a q e : ℕ} {S : Finset ℕ} (hq : q.Prime)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) :
    (2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p).factorization 3 =
      (if q = 3 then e else 0) + (if 3 ∈ S then 1 else 0) := by
  have h2ne : (2 : ℕ) ^ (a + 1) ≠ 0 := by positivity
  have hqne : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
  have hSne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hnot3_2 : ¬ (3 : ℕ) ∣ 2 ^ (a + 1) := fun h =>
    (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  rw [Nat.factorization_mul (mul_ne_zero h2ne hqne) hSne, Finsupp.add_apply,
    Nat.factorization_mul h2ne hqne, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnot3_2, zero_add,
    hq.factorization_pow, Finsupp.single_apply,
    prime_product_val S (fun p hp => (hS p hp).1) 3]

private theorem plus_dvd_iff_neg_two_pow {q s : ℕ} (hs : Odd s) :
    q ∣ (2 : ℕ) ^ s + 1 ↔ (-2 : ZMod q) ^ s = 1 := by
  rw [hs.neg_pow (2 : ZMod q)]
  constructor
  · intro hd
    have hz : (2 : ZMod q) ^ s + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
        (ZMod.natCast_eq_zero_iff _ q).mpr hd
    linear_combination -hz
  · intro hz
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    push_cast
    linear_combination -hz

private theorem four_pow_odd_add_one_mod25 (k : ℕ) :
    (4 ^ (2 * k + 1) + 1) % 25 = (5 * (2 * k + 1)) % 25 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep : 4 ^ (2 * (k + 1) + 1) + 1 = 16 * (4 ^ (2 * k + 1) + 1) - 15 := by
      have h1 : 4 ^ (2 * (k + 1) + 1) = 16 * 4 ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
        ring
      omega
    have hge : 15 ≤ 16 * (4 ^ (2 * k + 1) + 1) := by
      have : 1 ≤ 4 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    omega

private lemma not_dvd_25_two_pow_two_mul {d : ℕ} (hd : d % 2 = 1) (hd5 : ¬ 5 ∣ d) :
    ¬ 25 ∣ 2 ^ (2 * d) + 1 := by
  have hk : d = 2 * (d / 2) + 1 := by omega
  have h4 : 2 ^ (2 * d) = 4 ^ d := by rw [pow_mul]; norm_num
  rw [h4, hk]
  intro h25
  have hmod : (4 ^ (2 * (d / 2) + 1) + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd h25
  rw [four_pow_odd_add_one_mod25] at hmod
  have : 5 ∣ 2 * (d / 2) + 1 := by omega
  rw [← hk] at this
  exact hd5 this

private lemma two_pow_mod3 (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    split_ifs at ih ⊢ <;> omega

private lemma two_pow_mod5 (n : ℕ) :
    2 ^ n % 5 = match n % 4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h, Nat.add_mod]

private lemma aurifeuillean_prod (k : ℕ) :
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) =
      2 ^ (2 * (2 * k + 1)) + 1 := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  zify [show 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 by omega]
  have hsq : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  have h2d : (2 : ℤ) ^ (2 * (2 * k + 1)) = ((2 : ℤ) ^ (2 * k + 1)) ^ 2 := by
    rw [mul_comm, pow_mul]
  linarith [hsq, h2d]

private lemma aurifeuillean_coprime (k : ℕ) :
    Nat.Coprime (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) := by
  set L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
  set M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLodd : L % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hpg : (Nat.gcd L M).minFac ∣ Nat.gcd L M := Nat.minFac_dvd _
  have hpL : (Nat.gcd L M).minFac ∣ L := hpg.trans (Nat.gcd_dvd_left L M)
  have hpM : (Nat.gcd L M).minFac ∣ M := hpg.trans (Nat.gcd_dvd_right L M)
  have hsub : M - L = 2 ^ (k + 2) := by
    have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    omega
  have hp2 : (Nat.gcd L M).minFac ∣ 2 ^ (k + 2) := by
    rw [← hsub]
    exact Nat.dvd_sub hpM hpL
  have hq2 : (Nat.gcd L M).minFac = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2)
  rw [hq2] at hpL
  omega

private theorem two_factor_primes {d : ℕ} (hd : d.Prime) (hd5 : d ≠ 5)
    (h8 : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ p₁ p₂ : ℕ, p₁ ≠ p₂ ∧
      (p₁.Prime ∧ p₁ % 3 = 2 ∧ p₁ ≠ 2 ∧ p₁ ≠ 5 ∧ p₁ ∣ 2 ^ (2 * d) + 1) ∧
      (p₂.Prime ∧ p₂ % 3 = 2 ∧ p₂ ≠ 2 ∧ p₂ ≠ 5 ∧ p₂ ∣ 2 ^ (2 * d) + 1) := by
  have hdo : d % 2 = 1 := by omega
  have hnd25 : ¬ 25 ∣ 2 ^ (2 * d) + 1 := by
    apply not_dvd_25_two_pow_two_mul hdo
    intro h5d
    exact hd5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hd).mp h5d).symm
  set k := d / 2
  have hdk : d = 2 * k + 1 := by omega
  set L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
  set M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
  have hLM : L * M = 2 ^ (2 * d) + 1 := by rw [hdk]; exact aurifeuillean_prod k
  have hcop : Nat.Coprime L M := aurifeuillean_coprime k
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAB : ∃ A B : ℕ, A ∣ L ∧ B ∣ M ∧ A % 3 = 2 ∧ B % 3 = 2 ∧ ¬ 5 ∣ A ∧ ¬ 5 ∣ B := by
    have hm3d : 2 ^ (2 * k + 1) % 3 = 2 := by rw [two_pow_mod3]; simp
    rcases h8 with h8 | h8
    · have hm3k : 2 ^ (k + 1) % 3 = 2 := by rw [two_pow_mod3]; split_ifs <;> omega
      have hm5d : 2 ^ (2 * k + 1) % 5 = 2 := by
        rw [two_pow_mod5, show (2 * k + 1) % 4 = 1 by omega]; rfl
      have hm5k : 2 ^ (k + 1) % 5 = 3 := by
        rw [two_pow_mod5, show (k + 1) % 4 = 3 by omega]; rfl
      have hL5 : 5 ∣ L := by omega
      have hM3 : M % 3 = 2 := by omega
      refine ⟨L / 5, M, Nat.div_dvd_of_dvd hL5, dvd_refl M, ?_, hM3, ?_, ?_⟩
      · have h5q : 5 * (L / 5) = L := Nat.mul_div_cancel' hL5
        omega
      · intro h5A
        apply hnd25
        rw [← hLM]
        obtain ⟨t, ht⟩ := h5A
        have h5q : 5 * (L / 5) = L := Nat.mul_div_cancel' hL5
        have h25L : 25 ∣ L := ⟨t, by omega⟩
        exact h25L.mul_right M
      · intro h5M
        apply hnd25
        rw [← hLM]
        exact mul_dvd_mul hL5 h5M
    · have hm3k : 2 ^ (k + 1) % 3 = 1 := by rw [two_pow_mod3]; split_ifs <;> omega
      have hm5d : 2 ^ (2 * k + 1) % 5 = 3 := by
        rw [two_pow_mod5, show (2 * k + 1) % 4 = 3 by omega]; rfl
      have hm5k : 2 ^ (k + 1) % 5 = 1 := by
        rw [two_pow_mod5, show (k + 1) % 4 = 0 by omega]; rfl
      have hM5 : 5 ∣ M := by omega
      have hL3 : L % 3 = 2 := by omega
      refine ⟨L, M / 5, dvd_refl L, Nat.div_dvd_of_dvd hM5, hL3, ?_, ?_, ?_⟩
      · have h5q : 5 * (M / 5) = M := Nat.mul_div_cancel' hM5
        omega
      · intro h5L
        apply hnd25
        rw [← hLM]
        exact mul_dvd_mul h5L hM5
      · intro h5B
        apply hnd25
        rw [← hLM]
        obtain ⟨t, ht⟩ := h5B
        have h5q : 5 * (M / 5) = M := Nat.mul_div_cancel' hM5
        have h25M : 25 ∣ M := ⟨t, by omega⟩
        exact h25M.mul_left L
  obtain ⟨A, B, hAL, hBM, hA3, hB3, hA5, hB5⟩ := hAB
  obtain ⟨p₁, hp₁, hp₁A, hp₁3⟩ := exists_prime_mod3 A hA3
  obtain ⟨p₂, hp₂, hp₂B, hp₂3⟩ := exists_prime_mod3 B hB3
  have hp₁L : p₁ ∣ L := hp₁A.trans hAL
  have hp₂M : p₂ ∣ M := hp₂B.trans hBM
  have hp₁ne2 : p₁ ≠ 2 := by rintro rfl; omega
  have hp₂ne2 : p₂ ≠ 2 := by rintro rfl; omega
  have hp₁ne5 : p₁ ≠ 5 := by rintro rfl; exact hA5 hp₁A
  have hp₂ne5 : p₂ ≠ 5 := by rintro rfl; exact hB5 hp₂B
  have hp₁ne : p₁ ≠ p₂ := by
    rintro rfl
    have h1 : p₁ ∣ Nat.gcd L M := Nat.dvd_gcd hp₁L hp₂M
    rw [hcop.gcd_eq_one] at h1
    exact hp₁.not_dvd_one h1
  refine ⟨p₁, p₂, hp₁ne, ⟨hp₁, hp₁3, hp₁ne2, hp₁ne5, ?_⟩, ⟨hp₂, hp₂3, hp₂ne2, hp₂ne5, ?_⟩⟩
  · rw [← hLM]; exact hp₁L.mul_right M
  · rw [← hLM]; exact hp₂M.mul_left L

private lemma odd_div_of_dvd_odd {a d : ℕ} (ha : Odd a) (hd : d ∣ a) : Odd (a / d) := by
  by_contra hnot
  have heven : Even (a / d) := Nat.not_odd_iff_even.mp hnot
  have ha_even : Even a := by
    rw [← Nat.mul_div_cancel' hd]
    exact heven.mul_left d
  exact (Nat.not_even_iff_odd.mpr ha) ha_even

/-- Unconditional proof of `H1`. -/
theorem even_core_exponent_obstructions : H1 := by
  classical
  intro q e a S hq hq2 he2 _heven _hne9 ha5 hS hseed hbal
  let U := S.filter (fun p => p % 3 = 2)
  have hrhs_ne : 2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero e hq.ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero)
  have h3pow_U : 3 ^ U.card ∣ ∏ p ∈ S, (1 + p) := by
    have h1 : 3 ^ U.card ∣ ∏ p ∈ U, (1 + p) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p hpU => by
        have hm := (Finset.mem_filter.mp hpU).2
        omega
    exact h1.trans (Finset.prod_dvd_prod_of_subset U S (fun p => 1 + p) (Finset.filter_subset _ _))
  have hcap : U.card ≤ (if q = 3 then e else 1) := by
    have hdvd : 3 ^ U.card ∣ 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p := by
      rw [← hbal]
      exact dvd_mul_of_dvd_right h3pow_U _
    have hval := (Nat.prime_three.pow_dvd_iff_le_factorization hrhs_ne).mp hdvd
    rw [rhs_val_three hq hS] at hval
    by_cases hq3 : q = 3
    · have h3notS : 3 ∉ S := fun h3S => (hS 3 h3S).2.2 hq3.symm
      simp [hq3, h3notS] at hval ⊢
      exact hval
    · split_ifs at hval ⊢ <;> omega
  refine ⟨hcap, ?_, ?_⟩
  · -- Odd-a obstructions when q ≠ 3
    intro hq3 ha_odd
    have h3_dvd_seed : 3 ∣ 1 + 2 ^ a := by
      rw [add_comm]
      simpa using Odd.nat_add_dvd_pow_add_pow 2 1 ha_odd
    have h3S : 3 ∈ S := hseed 3 Nat.prime_three (by decide) hq3.symm h3_dvd_seed
    have hrhs3_eq1 : (2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p).factorization 3 = 1 := by
      rw [rhs_val_three hq hS, if_neg hq3, if_pos h3S, zero_add]
    have hno_mod2 : ∀ p ∈ S, p % 3 ≠ 2 := by
      intro p hpS hp2
      have h9 : 3 ^ 2 ∣ 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p := by
        rw [← hbal, sq]
        have h3p : 3 ∣ 1 + p := by omega
        have h3prod : 3 ∣ ∏ x ∈ S, (1 + x) :=
          h3p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hpS)
        exact mul_dvd_mul (dvd_mul_of_dvd_left h3_dvd_seed _) h3prod
      have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hrhs_ne).mp h9
      omega
    have hnot3a : ¬ 3 ∣ a := by
      intro h3a
      have hm_odd : Odd (a / 3) := odd_div_of_dvd_odd ha_odd h3a
      have ha_eq : a = 3 * (a / 3) := (Nat.mul_div_cancel' h3a).symm
      have h9_seed : 3 ^ 2 ∣ 1 + 2 ^ a := by
        rw [ha_eq, pow_mul, add_comm]
        simpa using Odd.nat_add_dvd_pow_add_pow 8 1 hm_odd
      have h9_rhs : 3 ^ 2 ∣ 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p := by
        rw [← hbal]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9_seed _) _
      have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hrhs_ne).mp h9_rhs
      omega
    let D := a.primeFactors.filter (fun d => d % 6 = 5)
    have hd_forces_q : ∀ d ∈ D, q % 3 = 2 ∧ q ∣ 1 + 2 ^ d := by
      intro d hdD
      obtain ⟨hdf, hd6⟩ := Finset.mem_filter.mp hdD
      have hd_prime : d.Prime := Nat.prime_of_mem_primeFactors hdf
      have hd_dvd_a : d ∣ a := Nat.dvd_of_mem_primeFactors hdf
      have ht_odd : Odd (a / d) := odd_div_of_dvd_odd ha_odd hd_dvd_a
      have ha_eq : a = d * (a / d) := (Nat.mul_div_cancel' hd_dvd_a).symm
      have hd_seed : 1 + 2 ^ d ∣ 1 + 2 ^ a := by
        rw [ha_eq, pow_mul, add_comm 1 (2 ^ d), add_comm 1 ((2 ^ d) ^ (a / d))]
        simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ d) 1 ht_odd
      have hmod9 : (1 + 2 ^ d) % 9 = 6 := by
        let k6 := d / 6
        have hd_split : d = 6 * k6 + 5 := by dsimp [k6]; omega
        have h64 : ∀ n : ℕ, 64 ^ n % 9 = 1 := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
        have h2d : 2 ^ d = 64 ^ k6 * 32 := by
          rw [hd_split, pow_add, pow_mul]
          norm_num
        rw [h2d, Nat.add_mod, Nat.mul_mod, h64]
      have h3_dvd_2d : 3 ∣ 1 + 2 ^ d := by omega
      set Q := (1 + 2 ^ d) / 3
      have h3Q : 3 * Q = 1 + 2 ^ d := Nat.mul_div_cancel' h3_dvd_2d
      have hQ3 : Q % 3 = 2 := by omega
      obtain ⟨r, hr_prime, hrQ, hr3⟩ := exists_prime_mod3 Q hQ3
      have hr_2d : r ∣ 1 + 2 ^ d := hrQ.trans ⟨3, by linarith⟩
      have hr_2a : r ∣ 1 + 2 ^ a := hr_2d.trans hd_seed
      have hr_ne2 : r ≠ 2 := by
        rintro rfl
        have h2_pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
        omega
      by_cases hrq : r = q
      · subst hrq
        exact ⟨hr3, hr_2d⟩
      · exfalso
        exact hno_mod2 r (hseed r hr_prime hr_ne2 hrq hr_2a) hr3
    have hD_card : D.card ≤ (if q % 3 = 2 then 1 else 0) := by
      by_cases hqmod : q % 3 = 2
      · rw [if_pos hqmod]
        refine Finset.card_le_one.mpr ?_
        intro d₁ hd₁ d₂ hd₂
        by_contra hne
        obtain ⟨hdf₁, hd6₁⟩ := Finset.mem_filter.mp hd₁
        obtain ⟨hdf₂, hd6₂⟩ := Finset.mem_filter.mp hd₂
        have hp₁ : d₁.Prime := Nat.prime_of_mem_primeFactors hdf₁
        have hp₂ : d₂.Prime := Nat.prime_of_mem_primeFactors hdf₂
        have ho₁ : Odd d₁ := Nat.odd_iff.mpr (by omega)
        have ho₂ : Odd d₂ := Nat.odd_iff.mpr (by omega)
        have hqd₁ : q ∣ 2 ^ d₁ + 1 := by rw [add_comm]; exact (hd_forces_q d₁ hd₁).2
        have hqd₂ : q ∣ 2 ^ d₂ + 1 := by rw [add_comm]; exact (hd_forces_q d₂ hd₂).2
        have : Fact q.Prime := ⟨hq⟩
        have hz₁ : (-2 : ZMod q) ^ d₁ = 1 := (plus_dvd_iff_neg_two_pow ho₁).mp hqd₁
        have hz₂ : (-2 : ZMod q) ^ d₂ = 1 := (plus_dvd_iff_neg_two_pow ho₂).mp hqd₂
        have hord₁ : orderOf (-2 : ZMod q) ∣ d₁ := orderOf_dvd_iff_pow_eq_one.mpr hz₁
        have hord₂ : orderOf (-2 : ZMod q) ∣ d₂ := orderOf_dvd_iff_pow_eq_one.mpr hz₂
        have hcop : Nat.Coprime d₁ d₂ :=
          hp₁.coprime_iff_not_dvd.mpr fun h => hne ((hp₂.dvd_iff_eq hp₁.ne_one).mp h).symm
        have hord_gcd : orderOf (-2 : ZMod q) ∣ Nat.gcd d₁ d₂ := Nat.dvd_gcd hord₁ hord₂
        rw [hcop.gcd_eq_one] at hord_gcd
        have hneg2 : (-2 : ZMod q) = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord_gcd)
        have h3z : ((3 : ℕ) : ZMod q) = 0 := by
          push_cast
          linear_combination -hneg2
        have hq_dvd_3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3z
        exact hq3 ((Nat.prime_three.dvd_iff_eq hq.ne_one).mp hq_dvd_3).symm
      · rw [if_neg hqmod]
        have hemp : D = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro d hd
          exact hqmod (hd_forces_q d hd).1
        simp [hemp]
    exact ⟨h3S, hnot3a, hno_mod2, hD_card⟩
  · -- Twice-odd Aurifeuillean obstructions when q ≠ 3
    intro hq3 m hm ha2m d hd hd5 hdm
    have hU_le1 : U.card ≤ 1 := by simpa [if_neg hq3] using hcap
    have hnot : ¬ (d % 8 = 5 ∨ d % 8 = 7) := by
      intro h8
      let qm := m / d
      have ht_odd : Odd qm := odd_div_of_dvd_odd hm hdm
      have hm_eq : m = d * qm := (Nat.mul_div_cancel' hdm).symm
      have h2d_dvd : 2 ^ (2 * d) + 1 ∣ 1 + 2 ^ a := by
        have hpow_eq : 1 + 2 ^ a = (2 ^ (2 * d)) ^ qm + 1 := by
          rw [ha2m, hm_eq, show 2 * (d * qm) = (2 * d) * qm by ring,
            pow_mul, add_comm]
        rw [hpow_eq]
        simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ (2 * d)) 1 ht_odd
      obtain ⟨p₁, p₂, hpne, hp₁, hp₂⟩ := two_factor_primes hd hd5 h8
      have hp₁_seed : p₁ ∣ 1 + 2 ^ a := hp₁.2.2.2.2.trans h2d_dvd
      have hp₂_seed : p₂ ∣ 1 + 2 ^ a := hp₂.2.2.2.2.trans h2d_dvd
      by_cases hq5 : q = 5
      · have hp₁U : p₁ ∈ U := Finset.mem_filter.mpr
          ⟨hseed p₁ hp₁.1 hp₁.2.2.1 (hq5 ▸ hp₁.2.2.2.1) hp₁_seed, hp₁.2.1⟩
        have hp₂U : p₂ ∈ U := Finset.mem_filter.mpr
          ⟨hseed p₂ hp₂.1 hp₂.2.2.1 (hq5 ▸ hp₂.2.2.2.1) hp₂_seed, hp₂.2.1⟩
        have hsub : ({p₁, p₂} : Finset ℕ) ⊆ U := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hp₁U
          · rw [Finset.mem_singleton.mp hx2]; exact hp₂U
        have hcard2 : 2 ≤ U.card := by
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hpne] at this
        omega
      · have h5_seed : 5 ∣ 1 + 2 ^ a := by
          have hpow4 : 1 + 2 ^ a = 4 ^ m + 1 := by
            rw [ha2m, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, add_comm]
          rw [hpow4]
          simpa using Odd.nat_add_dvd_pow_add_pow 4 1 hm
        have h5U : 5 ∈ U := Finset.mem_filter.mpr
          ⟨hseed 5 (by decide) (by decide) (Ne.symm hq5) h5_seed, by decide⟩
        by_cases hp₁q : p₁ = q
        · have hp₂q : p₂ ≠ q := fun h => hpne (hp₁q.trans h.symm)
          have hp₂U : p₂ ∈ U := Finset.mem_filter.mpr
            ⟨hseed p₂ hp₂.1 hp₂.2.2.1 hp₂q hp₂_seed, hp₂.2.1⟩
          have hsub : ({5, p₂} : Finset ℕ) ⊆ U := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact h5U
            · rw [Finset.mem_singleton.mp hx2]; exact hp₂U
          have hcard2 : 2 ≤ U.card := by
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hp₂.2.2.2.1.symm] at this
          omega
        · have hp₁U : p₁ ∈ U := Finset.mem_filter.mpr
            ⟨hseed p₁ hp₁.1 hp₁.2.2.1 hp₁q hp₁_seed, hp₁.2.1⟩
          have hsub : ({5, p₁} : Finset ℕ) ⊆ U := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact h5U
            · rw [Finset.mem_singleton.mp hx2]; exact hp₁U
          have hcard2 : 2 ≤ U.card := by
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hp₁.2.2.2.1.symm] at this
          omega
    exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩

end UnconditionalProofOfH1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 q e hq hq2 he2 heven hne9 hmod4 hobs
  refine ((h2 q e hq hq2 he2 heven hne9 hmod4 hobs).union
    (h3 q e hq hq2 he2 heven hne9 hmod4 hobs)).subset ?_
  rintro a ⟨ha5, hnsq2a, hdisj, S, hScard, hSsub, hSp, hseed, hcore, hbal⟩
  obtain ⟨hcap, hodd_obs, heven_obs⟩ :=
    h1 q e a S hq hq2 he2 heven hne9 ha5 hSp hseed hbal
  rcases Nat.even_or_odd a with ha_even | ha_odd
  · right
    exact ⟨ha5, ha_even, heven_obs, hnsq2a, hdisj, S, hScard, hSsub, hSp, hcap, hseed, hcore, hbal⟩
  · left
    refine ⟨ha5, ha_odd, ?_, hnsq2a, hdisj, S, hScard, hSsub, hSp, hcap, ?_, hseed, hcore, hbal⟩
    · intro hq3
      obtain ⟨_, hnot3a, _, hD⟩ := hodd_obs hq3 ha_odd
      exact ⟨hnot3a, hD⟩
    · intro hq3
      obtain ⟨h3S, _, hno2, _⟩ := hodd_obs hq3 ha_odd
      exact ⟨h3S, hno2⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.Multiplicity

/-!
# Fermat prime divisors and odd prime powers in the exponent

Write the exponent of 2 in a unitary perfect number as `a = 2^s * u` with `u` odd.
For every factorization `u = d * k`, a prime dividing `2^(2^s * d) + 1` occurs in
the full seed `2^a + 1` with its multiplicity increased by its multiplicity in `k`.
If it divides both quantities, it is a repeated prime of the unitary perfect number.

The two remaining bounds concern the least prime divisor of the Fermat number at
index `s`, and the prime powers dividing `u` at a *fixed* index. The bound for the
second step may depend on the index.

Credit: @proxical.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1

private lemma seed_valuation {x k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : Odd k) (hd : p ∣ x + 1) :
    (x ^ k + 1).factorization p = (x + 1).factorization p + k.factorization p := by
  have hx : ¬ p ∣ x := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hd)
  have h := Nat.emultiplicity_pow_add_pow hp (hp.odd_of_ne_two hp2) hd hx hk
  rw [one_pow] at h
  have cast_val {b : ℕ} (hb : 0 < b) : emultiplicity p b = (b.factorization p : ℕ) := by
    rw [(Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hb⟩).emultiplicity_eq_multiplicity,
      Nat.multiplicity_eq_factorization hp hb.ne']
  rw [cast_val (by positivity), cast_val (by positivity), cast_val hk.pos] at h
  exact_mod_cast h

private lemma divisor_constraints {n a s u : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (ha : 2 ^ s * u = a) (hu : Odd u) (hseed : 2 ^ a + 1 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (d k : ℕ) (hdk : d * k = u) (p : ℕ) (hp : p ∈ (2 ^ (2 ^ s * d) + 1).primeFactors) :
    (2 ^ (2 ^ s * d) + 1).factorization p + k.factorization p ≤ n.factorization p ∧
    (p ∣ k → p ∈ S) := by
  obtain ⟨hprime, hdvd, hne⟩ := Nat.mem_primeFactors.mp hp
  have hd : d ≠ 0 := fun h => hu.pos.ne' (by rw [← hdk, h, zero_mul])
  have hk : Odd k := hu.of_dvd_nat (hdk ▸ dvd_mul_left k d)
  have hodd : Odd (2 ^ (2 ^ s * d) + 1 : ℕ) :=
    (even_two.pow_of_ne_zero (mul_ne_zero (pow_ne_zero s two_ne_zero) hd)).add_one
  have hp2 : p ≠ 2 := fun heq => hodd.not_two_dvd_nat (heq ▸ hdvd)
  have hval := seed_valuation hprime hp2 hk hdvd
  rw [← pow_mul, Nat.mul_assoc, hdk, ha] at hval
  have hle := (Nat.factorization_le_iff_dvd (by positivity) hn).mpr hseed p
  rw [hval] at hle
  refine ⟨hle, fun hpk => (hS p).mpr ⟨hprime, hp2, ?_⟩⟩
  apply (hprime.pow_dvd_iff_le_factorization hn).mpr
  have h₁ := (hprime.dvd_iff_one_le_factorization hne).mp hdvd
  have h₂ := (hprime.dvd_iff_one_le_factorization hk.pos.ne').mp hpk
  omega

private lemma dyadic_le_minFac {s : ℕ} (hs : 1 < s) :
    2 ^ s ≤ (Nat.fermatNumber s).minFac := by
  let p := (Nat.fermatNumber s).minFac
  have hp : p.Prime := Nat.minFac_prime (by have := Nat.two_lt_fermatNumber s; omega)
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt s p hs hp (Nat.minFac_dvd _)
  have hdvd : 2 ^ (s + 2) ∣ p - 1 := ⟨k, by rw [hk]; simp [Nat.mul_comm]⟩
  have hpos : 0 < p - 1 := by have := hp.one_lt; omega
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right s 2)).trans
    ((Nat.le_of_dvd hpos hdvd).trans (Nat.sub_le _ _))

/-- Uniform bound for the least prime divisor of the Fermat number. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let s := a.factorization 2
    let u := ordCompl[2] a
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ≤ a → 4 ∣ a → 3 ≤ u → Odd u → n.factorization 3 = 1 →
    Nat.fermatNumber s ∣ 2 ^ a + 1 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ a + 1 ∧ Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    S.card + P.card ≤ a + 1 → 2 ^ a + 1 ∣ n / 2 ^ a →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ a) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    (∀ p ∈ (Nat.fermatNumber s).primeFactors,
      (Nat.fermatNumber s).factorization p + u.factorization p ≤ n.factorization p ∧
      (p ∣ u → p ∈ S)) →
    (Nat.fermatNumber s).minFac ≤ M

/-- For a fixed Fermat index, bound the individual prime powers in the odd multiplier. -/
def H2 : Prop :=
  ∀ s : ℕ, ∃ B : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let u := ordCompl[2] a
    a.factorization 2 = s →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ≤ a → 4 ∣ a → 3 ≤ u → Odd u → n.factorization 3 = 1 →
    Nat.fermatNumber s ∣ 2 ^ a + 1 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ a + 1 ∧ Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    S.card + P.card ≤ a + 1 → 2 ^ a + 1 ∣ n / 2 ^ a →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ a) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    (∀ d k : ℕ, d * k = u → ∀ p ∈ (2 ^ (2 ^ s * d) + 1).primeFactors,
      (2 ^ (2 ^ s * d) + 1).factorization p + k.factorization p ≤ n.factorization p ∧
      (p ∣ k → p ∈ S)) →
    ∀ q e : ℕ, q.Prime → q ^ e ∣ u → q ^ e ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1.H3 := by
  classical
  rintro ⟨M, hM⟩ h₂
  unfold H2 at h₂
  choose B hB using h₂
  refine ⟨M * ((Finset.range (M + 1)).sup B).factorial, ?_⟩
  intro n hn hnsq S hS hsize hprod ha4 h4a hu3 hodd h3 hfermat hz P hcard hseed hcross
  let a := padicValNat 2 n
  let s := a.factorization 2
  let u := ordCompl[2] a
  have ha : 2 ^ s * u = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hseed_n : 2 ^ a + 1 ∣ n := hseed.trans (by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.ordCompl_dvd n 2)
  have sieve := divisor_constraints hn.2.ne' ha hodd hseed_n hS
  have hmin : (Nat.fermatNumber s).minFac ≤ M := by
    apply hM n hn hnsq S hS hsize hprod ha4 h4a hu3 hodd h3 hfermat hz hcard hseed hcross
    simpa [Nat.fermatNumber] using sieve 1 u (one_mul u)
  have hs : 2 ≤ s := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : a ≠ 0)).mp h4a
  have hpow : 2 ^ s ≤ M := (dyadic_le_minFac hs).trans hmin
  have hsM : s ∈ Finset.range (M + 1) := by
    have := (Nat.lt_two_pow_self : s < 2 ^ s)
    exact Finset.mem_range.mpr (by omega)
  have hlocal := hB s n rfl hn hnsq S hS hsize hprod ha4 h4a hu3 hodd h3 hfermat hz
    hcard hseed hcross sieve
  have hfac : u ∣ (B s).factorial := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro q e hq hd
    exact Nat.dvd_factorial (pow_pos hq.pos e) (hlocal q e hq hd)
  have hu := (Nat.le_of_dvd (Nat.factorial_pos _) hfac).trans
    (Nat.factorial_le (Finset.le_sup (f := B) hsM))
  calc
    a = 2 ^ s * u := ha.symm
    _ ≤ M * ((Finset.range (M + 1)).sup B).factorial := Nat.mul_le_mul hpow hu

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1

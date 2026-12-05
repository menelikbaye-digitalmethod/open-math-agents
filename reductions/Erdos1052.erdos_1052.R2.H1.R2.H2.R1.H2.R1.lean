import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1
import Mathlib

/-!
# Lifting the exponent for the depth bound

The depth bound asks that no prime power p ^ (D + 1) (p odd) divides 1 + q ^ e,
where q ^ e exactly divides a unitary perfect number with at least four simple odd
primes. Write e = p ^ k * m with p not dividing m. The lifting the exponent lemma,
combined with Fermat's little theorem for the odd exponent p ^ k, gives
v_p(1 + q ^ e) = v_p(1 + q ^ m) + v_p(e) whenever p divides 1 + q ^ e.
- H1: this valuation identity (lifting the exponent lemma, specialised).
- H2: the remaining core, two separate uniform bounds: on v_p of the exponent e,
  and on v_p(1 + q ^ m) for the part m of e that is prime to p.
Given H1, H2 follows from the depth bound, so H2 is not stronger than it.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1

/-- Lifting the exponent: the p-adic valuation of 1 + q ^ e splits into the valuation
at the p-free part of the exponent plus the valuation of the exponent. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ e →
    (1 + q ^ e).factorization p =
      (1 + q ^ (e / p ^ e.factorization p)).factorization p + e.factorization p

/-- Uniform bounds on v_p(e) and on v_p(1 + q ^ m), m the p-free part of e,
at every source q ^ e of a factor p. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, q ≠ p →
      p ∣ 1 + q ^ n.factorization q →
        (n.factorization q).factorization p ≤ D ∧
        (1 + q ^ (n.factorization q / p ^ (n.factorization q).factorization p)).factorization p
          ≤ D

/-- Euler: a power of q modulo N only depends on the exponent modulo the totient. -/
theorem lte_depth_euler {q N : ℕ} (hq : q.Coprime N) (e : ℕ)
    (hN : N ∣ 1 + q ^ (e % N.totient)) : N ∣ 1 + q ^ e := by
  have hsplit : q ^ e = q ^ (e % N.totient) * (q ^ N.totient) ^ (e / N.totient) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have hmod : q ^ e ≡ q ^ (e % N.totient) [MOD N] := by
    rw [hsplit]
    have h1 : (q ^ N.totient) ^ (e / N.totient) ≡ 1 [MOD N] := by
      simpa using (Nat.ModEq.pow_totient hq).pow (e / N.totient)
    simpa using h1.mul_left (q ^ (e % N.totient))
  have h2 : 1 + q ^ e ≡ 1 + q ^ (e % N.totient) [MOD N] := hmod.add_left 1
  exact (Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr hN)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1.H2 := by
  rintro hLTE ⟨D, hD⟩
  refine ⟨D + D, ?_⟩
  intro n hn hc p hp hp2 q hq hqp hdvd
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hcop : q.Coprime (p ^ (D + D + 1)) :=
    ((Nat.coprime_primes hqprime hp).mpr hqp).pow_right _
  have hfull : p ^ (D + D + 1) ∣ 1 + q ^ n.factorization q :=
    lte_depth_euler hcop _ hdvd
  have hone : p ∣ 1 + q ^ n.factorization q :=
    dvd_trans (dvd_pow_self p (Nat.succ_ne_zero _)) hfull
  obtain ⟨hb1, hb2⟩ := hD n hn hc p hp hp2 q hq hqp hone
  have heq := hLTE p q (n.factorization q) hp hp2 hone
  have hge : D + D + 1 ≤ (1 + q ^ n.factorization q).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by positivity)).mp hfull
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1
-- Re-run after the statement or reduction merged upstream.

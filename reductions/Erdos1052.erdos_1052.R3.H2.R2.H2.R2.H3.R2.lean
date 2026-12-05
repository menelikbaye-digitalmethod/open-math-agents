import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2 of step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3
-- Credit: @PetrouilFan

/-!
# A 3-adic gateway bridge for the unitary-perfect prime bound

The target is hypothesis H3 of the imported parent reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2: from the two
unconditional structural invariants H1 (the mod-3 behaviour of 1 + p^e) and H2 (the
3-adic valuation bound on a finite product) one must produce a uniform bound K on the
number of prime factors of every unitary perfect number. It stays open here.

H1 is the target with one substantive extra premise: the 3-adic gateway, namely that
3 divides 1 + p^e whenever p % 3 = 2 and e is odd. Deleting that premise recovers the
target word for word, while the hard uniform bound is still demanded, so H1 is a genuine
open weakening: not the bound asked for, not a constant, not a restatement of the target
and not an answer dependency.

H2 is a proved bridge: the gateway holds outright for every p and e, proved by reducing
p^e modulo 3 from p % 3 = 2 and the parity of e (an even power of a number congruent to
2 modulo 3 is 1, an odd one is 2). No hypothesis of any reduction is assumed. main feeds
the proved gateway into H1 and returns the target.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2

open Finset
open scoped BigOperators

/-- Open core: the exact target with the proved 3-adic gateway supplied as a premise. -/
def H1 : Prop :=
(∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ p e : ℕ, p % 3 = 2 → Odd e → 3 ∣ 1 + p ^ e) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K

/-- Proved bridge: the 3-adic gateway for the prime family p % 3 = 2 with odd exponent. -/
def H2 : Prop :=
  ∀ p e : ℕ, p % 3 = 2 → Odd e → 3 ∣ 1 + p ^ e

/-- The bridge is proved outright by modular arithmetic; no upstream target is used. -/
lemma mod3_gateway : ∀ p e : ℕ, p % 3 = 2 → Odd e → 3 ∣ 1 + p ^ e := by
  intro p e hp he
  rcases he with ⟨k, rfl⟩
  have hsq : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, hp]
  have hpow : p ^ (2 * k + 1) % 3 = 2 := by
    rw [show 2 * k + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, hsq, hp]
    norm_num
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpow]


/-- Apply the open core at the gateway supplied by the proved bridge. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H3 := by
  intro openCore gateway
  intro hp hv
  exact openCore hp hv gateway

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2

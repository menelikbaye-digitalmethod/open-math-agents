import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3
-- Credit: @PetrouilFan

/-!
# No small prime divides the odd part of the exponent

The target is H3 of the merged reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1: the family of unitary
perfect numbers whose only repeated odd prime is 3, with exponent 11, whose
two-adic exponent a = padicValNat 2 n is 8 mod 16, at least 262, and avoids
the proved odd-multiple sieve up to 400.  A uniform bound on a is open.

The imported parent proves, with no hypotheses, the sieve theorem: under the
unitary balance, a is no odd multiple of any d from 1 to 400 outside a fixed
finite exception set.  Specialised to d = 8p for a prime p dividing a / 8,
it forces every such p to exceed 50.  That proved exclusion is the bridge.

H1 asks for the uniform bound on the target family with the exclusion written
as an explicit premise: a proper weakening (dropping it recovers the target,
and the bound stays open).  H2 supplies the premise from the target hypotheses
using only the merged parent's proved sieve.  The glue composes them; neither
hypothesis restates the target, mentions an answer, or splits bookkeeping.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- Open core: uniform bound assuming no prime below 53 divides the odd part. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 11 →
    padicValNat 2 n % 16 = 8 → 262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p, p.Prime → p ∣ padicValNat 2 n / 8 → 53 ≤ p) →
    padicValNat 2 n ≤ B

/-- Upstream-proved bridge: no prime below 53 divides the odd part a / 8. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 11 →
    padicValNat 2 n % 16 = 8 → 262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ p, p.Prime → p ∣ padicValNat 2 n / 8 → 53 ≤ p

/-- The bridge is proved from the merged parent's sieve and balance. -/
lemma bridge : H2 := by
  intro n h hiff he hmod hlo hs p hp hpdiv
  have hn0 : n ≠ 0 := h.2.ne'
  have hs1 : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hnot : ¬ 2 ≤ n.factorization r := fun hge =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs1
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [he] at E
  have hsv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.sieve hP h3P E
  rw [ha] at hsv
  by_contra hnot53
  have hp_pos : 0 < p := hp.pos
  have hp_two : 2 ≤ p := hp.two_le
  have hp_le52 : p ≤ 52 := by omega
  have hbodd : (padicValNat 2 n / 8) % 2 = 1 := by omega
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    subst p
    omega
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with hp2 | hodd
    · omega
    · exact hodd
  have hp_le50 : p ≤ 50 := by
    by_contra hbig
    have hc : p = 51 ∨ p = 52 := by omega
    rcases hc with rfl | rfl <;> norm_num at hp
  obtain ⟨k, hk⟩ := hpdiv
  have haeq : padicValNat 2 n = 8 * (padicValNat 2 n / 8) := by omega
  rw [hk] at haeq
  have hkodd : k % 2 = 1 := by
    rw [hk, Nat.mul_mod] at hbodd
    simpa [hpodd] using hbodd
  obtain ⟨t, ht⟩ : ∃ t, k = 2 * t + 1 := by
    refine ⟨k / 2, ?_⟩
    calc
      k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      _ = 2 * (k / 2) + 1 := by rw [hkodd]
  subst k
  have hmod_eq : padicValNat 2 n % (2 * (8 * p)) = 8 * p := by
    rw [haeq]
    rw [show 8 * (p * (2 * t + 1)) = 8 * p + (2 * (8 * p)) * t by ring]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by nlinarith [hp_pos])
  have hdnot : (8 * p) ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) := by
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals omega
  exact hsv (8 * p) (by omega) (by omega) hdnot hmod_eq

/-- Compose the weakening with the proved bridge. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨B, hB⟩ hP
  refine ⟨B, fun n h hiff he hmod hlo hs => ?_⟩
  exact hB n h hiff he hmod hlo hs (hP n h hiff he hmod hlo hs)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4

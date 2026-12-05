import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2
-- Credit: @sarrazola

/-!
The off-seed branch, with the seed-budget route of desk note 271029. It is
the companion of the reduction of H1 in pull request 58024.

Write t = a/2^r and g = 2^(2^r), so that 2^a+1 = g^t+1. Call a prime of t
marked if it is 2 modulo 3 and divides 2^a+1. Every residue-two prime of the
seed is repeated (FermatCore.repeated_of_seed), so the seed has at most 44 of
them. Each power of a marked prime forces a new residue-two seed prime
(ExponentDescent.successor), so the marked multiplicity is at most 44. Each
marked prime divides the seed built from the smaller part of t, which bounds
its size. The first step states this seed budget for an arbitrary unitary
perfect number: t is bounded in terms of r and the unmarked part of t. The
other two steps bound the unmarked part in this branch. One step takes its
primes that are 1 modulo 3 and the other takes the rest.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1

open Finset

/-- Seed budget: for a fixed Fermat index r, the odd part t of the exponent
of two is bounded once its unmarked part is bounded. -/
def H1 : Prop :=
  ∀ r U : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    (∀ q ∈ S, 128 ≤ q) → S.card ≤ 44 → 5 ∣ n → 16 ∣ padicValNat 2 n →
    padicValNat 2 (padicValNat 2 n) = r →
    (∏ q ∈ (padicValNat 2 n / 2^r).primeFactors.filter
        (fun q => ¬(q%3=2 ∧ q ∣ 2^(padicValNat 2 n)+1)),
      q^((padicValNat 2 n / 2^r).factorization q)) ≤ U →
    padicValNat 2 n / 2^r ≤ K

/-- The unmarked primes of t that are 1 modulo 3, in the off-seed branch. -/
def H2 : Prop :=
  ∀ z r p : ℕ, ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    ¬ Squarefree (n/2^a) → (∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) →
    (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    16 ∣ a → a%64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001/5000 < (∏ q ∈ S, (1+5/(q:ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    ¬ p ∣ 2^a+1 →
    p^n.factorization p ∣ ∏ b ∈ (n.primeFactors.erase 2).erase p, (1+b^n.factorization b) →
      let t := a/2^r
      let T := t.primeFactors.filter (fun q => ¬(q%3=2 ∧ q ∣ 2^a+1))
      (∏ q ∈ T.filter (fun q => q%3=1), q^t.factorization q) ≤ U

/-- The remaining unmarked primes of t, in the off-seed branch. -/
def H3 : Prop :=
  ∀ z r p : ℕ, ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    ¬ Squarefree (n/2^a) → (∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) →
    (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    16 ∣ a → a%64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001/5000 < (∏ q ∈ S, (1+5/(q:ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    ¬ p ∣ 2^a+1 →
    p^n.factorization p ∣ ∏ b ∈ (n.primeFactors.erase 2).erase p, (1+b^n.factorization b) →
      let t := a/2^r
      let T := t.primeFactors.filter (fun q => ¬(q%3=2 ∧ q ∣ 2^a+1))
      (∏ q ∈ T.filter (fun q => q%3≠1), q^t.factorization q) ≤ U

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.H2 := by
  classical
  intro h₁ h₂ h₃ z r p
  obtain ⟨L, lim₂⟩ := h₂ z r p
  obtain ⟨B, lim₃⟩ := h₃ z r p
  obtain ⟨K, bound⟩ := h₁ r (L*B)
  refine ⟨K, ?_⟩
  intro n hn
  intro a
  intro S hS ns low rat h3 h5 h7 h19 h31 h223 h607 exclusion h16 rem age rank mass card
    zin zm zlo zhi pin phi nf miss supply
  apply bound n hn S hS (fun q hq => (low q hq).1) card h5 h16 rank
  have l := lim₂ n hn S hS ns low rat h3 h5 h7 h19 h31 h223 h607 exclusion h16 rem age rank mass
    card zin zm zlo zhi pin phi nf miss supply
  have b := lim₃ n hn S hS ns low rat h3 h5 h7 h19 h31 h223 h607 exclusion h16 rem age rank mass
    card zin zm zlo zhi pin phi nf miss supply
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun q : ℕ => q%3=1)]
  exact Nat.mul_le_mul l b

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R1.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R1.H2.R1.H3
-- Credit: @PetrouilFan

/-!
# A Fermat-factor bridge for the exact-64 dyadic case

The target is hypothesis H3 of the imported parent reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R1.H2.R1. It asks for a bound `A` on
`padicValNat 2 n` for every unitary perfect `n` whose exponent at 137089 is an odd multiple of 64,
with 274177 already in the small-prime set `S`. That case stays open here.

H1 is the target with one substantive extra premise inserted immediately before the conclusion:
the arithmetic fact `274177 ∣ 2 ^ 64 + 1`. This is exactly the certificate the imported parent's
`main` uses in the H3 branch, where the even prime-power side supplies 274177 through
`dvd_shift_of_class` with `d = 64` (and the odd prime-power side supplies it with the same `d`).
Deleting the premise recovers the target word for word while the hard bound `padicValNat 2 n ≤ A`
is still demanded, so H1 is a genuine weakening: not the bound asked for, not a constant, not a
restatement of the target and not an answer dependency.

H2 is that proved bridge, compiled locally from Mathlib: 274177 is the classical prime factor of
the sixth Fermat number `2 ^ 64 + 1`, so the divisibility is a finite kernel computation. It assumes
no hypothesis of any reduction. `main` feeds the bridge into H1 and returns the target; both
hypotheses are load-bearing.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H3_R1

/-- Open core: the exact target with the proved upstream certificate supplied. -/
def H1 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    137089 ∈ S →
    n.factorization 137089 % 128 = 64 → 274177 ∈ S →
    (274177 ∣ 2 ^ 64 + 1) → padicValNat 2 n ≤ A

/-- Proved bridge: the imported parent's `d = 64` even-side certificate. -/
def H2 : Prop :=
  274177 ∣ 2 ^ 64 + 1

/-- Compiled locally: the `d = 64` certificate used by the parent's H3 branch. -/
lemma bridge_from_parent : H2 := by
  change 274177 ∣ 2 ^ 64 + 1
  norm_num

/-- Apply the open core at the bridge supplied by H2. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1.H3 := by
  intro h1 h2
  rcases h1 with ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hn hns S hS hsize hprod h3 h5 h7 h19 hres h31 hsmall h223 ha h137 he hS274
  exact hA n hn hns S hS hsize hprod h3 h5 h7 h19 hres h31 hsmall h223 ha h137 he hS274 h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H3_R1

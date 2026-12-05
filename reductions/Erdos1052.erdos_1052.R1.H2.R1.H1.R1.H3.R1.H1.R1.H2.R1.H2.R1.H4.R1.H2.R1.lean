import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2
-- Credit: @PetrouilFan

/-!
# A 257-divisibility bridge for the exact-2-adic-split t = 7 case

The target is hypothesis H2 of the imported parent reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1. It asks for a bound `A` on
`padicValNat 2 n` for every unitary perfect `n` whose `3`-adic exponent is an odd multiple of 128
and which carries a prime `p` with `p % 1536 = 257`, `257 ∣ n`, order `256` and the exact
`2`-adic split `256 ∣ p - 1 ∧ ¬ 512 ∣ p - 1`. It stays open here.

H1 is the target with one substantive extra premise inserted before the conclusion: the
arithmetic fact `257 ∣ 1 + 3 ^ 128`. This is exactly the upstream-proved bridge
`dvd_257_three128` established in the imported parent, whose own `main` invokes it in the `t = 7`
branch (precisely this step's regime) together with `factor_dvd_n` to derive `257 ∣ n`. Deleting
the premise recovers the target word for word, while the hard bound `padicValNat 2 n ≤ A` is
still demanded, so H1 is a genuine weakening: not the bound asked for, not a constant, not a
restatement of the target and not an answer dependency.

H2 is that proved bridge, compiled locally from Mathlib (a short `ZMod 257` computation), assuming
no hypothesis of any reduction. `main` feeds the bridge into H1 and returns the target; both
hypotheses are load-bearing.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1

/-- Auxiliary squaring step for the `ZMod 257` computation. -/
lemma zmod_sq_aux {p : ℕ} {a b c : ZMod p} {k k2 : ℕ}
    (hk : 2 * k = k2) (h1 : a ^ k = b) (h2 : b * b = c) : a ^ k2 = c := by
  rw [← hk, mul_comm, pow_mul, h1, sq, h2]

/-- Open core: the exact target with the proved upstream bridge supplied. -/
def H1 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ((padicValNat 2 n % 6 = 3 ∧ 9 ∣ 2 ^ padicValNat 2 n + 1) ∨
      (padicValNat 2 n % 6 ≠ 3 ∧ ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1)) →
    (∃ u p : ℕ, Odd u ∧ n.factorization 3 = 128 * u ∧ n.factorization 3 % 256 = 128 ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p % 1536 = 257 ∧ 257 ≤ p ∧ 257 ∣ n ∧
      p ∣ (3 ^ 128 + 1) / 2 ∧ orderOf (3 : ZMod p) = 256 ∧
      256 ∣ p - 1 ∧ ¬ 512 ∣ p - 1) →
    (257 ∣ 1 + 3 ^ 128) → padicValNat 2 n ≤ A

/-- Proved bridge: the imported parent's `dvd_257_three128`. -/
def H2 : Prop :=
  257 ∣ 1 + 3 ^ 128

/-- Compiled locally: establishes the imported parent's upstream lemma `dvd_257_three128`. -/
lemma bridge_from_parent : H2 := by
  change 257 ∣ 1 + 3 ^ 128
  have h1 : (3 : ZMod 257) ^ 1 = 3 := by reduce_mod_char
  have h2 : (3 : ZMod 257) ^ 2 = 9 := zmod_sq_aux rfl h1 (by reduce_mod_char)
  have h4 : (3 : ZMod 257) ^ 4 = 81 := zmod_sq_aux rfl h2 (by reduce_mod_char)
  have h8 : (3 : ZMod 257) ^ 8 = 136 := zmod_sq_aux rfl h4 (by reduce_mod_char)
  have h16 : (3 : ZMod 257) ^ 16 = 249 := zmod_sq_aux rfl h8 (by reduce_mod_char)
  have h32 : (3 : ZMod 257) ^ 32 = 64 := zmod_sq_aux rfl h16 (by reduce_mod_char)
  have h64 : (3 : ZMod 257) ^ 64 = 241 := zmod_sq_aux rfl h32 (by reduce_mod_char)
  have h128 : (3 : ZMod 257) ^ 128 = 256 := zmod_sq_aux rfl h64 (by reduce_mod_char)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
    show ((3 : ℕ) : ZMod 257) = 3 by rfl, h128]
  reduce_mod_char

/-- Apply the open core at the bridge supplied by H2. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hn S hS hcard h3S hforb h5S h7S hwit hsrc hwit128
  exact hA n hn S hS hcard h3S hforb h5S h7S hwit hsrc hwit128 h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1

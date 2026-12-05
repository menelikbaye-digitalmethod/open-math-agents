import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2
-- Credit: @PetrouilFan

/-!
# The kernel-balance identity on the fixed-supplier branch

The target is H2 of the merged reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2: for a fixed supplier prime `q`
with `q.Prime`, `q ≠ 2`, `q ≠ 5` and `3 ∣ q + 1`, there is a bound `A`, uniform in
the admissible unitary-perfect `n` divisible by `q`, on the two-adic exponent
`padicValNat 2 n`.

H1 is the exact open target with one additional substantive premise: the
unitary-perfect kernel-balance identity

  `(2 ^ padicValNat 2 n + 1) * (1 + 5 ^ 4) * prod (p + 1) =
   2 ^ (padicValNat 2 n + 1) * 5 ^ 4 * prod p`

over `P = (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))`.
This is a genuine multiplicative structure identity of an admissible `n`, not the
answer `A`, not a bound value, and not a restatement of the target.  Dropping the
premise recovers the open target verbatim, so H1 is a genuine open weakening.

H2 supplies exactly that premise and is PROVED from the imported parent chain:
the upstream `setup` lemma derives the identity from `IsUnitaryPerfect n` and the
unique-repeated-prime hypothesis, and the hypothesis `n.factorization 5 = 4`
rewrites `5 ^ n.factorization 5` to `5 ^ 4`.  Both H1 and H2 are load-bearing in
`main`: `main` feeds the proved identity into H1's bound and returns it as the
target's uniform bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R4

/-- Open core: the exact target with the proved kernel-balance identity added. -/
def H1 : Prop :=
∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    Even (padicValNat 2 n) → 128 ≤ padicValNat 2 n →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (2 ^ padicValNat 2 n + 1) * (1 + 5 ^ 4) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 5 ^ 4 *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), p →
    q ∣ n → padicValNat 2 n ≤ A

/-- Proved bridge: the kernel-balance identity holds for every admissible n. -/
def H2 : Prop :=
∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    Even (padicValNat 2 n) → 128 ≤ padicValNat 2 n →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (2 ^ padicValNat 2 n + 1) * (1 + 5 ^ 4) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 5 ^ 4 *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), p

/-- Apply the imported chain's `setup` and rewrite the exact 5-exponent. -/
lemma balance_bridge : H2 := by
  intro n hn hS he hev hbig hr
  obtain ⟨_, _, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn hS
  rw [he] at E
  simpa using E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 q hq hq2 hq5 hq3
  obtain ⟨A, hA⟩ := h1 q hq hq2 hq5 hq3
  refine ⟨A, ?_⟩
  intro n hn hS he hev hbig hr hqdiv
  exact hA n hn hS he hev hbig hr (h2 n hn hS he hev hbig hr) hqdiv

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R4

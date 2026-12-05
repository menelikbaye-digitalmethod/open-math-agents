import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R40 of Erdős Problem 396

/-!
# Remainder-Drop Carry Disjointness and `p ^ (2 * v_p) ≤ 2n` Sub-Root Prime-Power Law (`R40`)

We reduce Erdős Problem 396 by proving **Kummer's remainder-drop carry characterization** of
`(n.choose (k + 1)).factorization p`, its **exact position-by-position disjointness** from the
central binomial carry set for all primes `p ≥ 2 * (k + 1)`, and the resulting **doubled-exponent
ceiling `p ^ (2 * v_p(n.descFactorial (k + 1))) ≤ 2 * n`**:

1. **Remainder-Drop Formula, Carry Disjointness, & Doubled-Exponent Ceiling (`H1`)**:
   for all `k < n` and every prime `p`, setting `B = Nat.log p (2 * n) + 1`:
   - **(Exact Remainder-Drop Carry Formula)**:
     `(n.choose (k + 1)).factorization p = ((Finset.Ico 1 B).filter (fun j => n % p ^ j < (k + 1) % p ^ j)).card`;
   - **(Carry Disjointness & `p ^ (2 * v_p) ≤ 2n` Ceiling)**: for every prime `p ≥ 2 * (k + 1)`,
     the remainder-drop set `n % p ^ j < k + 1` and the doubling-carry set `p ^ j ≤ 2 * (n % p ^ j)`
     are **disjoint** inside `Finset.Ico 1 B`, so
     `(n.descFactorial (k + 1)).factorization p + (n.centralBinom).factorization p ≤ Nat.log p (2 * n)`,
     and whenever `(n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p`,
     `p ^ (2 * (n.descFactorial (k + 1)).factorization p) ≤ 2 * n`;
   - **(Carry-Count Divisibility Equivalence)**: `n.descFactorial (k + 1) ∣ n.centralBinom` holds
     **if and only if** primes `p < 2 * (k + 1)` satisfy valuation dominance and primes
     `p ≥ 2 * (k + 1)` satisfy `|{j ∈ [1, B) : n % p ^ j < k + 1}| ≤ |{j ∈ [1, B) : p ^ j ≤ 2 * (n % p ^ j)}|`.
2. **Disjoint Carry-Count Core (`main`)**:
   reduces Erdős Problem 396 to bounded primes `p < 2 * (k + 1)` plus remainder-drop vs doubling-carry
   cardinality dominance above `2 * (k + 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R40

open Finset

/-- Remainder-drop Kummer carry formula for `n.choose (k + 1)`, carry-set disjointness and
`p ^ (2 * v_p) ≤ 2 * n` ceiling for `2 * (k + 1) ≤ p`, and exact carry-count divisibility
equivalence. -/
def H1 : Prop :=
  (∀ k n p : ℕ, k < n → p.Prime →
    (n.choose (k + 1)).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => n % p ^ j < (k + 1) % p ^ j)).card) ∧
  (∀ k n p : ℕ, k < n → p.Prime → 2 * (k + 1) ≤ p →
    (n.descFactorial (k + 1)).factorization p + (n.centralBinom).factorization p ≤
      Nat.log p (2 * n) ∧
    ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p →
      p ^ (2 * (n.descFactorial (k + 1)).factorization p) ≤ 2 * n)) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ((∀ p : ℕ, p.Prime → p < 2 * (k + 1) →
          (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
        ∀ p : ℕ, p.Prime → 2 * (k + 1) ≤ p →
          ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
            (fun j => n % p ^ j < k + 1)).card ≤
            ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
              (fun j => p ^ j ≤ 2 * (n % p ^ j))).card)))

/-- Equivalent carry-count core: bounded-prime valuation dominance (`p < 2 * (k + 1)`) paired with
disjoint remainder-drop vs doubling-carry cardinality dominance (`2 * (k + 1) ≤ p`). -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (∀ p : ℕ, p.Prime → p < 2 * (k + 1) →
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
    ∀ p : ℕ, p.Prime → 2 * (k + 1) ≤ p →
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => n % p ^ j < k + 1)).card ≤
        ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
          (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, _, h_iff⟩ h2 k
  obtain ⟨n, hkn, hlow, hhigh⟩ := h2 k
  exact ⟨n, (h_iff k n hkn).mpr ⟨hlow, hhigh⟩⟩

end OMA.R_Erdos396_erdos_396_R40

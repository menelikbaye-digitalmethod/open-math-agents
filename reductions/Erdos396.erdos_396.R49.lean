import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R49 of Erdős Problem 396

/-!
# Binomial Quotient Split, Squared-Factorial Roughness, and Uncoupled Coprime Divisibility (`R49`)

We reduce Erdős Problem 396 via **exact `(k + 1)!` central-binomial quotient splitting**,
**`((k + 1)!) ^ 2`-aligned `(k + 1)`-roughness of `n.choose (k + 1)`**, and **uncoupled coprime
divisibility**:

1. **Exact Quotient Split & Squared-Factorial Roughness (`H1`)**:
   - **(Universal Two-Stage Quotient Equivalence)**: for all `k < n`,
     `n.descFactorial (k + 1) = (k + 1).factorial * n.choose (k + 1)` and
     `n.descFactorial (k + 1) ∣ n.centralBinom ↔ (k + 1).factorial ∣ n.centralBinom ∧ n.choose (k + 1) ∣ n.centralBinom / (k + 1).factorial`;
   - **(Squared-Factorial Alignment `(k + 1)`-Roughness & Coprimality)**: whenever `k + 1 < n` and
     `((k + 1).factorial) ^ 2 ∣ n - (k + 1)`, every prime divisor `p ∣ n.choose (k + 1)` satisfies
     `k + 1 < p`, `Nat.Coprime (n.choose (k + 1)) ((k + 1).factorial)`, and
     `n.descFactorial (k + 1) ∣ n.centralBinom ↔ (k + 1).factorial ∣ n.centralBinom ∧ n.choose (k + 1) ∣ n.centralBinom`.
2. **Two-Stage Quotient Divisibility Core (`main`)**:
   via `H1`, `Erdos396.erdos_396` reduces directly to existence of `n > k` satisfying
   `(k + 1).factorial ∣ n.centralBinom` and `n.choose (k + 1) ∣ n.centralBinom / (k + 1).factorial`.
-/

namespace OMA.R_Erdos396_erdos_396_R49

/-- Exact `(k + 1)!` central-binomial quotient equivalence, `((k + 1)!) ^ 2`-aligned `(k + 1)`-roughness
of `n.choose (k + 1)`, and uncoupled coprime divisibility. -/
def H1 : Prop :=
  (∀ k n : ℕ, k < n →
    n.descFactorial (k + 1) = (k + 1).factorial * n.choose (k + 1) ∧
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (k + 1).factorial ∣ n.centralBinom ∧
      n.choose (k + 1) ∣ n.centralBinom / (k + 1).factorial)) ∧
  (∀ k n : ℕ, k + 1 < n → ((k + 1).factorial) ^ 2 ∣ n - (k + 1) →
    (∀ p : ℕ, p.Prime → p ∣ n.choose (k + 1) → k + 1 < p) ∧
    Nat.Coprime (n.choose (k + 1)) ((k + 1).factorial) ∧
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (k + 1).factorial ∣ n.centralBinom ∧ n.choose (k + 1) ∣ n.centralBinom))

/-- Core: existence of `n > k` satisfying `(k + 1).factorial ∣ n.centralBinom` and exact quotient
divisibility `n.choose (k + 1) ∣ n.centralBinom / (k + 1).factorial`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (k + 1).factorial ∣ n.centralBinom ∧
    n.choose (k + 1) ∣ n.centralBinom / (k + 1).factorial

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨h_quot, _⟩ h2 k
  obtain ⟨n, hkn, hfac, hch⟩ := h2 k
  exact ⟨n, ((h_quot k n hkn).2).mpr ⟨hfac, hch⟩⟩

end OMA.R_Erdos396_erdos_396_R49

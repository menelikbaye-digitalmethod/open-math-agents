import FormalConjectures.ErdosProblems.«1003»

namespace OMA.R_Erdos1003_erdos_1003_variants_Icc_R1

/--
Reduces Erdős Problem 1003 (`variants.Icc`), asking whether for every `k ≥ 1` there are
infinitely many `n` with `φ(n) = φ(n + 1) = ... = φ(n + k)`, via Euler's totient product
formula `φ(m) * ∏_{p ∣ m} p = m * ∏_{p ∣ m} (p - 1)` and adjacent telescoping to a pure
prime-factor cross-multiplication equation eliminating `Nat.totient`, `Set.Icc`, and `Set.Infinite`.
-/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
    ∀ i : ℕ, i < k →
      (n + i) * (∏ p ∈ (n + i).primeFactors, (p - 1)) * (∏ q ∈ (n + i + 1).primeFactors, q) =
      (n + i + 1) * (∏ q ∈ (n + i + 1).primeFactors, (q - 1)) * (∏ p ∈ (n + i).primeFactors, p)) →
  ∀ k ≥ 1, {n : ℕ | ∀ i ∈ Set.Icc 1 k, Nat.totient n = Nat.totient (n + i)}.Infinite

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
    ∀ i : ℕ, i < k →
      (n + i) * (∏ p ∈ (n + i).primeFactors, (p - 1)) * (∏ q ∈ (n + i + 1).primeFactors, q) =
      (n + i + 1) * (∏ q ∈ (n + i + 1).primeFactors, (q - 1)) * (∏ p ∈ (n + i).primeFactors, p)

theorem main : H1 → H2 → type_of% @Erdos1003.erdos_1003.variants.Icc :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1003_erdos_1003_variants_Icc_R1
